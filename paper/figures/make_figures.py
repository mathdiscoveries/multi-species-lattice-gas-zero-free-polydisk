#!/usr/bin/env python3
"""Generate publication-grade figures (hero PNG + vector PDFs) for
multi-species-lattice-gas-zero-free-polydisk.

Standalone script (no imports from compute.py) producing:
  - figures/hero.png (6.51 x 1.82 in @ 300 DPI, aspect ~3.58:1)
  - figures/hero.pdf (vector twin of Page-1 hero)
  - figures/fig1_polydisk_bounds.pdf (Theorem 2, 3, 4(b) & K_11 necessity)
  - figures/fig2_ring_bipartite_loci.pdf (Theorem 5 O(1/n^2) pinching & Theorem 6 bidisks)
  - figures/figures.out (SHA-256 & dimension verification log)
"""

from __future__ import annotations

# Standard Library
import argparse
import cmath
import hashlib
import math
import pathlib

# Third Party
import matplotlib
matplotlib.use("Agg")
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import matplotlib.ticker as mticker
import numpy as np

DEFAULT_OUTDIR = pathlib.Path(__file__).resolve().parent

# Palette matching hughes-article.cls
NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
DARK_GOLD = "#8A5A00"
AMBER_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
RED = "#A62626"
RED_BG = "#FCEAEA"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"
TEAL = "#2A6F7F"


def configure_style() -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "mathtext.fontset": "dejavusans",
        "axes.edgecolor": MUTED,
        "axes.linewidth": 0.8,
        "axes.labelcolor": INK,
        "xtick.color": INK,
        "ytick.color": INK,
        "text.color": INK,
        "font.size": 8.2,
        "axes.titlesize": 8.6,
        "axes.labelsize": 8.2,
        "xtick.labelsize": 7.8,
        "ytick.labelsize": 7.8,
        "legend.fontsize": 7.4,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })


def alpha_crit(delta: int, q: int, f_val: float) -> tuple[float, float]:
    if delta == 1:
        rs = 1.0 / math.sqrt(q * f_val)
        return 1.0 / (q + math.sqrt(q * f_val)), rs
    if delta == 2:
        rs = 1.0 / math.sqrt(q * f_val)
        return 1.0 / ((math.sqrt(q) + math.sqrt(f_val)) ** 2), rs
    a_coef = q * (delta - 1) * f_val
    b_coef = (delta - 2) * f_val
    rs = (-b_coef + math.sqrt(b_coef * b_coef + 4.0 * a_coef)) / (2.0 * a_coef)
    return rs / ((1.0 + q * rs) * ((1.0 + f_val * rs) ** (delta - 1))), rs


def alpha_bfps_potts(delta: int, q: int) -> float:
    """True BFPS (2011, Thm. 4) bound on triangle-free G [] K_q hard q-Potts (F=1, q>=2)."""
    sub = alpha_crit(delta + 1, q - 1, 1.0)[0]
    return sub / (1.0 + sub)


def alpha_temmel_potts(delta: int, q: int) -> float:
    """True Temmel (2014, Eq. 21) Returning SCUB on triangle-free G [] K_q hard q-Potts (F=1, q>=2)."""
    if q == 2:
        return (delta ** delta) / ((delta + 1) ** (delta + 1))
    return alpha_crit(delta + 2, q - 2, 1.0)[0]


def alpha_ss_soft(delta: int, f_val: float) -> float:
    """Scott-Sokal (2005, Cor. 5.2) soft-core q=1 bound."""
    return alpha_crit(delta + 1, 1, f_val)[0]


def bethe_flip_depth(delta: int, q: int, f_val: float, eps_rel: float) -> int:
    ac, _ = alpha_crit(delta, q, f_val)
    alpha = ac * (1.0 + eps_rel)
    branch = delta - 1
    a_val, b_val = 1.0, -alpha
    for depth in range(1, 3000):
        tot = a_val + q * b_val
        damp = a_val + (q - f_val) * b_val
        if tot <= 0.0:
            return depth - 1
        if (tot ** branch) - q * alpha * (damp ** branch) <= 0.0:
            return depth
        a_val, b_val = 1.0, -alpha * ((damp / tot) ** branch)
    return 3000


def ring_denom(q: int, f_val: float, theta: float) -> float:
    return math.sqrt(f_val) * math.cos(theta) + math.sqrt(q - f_val * (math.sin(theta) ** 2))


def ring_leading_zero(n_sites: int, q: int, w0: float, w1: float) -> tuple[float, float, float]:
    f_val = (1.0 - w0) + (q - 1) * (1.0 - w1)
    ac, _ = alpha_crit(2, q, f_val)
    dn = ring_denom(q, f_val, math.pi / n_sites)
    lo, hi = -1.0 / (dn * dn), -ac

    def eval_ring(lam: float) -> float:
        tr2 = 1.0 + (q - f_val) * lam
        disc = cmath.sqrt(tr2 * tr2 + 4.0 * f_val * lam)
        mp, mm = 0.5 * (tr2 + disc), 0.5 * (tr2 - disc)
        return ((mp ** n_sites) + (mm ** n_sites) + (q - 1) * (((w0 - w1) * lam) ** n_sites)).real

    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if eval_ring(mid) > 0.0:
            hi = mid
        else:
            lo = mid
    return abs(0.5 * (lo + hi)), ac, 1.0 / (dn * dn)


def bipartite_pareto_curve(da: int, db: int, q: int) -> tuple[np.ndarray, np.ndarray]:
    """Compute exact normalized upper Pareto frontier (alpha_A/ac, alpha_B/ac) over q*r_A*r_B < 1."""
    ac = alpha_crit(da, q, 1.0)[0]
    ra_grid = np.linspace(0.03, 2.5, 500)
    pts: list[tuple[float, float]] = []
    for ra in ra_grid:
        rb_max = 0.995 / (q * ra)
        rb_grid = np.linspace(0.01, rb_max, 300)
        aa = (ra / ((1.0 + q * ra) * ((1.0 + rb_grid) ** (da - 1)))) / ac
        ab = (rb_grid / ((1.0 + q * rb_grid) * ((1.0 + ra) ** (db - 1)))) / ac
        for x, y in zip(aa, ab):
            if x >= 0.75 and y >= 0.75:
                pts.append((float(x), float(y)))
    pts.sort(key=lambda t: (-t[0], -t[1]))
    frontier_x: list[float] = []
    frontier_y: list[float] = []
    best_y = -1.0
    for x, y in pts:
        if y > best_y:
            best_y = y
            frontier_x.append(x)
            frontier_y.append(y)
    return np.array(frontier_x), np.array(frontier_y)


def build_hero(outdir: pathlib.Path) -> list[pathlib.Path]:
    """Create 6.51 x 1.82 in panoramic Page-1 physics banner (3.58:1 aspect)."""
    fig = plt.figure(figsize=(6.51, 1.82), dpi=300)
    fig.patch.set_facecolor("white")

    # Generous horizontal breathing room between all 3 panels
    ax1 = fig.add_axes([0.008, 0.04, 0.318, 0.92])
    ax2 = fig.add_axes([0.342, 0.04, 0.326, 0.92])
    ax3 = fig.add_axes([0.684, 0.04, 0.308, 0.92])

    # ---- Panel A: Multi-species site-multiaffine lattice gas ----
    ax1.set_xlim(0, 10)
    ax1.set_ylim(0, 6.2)
    ax1.axis("off")
    ax1.add_patch(mpatches.FancyBboxPatch(
        (0.18, 0.18), 9.64, 5.84, boxstyle="round,pad=0.06,rounding_size=0.22",
        facecolor=TINT, edgecolor=RULE, linewidth=0.9
    ))
    ax1.text(5.0, 5.55, "1. Site Deletion–Damping",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=DARK_NAVY)

    ux, uy = 1.95, 3.30
    nbrs = [(0.75, 4.35), (0.75, 2.25), (3.25, 3.30)]
    for nx, ny in nbrs:
        ax1.plot([ux, nx], [uy, ny], color=NAVY, linewidth=1.5, zorder=2)
        ax1.scatter([nx], [ny], s=56, facecolor="white", edgecolor=NAVY, linewidth=1.2, zorder=3)
    ax1.scatter([ux], [uy], s=110, facecolor=GOLD, edgecolor=DARK_NAVY, linewidth=1.4, zorder=4)
    ax1.text(ux, uy, r"$u$", ha="center", va="center", fontsize=8.0, fontweight="bold", color=INK, zorder=5)
    ax1.text(1.90, 4.45, r"$W^{(uv)}_{c,c'}$", ha="left", va="center", fontsize=7.5, color=DARK_NAVY)
    ax1.text(2.60, 2.65, r"$|W|\leq 1$", ha="center", va="center", fontsize=7.0, color=GREEN, fontweight="bold")
    ax1.text(2.15, 1.48, r"$\lambda_{v,c'} \mapsto W^{(uv)}_{c,c'}\lambda_{v,c'}$",
             ha="center", va="center", fontsize=7.2, color=INK)

    models = ["Soft-core (q=1)", "Dilute Potts", "Widom–Rowlinson", r"BEG ($K \leq -|J|$)"]
    for idx, mname in enumerate(models):
        yy = 4.45 - idx * 0.90
        ax1.add_patch(mpatches.FancyBboxPatch(
            (4.35, yy - 0.28), 5.20, 0.56, boxstyle="round,pad=0.04,rounding_size=0.12",
            facecolor="white", edgecolor=RULE, linewidth=0.7
        ))
        ax1.text(6.95, yy, mname, ha="center", va="center", fontsize=6.6, color=DARK_NAVY, fontweight="bold")

    ax1.text(5.0, 0.62, r"$\Delta-1$ branching; Mayer sum $\leq F$",
             ha="center", va="center", fontsize=7.2, color=MUTED)

    # ---- Panel B: Conceptual bipartite sublattice gains & forest universality ----
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 6.2)
    ax2.axis("off")
    ax2.add_patch(mpatches.FancyBboxPatch(
        (0.18, 0.18), 9.64, 5.84, boxstyle="round,pad=0.06,rounding_size=0.22",
        facecolor="white", edgecolor=RULE, linewidth=0.9
    ))
    ax2.text(5.0, 5.55, "2. Bipartite Gains (F=1)",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=DARK_NAVY)

    # Top mini-schematic: asymmetric (deg Delta_A > deg Delta_B) bipartite cell
    ax_cx, ax_cy = 1.65, 4.35
    b_pts = [(0.75, 4.80), (0.75, 3.90), (2.55, 4.80), (2.55, 3.90)]
    for bx, by in b_pts:
        ax2.plot([ax_cx, bx], [ax_cy, by], color=TEAL, lw=1.2, zorder=2)
        ax2.scatter([bx], [by], s=30, facecolor="white", edgecolor=TEAL, lw=1.1, zorder=3)
    ax2.scatter([ax_cx], [ax_cy], s=72, facecolor=NAVY, edgecolor=DARK_NAVY, lw=1.1, zorder=4)
    ax2.text(ax_cx, ax_cy, "A", ha="center", va="center", fontsize=6.4, fontweight="bold", color="white", zorder=5)
    ax2.text(6.25, 4.60, r"$\Delta_A > \Delta_B \Rightarrow \min(\alpha_A,\alpha_B) > \alpha_c$",
             ha="center", va="center", fontsize=6.3, fontweight="bold", color=DARK_NAVY)
    ax2.text(6.25, 4.02, r"Gain over uniform $\alpha_c(\Delta_A,q,1)$",
             ha="center", va="center", fontsize=5.9, color=MUTED)

    # Certified gain horizontal bars (distinct from body Fig. 1 & Fig. 2 plots)
    bar_specs = [
        ("Lieb (4,2) q=2", 40.65, ">+40.65%", GREEN),
        ("Lieb (4,2) q=3", 34.74, ">+34.74%", NAVY),
        ("Dice (6,3) q=3", 34.22, ">+34.22%", TEAL),
        ("H.-Hex (3,2) q=3", 19.39, ">+19.39%", DARK_GOLD),
    ]
    x0_bar = 4.05
    max_w = 3.55
    for idx, (lbl, pct, txt, col) in enumerate(bar_specs):
        yy = 3.18 - idx * 0.72
        bw = max_w * (pct / 45.0)
        ax2.text(x0_bar - 0.18, yy, lbl, ha="right", va="center", fontsize=6.0, color=INK)
        ax2.add_patch(mpatches.FancyBboxPatch(
            (x0_bar, yy - 0.21), bw, 0.42, boxstyle="round,pad=0.02,rounding_size=0.08",
            facecolor=col, edgecolor="none", alpha=0.90
        ))
        ax2.text(x0_bar + bw + 0.14, yy, txt, ha="left", va="center",
                 fontsize=6.0, fontweight="bold", color=col)
    ax2.plot([x0_bar, x0_bar], [0.75, 3.48], color=MUTED, lw=0.75)
    ax2.text(5.0, 0.48, "Forest Mayer universality & sharp Bethe zeros",
             ha="center", va="center", fontsize=6.1, color=MUTED)

    # ---- Panel C: Complex lambda-plane & pinching ----
    ax3.set_xlim(-1.45, 1.45)
    ax3.set_ylim(-1.18, 1.18)
    ax3.set_aspect("equal")
    ax3.axis("off")
    ax3.add_patch(mpatches.FancyBboxPatch(
        (-1.40, -1.12), 2.80, 2.24, boxstyle="round,pad=0.04,rounding_size=0.14",
        facecolor=PANEL, edgecolor=RULE, linewidth=0.9
    ))
    ax3.text(0.0, 0.94, "3. Zeros & Ring Pinching",
             ha="center", va="center", fontsize=8.3, fontweight="bold", color=DARK_NAVY)

    ax3.plot([-1.25, 1.25], [0, 0], color=MUTED, lw=0.7, zorder=1)
    ax3.plot([0, 0], [-0.88, 0.72], color=MUTED, lw=0.7, zorder=1)
    circ = mpatches.Circle((0, 0), 0.58, facecolor=GREEN_BG, edgecolor=GREEN, lw=1.4, zorder=2)
    ax3.add_patch(circ)
    ax3.text(0.0, 0.14, r"$\Xi_G \neq 0$", ha="center", va="center", fontsize=7.7, fontweight="bold", color=GREEN, zorder=3)
    ax3.text(0.0, -0.10, r"$|\lambda|\leq\alpha_c$", ha="center", va="center", fontsize=7.1, color=GREEN, zorder=3)
    ax3.text(0.0, -0.30, r"$\deg(G)\leq\Delta$", ha="center", va="center", fontsize=6.3, color=GREEN, zorder=3)

    ax3.scatter([-0.42], [0.0], s=32, color=RED, marker="x", lw=1.5, zorder=5)
    ax3.annotate(r"$K_{11}$ ($W\!=\!2$," + "\n" + r"non-dissip.)", xy=(-0.42, 0.03), xytext=(-1.42, 0.44),
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.9),
                 fontsize=6.5, fontweight="bold", color=RED, linespacing=1.05)

    for xx in [-1.14, -0.92, -0.74]:
        ax3.scatter([xx], [0.0], s=22, color=DARK_NAVY, zorder=5)
    ax3.annotate(r"$O(1/n^2)$", xy=(-0.63, -0.04), xytext=(-1.28, -0.68),
                 arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.95),
                 fontsize=7.3, fontweight="bold", color=DARK_NAVY)
    ax3.text(0.75, -0.78, r"$\Delta=1,2$ open" + "\n" + r"$\Delta\geq 3$ closed",
             ha="center", va="center", fontsize=6.9, color=MUTED)

    png_path = outdir / "hero.png"
    pdf_path = outdir / "hero.pdf"
    fig.savefig(png_path, dpi=300)
    fig.savefig(pdf_path)
    plt.close(fig)
    return [png_path, pdf_path]


def build_fig1(outdir: pathlib.Path) -> pathlib.Path:
    """Figure 1: Sharp polydisk dominance (a) and Bethe-tree / K_11 sharpness (b)."""
    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(7.0, 2.26), gridspec_kw={"wspace": 0.28})
    fig.subplots_adjust(left=0.085, right=0.975, top=0.88, bottom=0.17)

    # Panel (a): Polydisk bounds vs Delta for q=3, F=1 (triangle-free hard Potts)
    deltas = np.arange(1, 9)
    ac_q3 = [alpha_crit(int(d), 3, 1.0)[0] for d in deltas]
    tem_q3 = [alpha_temmel_potts(int(d), 3) for d in deltas]
    bfps_q3 = [alpha_bfps_potts(int(d), 3) for d in deltas]

    ax_a.plot(deltas, ac_q3, "-o", color=NAVY, lw=1.9, ms=4.5, label=r"$\alpha_c(\Delta,3,1)$ (Thms. 7–8)")
    ax_a.plot(deltas, tem_q3, "--s", color=TEAL, lw=1.45, ms=3.8, label=r"Temmel (2014) Eq. (21) (triangle-free $G$)")
    ax_a.plot(deltas, bfps_q3, ":^", color=DARK_GOLD, lw=1.55, ms=4.1, label=r"BFPS (2011) Thm. 4 (triangle-free $G$)")

    # Place annotations cleanly off the curves, axis frame, and inset box
    for d_idx, xt, yt in [(2, 2.35, 0.165), (3, 1.98, 0.048), (4, 3.25, 0.036), (6, 5.55, 0.030)]:
        ac_v = alpha_crit(d_idx, 3, 1.0)[0]
        bf_v = alpha_bfps_potts(d_idx, 3)
        gain = math.floor(10.0 * 100.0 * (ac_v / bf_v - 1.0)) / 10.0
        anchor_y = ac_v if d_idx == 2 else bf_v
        ax_a.annotate(f"+{gain:.1f}%", xy=(d_idx, anchor_y), xytext=(xt, yt),
                      fontsize=7.2, fontweight="bold", color=NAVY,
                      arrowprops=dict(arrowstyle="-", color=RULE, lw=0.75))

    ax_a.set_title(r"(a) Sharp Polydisk vs. Hard Potts Bounds ($q=3, F=1$)", fontsize=8.5, fontweight="bold", color=DARK_NAVY, pad=5)
    ax_a.set_xlabel(r"Maximum lattice degree $\Delta$")
    ax_a.set_ylabel(r"Zero-free fugacity radius $\alpha$")
    ax_a.set_xticks(deltas)
    ax_a.set_ylim(0.008, 0.275)
    ax_a.grid(True, linestyle=":", lw=0.6, alpha=0.55)
    ax_a.spines["top"].set_visible(False)
    ax_a.spines["right"].set_visible(False)
    ax_a.legend(frameon=False, loc="upper right", fontsize=6.7, borderpad=0.1, labelspacing=0.22)

    # Inset in (a): positioned cleanly in open upper-middle-right space below legend
    ax_ins = ax_a.inset_axes([0.52, 0.34, 0.45, 0.31])
    ds_sub = np.arange(1, 7)
    ac_q1 = [alpha_crit(int(d), 1, 0.5)[0] for d in ds_sub]
    ss_q1 = [alpha_ss_soft(int(d), 0.5) for d in ds_sub]
    ax_ins.plot(ds_sub, ac_q1, "-o", color=NAVY, lw=1.3, ms=3.0, label=r"$\alpha_c(\Delta,1,0.5)$")
    ax_ins.plot(ds_sub, ss_q1, "--^", color=RED, lw=1.1, ms=2.8, label=r"Scott–Sokal")
    ax_ins.set_title(r"Soft-core $q=1, F=0.5$", fontsize=7.1, pad=2)
    ax_ins.tick_params(labelsize=6.6)
    ax_ins.set_xticks([1, 2, 3, 4, 5, 6])
    ax_ins.grid(True, linestyle=":", lw=0.4, alpha=0.5)
    ax_ins.legend(frameon=False, loc="upper right", fontsize=6.4, handlelength=1.4)

    # Panel (b): Bethe-tree first sign-flip depth vs relative excess eps
    eps_grid = np.array([0.005, 0.008, 0.01, 0.015, 0.02, 0.03, 0.05, 0.08, 0.12, 0.18])
    l_d3 = [bethe_flip_depth(3, 3, 1.0, float(ep)) for ep in eps_grid]
    l_d4 = [bethe_flip_depth(4, 3, 1.0, float(ep)) for ep in eps_grid]
    l_d4q2 = [bethe_flip_depth(4, 2, 1.0, float(ep)) for ep in eps_grid]

    ax_b.plot(100 * eps_grid, l_d3, "-o", color=NAVY, lw=1.8, ms=4.2, label=r"$\Delta=3, q=3$ ($b=2$ tree)")
    ax_b.plot(100 * eps_grid, l_d4, "-s", color=TEAL, lw=1.5, ms=3.7, label=r"$\Delta=4, q=3$ ($b=3$ tree)")
    ax_b.plot(100 * eps_grid, l_d4q2, "--^", color=DARK_GOLD, lw=1.5, ms=3.9, label=r"$\Delta=4, q=2$ ($b=3$ tree)")

    l_1pct = bethe_flip_depth(3, 3, 1.0, 0.01)
    l_5pct = bethe_flip_depth(3, 3, 1.0, 0.05)
    # Place both callouts strictly BELOW the lowest curve (d3, q=3) so zero leaders cross any series
    ax_b.annotate(rf"$L={l_1pct}$ ($+1\%$)", xy=(1.0, l_1pct - 1.4), xytext=(0.25, 2.5),
                  arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85, relpos=(0.14, 1.0)),
                  fontsize=7.0, fontweight="bold", color=NAVY)
    ax_b.annotate(rf"$L={l_5pct}$ ($+5\%$)", xy=(5.0, l_5pct - 1.2), xytext=(6.6, -2.2),
                  arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85, relpos=(0.15, 1.0)),
                  fontsize=7.0, color=NAVY)

    ax_b.set_title(r"(b) Bethe-Tree Zeros Above $\alpha_c$ & $K_{11}$ ($W=2$)", fontsize=8.5, fontweight="bold", color=DARK_NAVY, pad=5)
    ax_b.set_xlabel(r"Relative excess $100(\alpha/\alpha_c - 1)$ (%)")
    ax_b.set_ylabel(r"First zero-crossing depth $L$")
    ax_b.set_xlim(0.0, 19.0)
    ax_b.set_ylim(-5.5, 62)
    ax_b.set_yticks([0, 10, 20, 30, 40, 50, 60])
    ax_b.grid(True, linestyle=":", lw=0.6, alpha=0.55)
    ax_b.spines["top"].set_visible(False)
    ax_b.spines["right"].set_visible(False)
    ax_b.legend(frameon=False, loc="upper right", fontsize=6.9, borderpad=0.1, labelspacing=0.22)

    # Inset in (b): placed cleanly between legend and curves with legible ticks and title
    ax_k11 = ax_b.inset_axes([0.55, 0.32, 0.41, 0.33])
    ac10 = (9 ** 9) / (10 ** 10)
    th = np.linspace(0, 2 * math.pi, 200)
    ax_k11.plot(ac10 * np.cos(th), ac10 * np.sin(th), "--", color=NAVY, lw=1.0)
    ax_k11.plot((1 / 32) * np.cos(th), (1 / 32) * np.sin(th), ":", color=RED, lw=0.9)
    coeffs = [math.comb(11, k) * (2 ** (k * (k - 1) // 2)) for k in range(11, -1, -1)]
    roots = np.roots(coeffs)
    ax_k11.scatter(roots.real, roots.imag, s=11, color=RED, zorder=5)
    ax_k11.scatter([-1 / 32], [0], s=30, color=RED, marker="D", edgecolor=INK, lw=0.6, zorder=6)
    ax_k11.set_title(r"$K_{11}, W=2$ ($|z|=1/32 < \alpha_c$)", fontsize=6.7, color=RED, pad=3)
    ax_k11.set_aspect("equal")
    ax_k11.set_xlim(-0.046, 0.046)
    ax_k11.set_ylim(-0.046, 0.046)
    ax_k11.set_xticks([-0.04, 0, 0.04])
    ax_k11.set_xticklabels(["-.04", "0", ".04"])
    ax_k11.set_yticks([-0.04, 0.04])
    ax_k11.set_yticklabels(["-.04", ".04"])
    ax_k11.tick_params(labelsize=6.3, pad=1.8)

    out_pdf = outdir / "fig1_polydisk_bounds.pdf"
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def build_fig2(outdir: pathlib.Path) -> pathlib.Path:
    """Figure 2: Even C_n O(1/n^2) pinching (a) and bipartite asymmetric bidisks (b)."""
    fig, (ax_a, ax_b) = plt.subplots(1, 2, figsize=(7.0, 2.26), gridspec_kw={"wspace": 0.28})
    fig.subplots_adjust(left=0.085, right=0.975, top=0.88, bottom=0.18)

    # Panel (a): O(1/n^2) pinching on C_n
    ns = np.array([4, 6, 8, 10, 12, 16, 20, 28, 40, 60])
    gaps_potts = []
    ubs_potts = []
    formula_potts = []
    gaps_beg = []
    for n_val in ns:
        z0, ac2, inv_dn2 = ring_leading_zero(int(n_val), 3, 0.0, 1.0)
        gaps_potts.append(z0 - ac2)
        ubs_potts.append(inv_dn2 - ac2)
        formula_potts.append(2.0 * (math.pi ** 2) * ac2 / (n_val ** 2))
        z0_b, ac2_b, _ = ring_leading_zero(int(n_val), 2, 0.4, 0.8)
        gaps_beg.append(z0_b - ac2_b)

    ax_a.loglog(ns, ubs_potts, "--s", color=TEAL, lw=1.4, ms=3.8, label=r"Upper bound $1/D_n^2 - \alpha_c$")
    ax_a.loglog(ns, gaps_potts, "-o", color=NAVY, lw=1.9, ms=4.4, label=r"3-Potts $|\lambda_0(C_n)| - \alpha_c$")
    ax_a.loglog(ns, gaps_beg, "-^", color=DARK_GOLD, lw=1.5, ms=3.9, label=r"Rep. BEG $(w_0,w_1)=(0.4,0.8)$")
    ax_a.loglog(ns, formula_potts, ":", color=MUTED, lw=1.3, label=r"$2\pi^2\alpha_c/n^2$ ($O(n^{-2})$)")

    # Standalone reference slope -2 guide in open lower-left region (zero curve crossings)
    ref_x = np.array([5.4, 13.0])
    ref_y = 2.6e-4 * (ref_x / 5.4) ** (-2)
    ax_a.loglog(ref_x, ref_y, "-", color=DARK_NAVY, lw=1.25)
    ax_a.text(5.4, 3.8e-5, r"slope $-2$", fontsize=7.5, fontweight="bold", color=DARK_NAVY)
    ax_a.set_title(r"(a) Periodic Ring $C_n$ $O(1/n^2)$ Pinching (Thm. 23)", fontsize=8.5, fontweight="bold", color=DARK_NAVY, pad=5)
    ax_a.set_xlabel(r"Even ring length $n$")
    ax_a.set_ylabel(r"Threshold excess $|\lambda_0| - \alpha_c(2,q,F)$")
    ax_a.set_xticks([4, 6, 10, 20, 40, 60])
    ax_a.xaxis.set_major_formatter(mticker.ScalarFormatter())
    ax_a.xaxis.set_minor_formatter(mticker.NullFormatter())
    ax_a.set_ylim(2.5e-5, 1.35)
    ax_a.grid(True, which="both", linestyle=":", lw=0.5, alpha=0.5)
    ax_a.spines["top"].set_visible(False)
    ax_a.spines["right"].set_visible(False)
    ax_a.legend(frameon=True, facecolor="white", framealpha=0.95, edgecolor=RULE, loc="upper right", fontsize=6.5, handlelength=1.4, labelspacing=0.22, borderpad=0.25)

    # Panel (b): Asymmetric bipartite bidisks normalized by alpha_c(Delta_A, q, 1)
    ax_b.add_patch(mpatches.Rectangle(
        (0, 0), 1.0, 1.0, facecolor=PANEL, edgecolor=MUTED, ls="--", lw=1.1,
        label=r"Uniform $[0,1]^2$ square"
    ))
    ax_b.plot([0.85, 1.72], [0.85, 1.72], ":", color=MUTED, lw=0.9)

    specs = [
        (4, 2, 2, GREEN, "-", "Lieb (4,2), q=2 (>+40.65%)", (2497 / 4073, 826 / 2601)),
        (4, 2, 3, NAVY, "-", "Lieb (4,2), q=3 (>+34.74%)", (1873 / 3641, 125 / 462)),
        (6, 3, 3, TEAL, "--", "Dice (6,3), q=3 (>+34.22%)", (1030 / 3481, 709 / 3983)),
        (3, 2, 3, DARK_GOLD, "-", "Heavy-Hex (3,2), q=3 (>+19.39%)", (61 / 113, 995 / 2788)),
    ]
    for da, db, q, color, ls, lbl, (ra_c, rb_c) in specs:
        fx, fy = bipartite_pareto_curve(da, db, q)
        ax_b.plot(fx, fy, linestyle=ls, color=color, lw=1.7, label=lbl)
        ac = alpha_crit(da, q, 1.0)[0]
        cx = (ra_c / ((1.0 + q * ra_c) * ((1.0 + rb_c) ** (da - 1)))) / ac
        cy = (rb_c / ((1.0 + q * rb_c) * ((1.0 + ra_c) ** (db - 1)))) / ac
        ax_b.scatter([cx], [cy], s=36, color=color, edgecolor="white", linewidth=0.8, zorder=6)

    ax_b.set_title(r"(b) Bipartite Bidisks Normalized to $\alpha_c(\Delta_A)$", fontsize=8.5, fontweight="bold", color=DARK_NAVY, pad=6)
    ax_b.set_xlabel(r"High-degree sublattice $\alpha_A / \alpha_c(\Delta_A, q, 1)$")
    ax_b.set_ylabel(r"Low-degree sublattice $\alpha_B / \alpha_c(\Delta_A, q, 1)$")
    ax_b.set_xlim(0.85, 1.88)
    ax_b.set_ylim(0.85, 2.55)
    ax_b.set_yticks([1.0, 1.5, 2.0, 2.5])
    ax_b.grid(True, linestyle=":", lw=0.6, alpha=0.55)
    ax_b.spines["top"].set_visible(False)
    ax_b.spines["right"].set_visible(False)
    ax_b.legend(frameon=True, facecolor="white", framealpha=0.95, edgecolor=RULE, loc="upper right", fontsize=6.5, handlelength=1.4, labelspacing=0.22, borderpad=0.25)

    out_pdf = outdir / "fig2_ring_bipartite_loci.pdf"
    fig.savefig(out_pdf)
    plt.close(fig)
    return out_pdf


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description="Generate figures for multi-species-lattice-gas-zero-free-polydisk.")
    parser.add_argument("-o", "--outdir", type=pathlib.Path, default=DEFAULT_OUTDIR, help="Output directory")
    args = parser.parse_args()
    outdir = args.outdir
    outdir.mkdir(parents=True, exist_ok=True)
    configure_style()

    outputs = []
    outputs.extend(build_hero(outdir))
    outputs.append(build_fig1(outdir))
    outputs.append(build_fig2(outdir))

    lines = []
    for p in outputs:
        lines.append(f"{p.name}: bytes={p.stat().st_size} sha256={sha256_file(p)}")
    (outdir / "figures.out").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
