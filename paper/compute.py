#!/usr/bin/env python3
"""Self-contained hermetic verification script for multi-species-lattice-gas-zero-free-polydisk.

Independently computes and verifies every numerical bound, algebraic comparison,
exact rational/polynomial identity, Bethe-tree sign-flip depth, periodic-ring
transfer-matrix pinching bracket, and sublattice bipartite bidisk certificate
reported in the manuscript.
"""

from __future__ import annotations

# Standard Library
import cmath
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction
import itertools
import math
import pathlib
import random
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

# First Party
from ouropen_emit import Emitter

getcontext().prec = 60


def alpha_crit(delta: int, q: int, f_val: float) -> tuple[float, float]:
    """Return (alpha_c(delta, q, F), r_star) for delta >= 1, q >= 1, F > 0."""
    if delta == 1:
        r_star = 1.0 / math.sqrt(q * f_val)
        return 1.0 / (q + math.sqrt(q * f_val)), r_star
    if delta == 2:
        r_star = 1.0 / math.sqrt(q * f_val)
        return 1.0 / ((math.sqrt(q) + math.sqrt(f_val)) ** 2), r_star
    a_coef = q * (delta - 1) * f_val
    b_coef = (delta - 2) * f_val
    disc = b_coef * b_coef + 4.0 * a_coef
    r_star = (-b_coef + math.sqrt(disc)) / (2.0 * a_coef)
    alpha = r_star / ((1.0 + q * r_star) * ((1.0 + f_val * r_star) ** (delta - 1)))
    return alpha, r_star


def alpha_crit_dec(delta: int, q: int, f_val: int) -> Decimal:
    """High-precision Decimal evaluation of alpha_c(delta, q, F) for delta >= 3."""
    a_coef = Decimal(q * (delta - 1) * f_val)
    b_coef = Decimal((delta - 2) * f_val)
    disc = (b_coef * b_coef + Decimal(4) * a_coef).sqrt()
    r_star = Decimal(2) / (disc + b_coef)
    return r_star / ((Decimal(1) + Decimal(q) * r_star) * ((Decimal(1) + Decimal(f_val) * r_star) ** (delta - 1)))


def alpha_scott_sokal_soft_dec(delta: int, f_dec: Decimal) -> Decimal:
    """Scott-Sokal (2005, Cor. 5.2) and Neumann (2025, Thm. 2.1) q=1 soft-core bound."""
    return alpha_crit_dec_any(delta + 1, 1, f_dec)


def alpha_bfps_potts_dec(delta: int, q: int) -> Decimal:
    """True BFPS (2011, Thm. 4) bound on triangle-free G [] K_q hard q-Potts (and 2-WR):
    max_{mu>0} mu / (mu + (1 + (q-1)mu)(1+mu)^delta) = sub / (1 + sub).
    """
    sub = alpha_crit_dec_any(delta + 1, q - 1, Decimal(1))
    return sub / (Decimal(1) + sub)


def alpha_temmel_potts_dec(delta: int, q: int) -> Decimal:
    """True Temmel (2014, Eq. 21) Returning SCUB on triangle-free G [] K_q hard q-Potts (and 2-WR):
    max_{mu>0} mu / ((1 + mu)(1 + (q-2)mu)(1 + mu)^delta).
    """
    if q == 2:
        return (Decimal(delta) ** delta) / (Decimal(delta + 1) ** (delta + 1))
    return alpha_crit_dec_any(delta + 2, q - 2, Decimal(1))


def wr3_conflict_polynomials(delta: int) -> tuple[list[int], list[int], list[int]]:
    """Exact coefficients of Xi_{I*}, Xi_{I*\\{eps_v}}, Xi_{I*\\{eps_u}} for 3-WR on triangle-free deg-delta graph."""
    n_verts = 2 + 2 * delta
    edges = [(0, 1)]
    for u_idx in range(delta):
        u2, u3 = 2 + 2 * u_idx, 3 + 2 * u_idx
        edges.append((u2, u3))
        edges.append((0, u3))
        edges.append((1, u2))

    def count_indep(forbidden: int = 0) -> list[int]:
        coeffs = [0] * (n_verts + 1)
        for mask in range(1 << n_verts):
            if mask & forbidden:
                continue
            ok = True
            for a_i, b_i in edges:
                if (mask >> a_i) & 1 and (mask >> b_i) & 1:
                    ok = False
                    break
            if ok:
                coeffs[mask.bit_count()] += 1
        return coeffs

    return count_indep(0), count_indep(1 << 0), count_indep(1 << 2)


def eval_poly_dec(coeffs: list[int], mu: Decimal) -> Decimal:
    total = Decimal(0)
    mu_pow = Decimal(1)
    for c_val in coeffs:
        if c_val:
            total += Decimal(c_val) * mu_pow
        mu_pow *= mu
    return total


def max_univar_dec(fn) -> Decimal:
    """High-precision unimodal maximization over (0, 2)."""
    lo, hi = Decimal("1e-7"), Decimal("2.0")
    gr = (Decimal(5).sqrt() - Decimal(1)) / Decimal(2)
    for _ in range(190):
        c_pt = hi - gr * (hi - lo)
        d_pt = lo + gr * (hi - lo)
        if fn(c_pt) > fn(d_pt):
            hi = d_pt
        else:
            lo = c_pt
    return fn((lo + hi) / Decimal(2))


def grand_partition(
    num_v: int,
    edges: list[tuple[int, int]],
    q: int,
    lam: list[list[complex]],
    weights: dict[tuple[int, int], list[list[complex]]],
) -> complex:
    """Exact state-sum grand partition function Xi_G(lam; W)."""
    total = 0j
    for sigma in itertools.product(range(q + 1), repeat=num_v):
        term = 1.0 + 0j
        for v_idx, state in enumerate(sigma):
            if state != 0:
                term *= lam[v_idx][state - 1]
        if term == 0j:
            continue
        for u_idx, v_idx in edges:
            su, sv = sigma[u_idx], sigma[v_idx]
            if su != 0 and sv != 0:
                term *= weights[(u_idx, v_idx)][su - 1][sv - 1]
                if term == 0j:
                    break
        total += term
    return total


def grand_partition_fraction(
    num_v: int,
    edges: list[tuple[int, int]],
    q: int,
    z_val: Fraction,
    w_mat: list[list[Fraction]],
) -> Fraction:
    """Exact Fraction state-sum partition function for uniform fugacity and edge matrix."""
    total = Fraction(0)
    for sigma in itertools.product(range(q + 1), repeat=num_v):
        occ = sum(1 for s in sigma if s != 0)
        term = z_val ** occ
        for u_idx, v_idx in edges:
            su, sv = sigma[u_idx], sigma[v_idx]
            if su != 0 and sv != 0:
                term *= w_mat[su - 1][sv - 1]
        total += term
    return total


def bethe_tree_first_sign_flip(delta: int, q: int, f_val: float, eps_rel: float) -> tuple[int, float]:
    """Smallest depth L >= 1 where Xi_{T_L(delta-1)}(-alpha; W) <= 0 for alpha = (1 + eps_rel)*alpha_c."""
    ac, _ = alpha_crit(delta, q, f_val)
    alpha = ac * (1.0 + eps_rel)
    branch = delta - 1
    a_val = 1.0
    b_val = -alpha
    for depth in range(1, 5000):
        tot_child = a_val + q * b_val
        damp_child = a_val + (q - f_val) * b_val
        if tot_child <= 0.0:
            return depth - 1, tot_child
        xi_root = (tot_child ** branch) - q * alpha * (damp_child ** branch)
        if xi_root <= 0.0:
            return depth, xi_root / (tot_child ** branch)
        ratio = damp_child / tot_child
        a_val = 1.0
        b_val = -alpha * (ratio ** branch)
    return -1, a_val + q * b_val


def bethe_tree_sign_dec(delta: int, q: int, f_val: int, eps_num: int, eps_den: int, depth: int) -> Decimal:
    """High-precision normalized evaluation (A_L + q*B_L)/A_{L-1} check for betheTree(delta-1, depth)."""
    ac_dec = (
        Decimal(1) / ((Decimal(q).sqrt() + Decimal(f_val).sqrt()) ** 2)
        if delta == 2
        else alpha_crit_dec(delta, q, f_val)
    )
    alpha = ac_dec * Decimal(eps_den + eps_num) / Decimal(eps_den)
    branch = delta - 1
    r_cur = alpha  # R_0 = -B_0/A_0 = alpha
    for step in range(1, depth + 1):
        tot = Decimal(1) - Decimal(q) * r_cur
        damp = Decimal(1) - Decimal(q - f_val) * r_cur
        if step == depth:
            return (tot ** branch) - Decimal(q) * alpha * (damp ** branch)
        if tot <= Decimal(0):
            return tot
        r_cur = alpha * ((damp / tot) ** branch)
    return Decimal(1) - Decimal(q) * r_cur


def ring_transfer_formula(n_sites: int, q: int, lam: complex, w0: float, w1: float) -> complex:
    """Closed-form transfer-matrix trace on periodic ring C_n."""
    f_val = (1.0 - w0) + (q - 1) * (1.0 - w1)
    tr_2 = 1.0 + (q - f_val) * lam
    disc = cmath.sqrt(tr_2 * tr_2 + 4.0 * f_val * lam)
    mu_plus = 0.5 * (tr_2 + disc)
    mu_minus = 0.5 * (tr_2 - disc)
    return (mu_plus ** n_sites) + (mu_minus ** n_sites) + (q - 1) * (((w0 - w1) * lam) ** n_sites)


def ring_mode_denom_plus(q: int, f_val: float, theta: float) -> float:
    """D_q(F, theta) = sqrt(F)*cos(theta) + sqrt(q - F*sin(theta)^2)."""
    return math.sqrt(f_val) * math.cos(theta) + math.sqrt(q - f_val * (math.sin(theta) ** 2))


def ring_leading_real_zero(n_sites: int, q: int, w0: float, w1: float) -> tuple[float, float, float]:
    """Locate leading negative real zero of Xi_{C_n} inside (-1/D_n^2, -alpha_c)."""
    f_val = (1.0 - w0) + (q - 1) * (1.0 - w1)
    ac, _ = alpha_crit(2, q, f_val)
    denom = ring_mode_denom_plus(q, f_val, math.pi / n_sites)
    lam_hi = -ac
    lam_lo = -1.0 / (denom * denom)
    val_hi = ring_transfer_formula(n_sites, q, lam_hi, w0, w1).real
    val_lo = ring_transfer_formula(n_sites, q, lam_lo, w0, w1).real
    assert val_hi > 0.0 and val_lo < 0.0
    for _ in range(90):
        mid = 0.5 * (lam_lo + lam_hi)
        if ring_transfer_formula(n_sites, q, mid, w0, w1).real > 0.0:
            lam_hi = mid
        else:
            lam_lo = mid
    return 0.5 * (lam_lo + lam_hi), ac, 1.0 / (denom * denom)


def ring_mode_denom_plus_dec(q: int, f_val: int, n_sites: int) -> Decimal:
    """50-digit Decimal evaluation of D_q(F, pi/n) via convergent Taylor series."""
    pi_dec = Decimal("3.1415926535897932384626433832795028841971693993751058209749")
    theta = pi_dec / Decimal(n_sites)
    theta2 = theta * theta
    cos_t = Decimal(1)
    sin_t = theta
    c_term = Decimal(1)
    s_term = theta
    for k in range(1, 30):
        c_term = -c_term * theta2 / Decimal((2 * k - 1) * (2 * k))
        s_term = -s_term * theta2 / Decimal((2 * k) * (2 * k + 1))
        cos_t += c_term
        sin_t += s_term
    return Decimal(f_val).sqrt() * cos_t + (Decimal(q) - Decimal(f_val) * sin_t * sin_t).sqrt()


def alpha_crit_dec_any(delta: int, q: int, f_val: Decimal) -> Decimal:
    """High-precision Decimal evaluation of alpha_c(delta, q, F) for any delta >= 1."""
    qd = Decimal(q)
    if delta == 1:
        return Decimal(1) / (qd + (qd * f_val).sqrt())
    if delta == 2:
        return Decimal(1) / ((qd.sqrt() + f_val.sqrt()) ** 2)
    a_coef = qd * Decimal(delta - 1) * f_val
    b_coef = Decimal(delta - 2) * f_val
    disc = (b_coef * b_coef + Decimal(4) * a_coef).sqrt()
    r_star = Decimal(2) / (disc + b_coef)
    return r_star / ((Decimal(1) + qd * r_star) * ((Decimal(1) + f_val * r_star) ** (delta - 1)))


def quantize_outward(val: Decimal, places: str, rounding: str) -> Decimal:
    """Quantize a high-precision Decimal explicitly upward (ROUND_CEILING) or downward (ROUND_FLOOR)."""
    return val.quantize(Decimal(places), rounding=rounding)


def bipartite_alpha_frac(delta_side: int, q_side: int, f_dir: int, r_self: Fraction, r_other: Fraction) -> Fraction:
    """Exact rational bipartiteAlpha(delta_side, q_side, f_dir, r_self, r_other)."""
    return r_self / ((1 + q_side * r_self) * ((1 + f_dir * r_other) ** (delta_side - 1)))


def main() -> int:
    e = Emitter()

    # -------------------------------------------------------------------------
    # 1. Polydisk Comparison Table (11 physical benchmarks)
    # -------------------------------------------------------------------------
    cases = [
        ("c1_sc1d", 2, 1, 0.5, "Soft-core gas (1D/cycle)"),
        ("c2_scsq", 4, 1, 0.5, "Soft-core gas (square)"),
        ("c3_p2_d2", 2, 2, 1.0, "Dilute 2-Ising"),
        ("c4_p3_d2", 2, 3, 1.0, "Dilute 3-Potts (ring)"),
        ("c5_p3_d3", 3, 3, 1.0, "Dilute 3-Potts (honeycomb)"),
        ("c6_p3_d4", 4, 3, 1.0, "Dilute 3-Potts (square)"),
        ("c7_p3_d6", 6, 3, 1.0, "Dilute 3-Potts (cubic)"),
        ("c8_p4_d4", 4, 4, 1.0, "Dilute 4-Potts (square)"),
        ("c9_wr2", 4, 2, 1.0, "2-species WR"),
        ("c10_wr3", 4, 3, 2.0, "3-species WR"),
        ("c11_beg", 4, 2, 0.8, "BEG spin-1 gas"),
    ]
    c_wr3_full, c_wr3_ev, c_wr3_eu = wr3_conflict_polynomials(4)
    # Cross-check brute-force 2^10 independent-set sums against closed forms (1+2x)^4 + 2x(1+x)^4 etc.
    c_wr3_full_cf = [math.comb(4, k) * (2 ** k) + (2 * math.comb(4, k - 1) if k >= 1 else 0) for k in range(11)]
    c_wr3_ev_cf = [math.comb(4, k) * (2 ** k) + (math.comb(4, k - 1) if k >= 1 else 0) for k in range(11)]
    e.check("wr3_conflict_full_exact", c_wr3_full == c_wr3_full_cf)
    e.check("wr3_conflict_epsv_exact", c_wr3_ev == c_wr3_ev_cf)
    e.check("wr3_epsv_dom_epsu", all(a >= b for a, b in zip(c_wr3_ev, c_wr3_eu)))

    bfps_gains: list[Decimal] = []
    tem_gains: list[Decimal] = []
    for tag, delta, q, f_val, _label in cases:
        _, rs = alpha_crit(delta, q, f_val)
        f_dec = Decimal(str(f_val))
        ac_dec = alpha_crit_dec_any(delta, q, f_dec)
        # Directed outward rounding: certified radius alpha_c rounds DOWN;
        # benchmark comparisons round UP; conservative gains round DOWN.
        ac_lb = quantize_outward(ac_dec, "0.000001", ROUND_FLOOR)
        e.check(f"{tag}_ac_outward_lb", ac_lb <= ac_dec)
        e.emit(f"{tag}_ac", ac_lb)
        e.emit(f"{tag}_rstar", rs, fmt=".5f")
        if q == 1:
            ss_dec = alpha_scott_sokal_soft_dec(delta, f_dec)
            ss_ub = quantize_outward(ss_dec, "0.000001", ROUND_CEILING)
            gain_ss = (ac_dec / ss_dec - Decimal(1)) * Decimal(100)
            gain_ss_lb = quantize_outward(gain_ss, "0.01", ROUND_FLOOR)
            e.check(f"{tag}_strict_ss", ac_dec > ss_dec)
            e.check(f"{tag}_ss_outward_ub", ss_ub >= ss_dec)
            e.check(f"{tag}_gain_ss_outward_lb", gain_ss_lb <= gain_ss)
            e.emit(f"{tag}_ss", ss_ub)
            e.emit(f"{tag}_g_ss", gain_ss_lb)
        elif abs(f_val - 1.0) < 1e-12 and q >= 2:
            # Dilute hard q-Potts (and 2-species WR, which shares the same (1+mu)^{delta+1} I*(gamma))
            bfps_dec = alpha_bfps_potts_dec(delta, q)
            tem_dec = alpha_temmel_potts_dec(delta, q)
            bfps_ub = quantize_outward(bfps_dec, "0.000001", ROUND_CEILING)
            tem_ub = quantize_outward(tem_dec, "0.000001", ROUND_CEILING)
            gain_bfps = (ac_dec / bfps_dec - Decimal(1)) * Decimal(100)
            gain_tem = (ac_dec / tem_dec - Decimal(1)) * Decimal(100)
            gain_bfps_lb = quantize_outward(gain_bfps, "0.01", ROUND_FLOOR)
            gain_tem_lb = quantize_outward(gain_tem, "0.01", ROUND_FLOOR)
            bfps_gains.append(gain_bfps)
            tem_gains.append(gain_tem)
            e.check(f"{tag}_strict_bfps", ac_dec > bfps_dec)
            e.check(f"{tag}_strict_tem", ac_dec > tem_dec)
            e.check(f"{tag}_bfps_outward_ub", bfps_ub >= bfps_dec)
            e.check(f"{tag}_tem_outward_ub", tem_ub >= tem_dec)
            e.check(f"{tag}_gain_bfps_lb", gain_bfps_lb <= gain_bfps)
            e.check(f"{tag}_gain_tem_lb", gain_tem_lb <= gain_tem)
            e.emit(f"{tag}_bfps", bfps_ub)
            e.emit(f"{tag}_g_bfps", gain_bfps_lb)
            e.emit(f"{tag}_tem", tem_ub)
            e.emit(f"{tag}_g_tem", gain_tem_lb)
        elif tag == "c10_wr3":
            bfps_dec = max_univar_dec(lambda m: m / (m + eval_poly_dec(c_wr3_full, m)))
            tem_dec = max_univar_dec(lambda m: m / ((Decimal(1) + m) * max(eval_poly_dec(c_wr3_ev, m), eval_poly_dec(c_wr3_eu, m))))
            bfps_ub = quantize_outward(bfps_dec, "0.000001", ROUND_CEILING)
            tem_ub = quantize_outward(tem_dec, "0.000001", ROUND_CEILING)
            gain_bfps = (ac_dec / bfps_dec - Decimal(1)) * Decimal(100)
            gain_tem = (ac_dec / tem_dec - Decimal(1)) * Decimal(100)
            gain_bfps_lb = quantize_outward(gain_bfps, "0.01", ROUND_FLOOR)
            gain_tem_lb = quantize_outward(gain_tem, "0.01", ROUND_FLOOR)
            bfps_gains.append(gain_bfps)
            tem_gains.append(gain_tem)
            e.check(f"{tag}_strict_bfps", ac_dec > bfps_dec)
            e.check(f"{tag}_strict_tem", ac_dec > tem_dec)
            e.check(f"{tag}_bfps_outward_ub", bfps_ub >= bfps_dec)
            e.check(f"{tag}_tem_outward_ub", tem_ub >= tem_dec)
            e.check(f"{tag}_gain_bfps_lb", gain_bfps_lb <= gain_bfps)
            e.check(f"{tag}_gain_tem_lb", gain_tem_lb <= gain_tem)
            e.emit(f"{tag}_bfps", bfps_ub)
            e.emit(f"{tag}_g_bfps", gain_bfps_lb)
            e.emit(f"{tag}_tem", tem_ub)
            e.emit(f"{tag}_g_tem", gain_tem_lb)
        else:
            # Fractional BEG spin-1 (w0=w1=0.6): outside unweighted hard-core polymer BFPS/Temmel criteria
            e.check("c11_beg_positive_ac", ac_dec > Decimal("0.098"))

    # Exact Honeycomb 3-Potts (Delta=3, q=3, F=1) check: r* = 1/3, alpha_c = 3/32 = 0.09375
    r_hc = Fraction(1, 3)
    ac_hc = r_hc / ((1 + 3 * r_hc) * ((1 + r_hc) ** 2))
    e.check("honeycomb_3potts_exact", abs(alpha_crit(3, 3, 1.0)[0] - float(ac_hc)) < 1e-15)
    shifted_23_u = Fraction(1, 3)
    shifted_23_val = shifted_23_u / ((1 + 2 * shifted_23_u) * ((1 + shifted_23_u) ** 2))
    e.check("shifted_23_beats_tem23", shifted_23_val == Fraction(9, 80) and shifted_23_val > Fraction(27, 256))
    for d_sh in (1, 2, 3, 4):
        for q_sh in (2, 3, 4):
            e.check(
                f"shifted_species_lt_{d_sh}_{q_sh}",
                alpha_crit_dec_any(d_sh + 1, q_sh - 1, Decimal(1)) < alpha_crit_dec_any(d_sh, q_sh, Decimal(1)),
            )
    e.emit("honeycomb_ac_frac", ac_hc)
    e.emit("bfps_gain_min_1d", quantize_outward(min(bfps_gains), "0.1", ROUND_FLOOR))
    e.emit("bfps_gain_max_1d", quantize_outward(max(bfps_gains), "0.1", ROUND_FLOOR))
    e.emit("tem_gain_min_1d", quantize_outward(min(tem_gains), "0.1", ROUND_FLOOR))
    e.emit("tem_gain_max_1d", quantize_outward(max(tem_gains), "0.1", ROUND_FLOOR))

    # -------------------------------------------------------------------------
    # 2. Ferromagnetic K_11 Lee-Yang Counterexample (C09)
    # -------------------------------------------------------------------------
    ac10_exact = Fraction(9 ** 9, 10 ** 10)
    z_k11 = Fraction(-1, 32)
    xi_k11 = sum(
        math.comb(11, k) * (2 ** (k * (k - 1) // 2)) * (z_k11 ** k)
        for k in range(12)
    )
    e.check("k11_exact_zero", xi_k11 == 0)
    e.check("k11_inside_alphac", abs(z_k11) < ac10_exact)
    e.emit("k11_ac_exact", float(ac10_exact), fmt=".10f")
    e.emit("k11_z_abs", float(abs(z_k11)), fmt=".5f")

    # -------------------------------------------------------------------------
    # 3. Tree Mayer-Sum Universality (C14) & K_3 Potts vs WR (C15)
    # -------------------------------------------------------------------------
    w_potts3 = [[Fraction(0 if i == j else 1) for j in range(3)] for i in range(3)]
    w_wr3 = [[Fraction(1 if i == j else Fraction(1, 2)) for j in range(3)] for i in range(3)]
    w_iso3 = [[Fraction(2, 3) for _ in range(3)] for _ in range(3)]
    w_asym3 = [
        [Fraction(1, 5), Fraction(9, 10), Fraction(9, 10)],
        [Fraction(9, 10), Fraction(2, 5), Fraction(7, 10)],
        [Fraction(9, 10), Fraction(7, 10), Fraction(2, 5)],
    ]
    for row in w_potts3 + w_wr3 + w_iso3 + w_asym3:
        e.check("q3_row_sum_2", sum(row) == 2)

    tree_edges = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6)]
    tree_lams = [
        [0.11 + 0.07j] * 3,
        [-0.09 + 0.04j] * 3,
        [0.05 - 0.12j] * 3,
        [-0.13 - 0.02j] * 3,
        [0.08 + 0.09j] * 3,
        [-0.06 + 0.11j] * 3,
        [0.14 - 0.03j] * 3,
    ]
    w_cplx = lambda mat: {edge: [[complex(float(x), 0.0) for x in r] for r in mat] for edge in tree_edges}
    xi_tp = grand_partition(7, tree_edges, 3, tree_lams, w_cplx(w_potts3))
    xi_tw = grand_partition(7, tree_edges, 3, tree_lams, w_cplx(w_wr3))
    xi_ti = grand_partition(7, tree_edges, 3, tree_lams, w_cplx(w_iso3))
    xi_ta = grand_partition(7, tree_edges, 3, tree_lams, w_cplx(w_asym3))
    tree_max_diff = max(abs(xi_tp - xi_tw), abs(xi_tp - xi_ti), abs(xi_tp - xi_ta))
    e.check("tree_universality_match", tree_max_diff < 1e-12)

    k3_edges = [(0, 1), (1, 2), (0, 2)]
    for z_test in (Fraction(0), Fraction(1, 5), Fraction(1, 3), Fraction(2, 3), Fraction(1)):
        diff_k3 = (
            grand_partition_fraction(3, k3_edges, 3, z_test, w_potts3)
            - grand_partition_fraction(3, k3_edges, 3, z_test, w_wr3)
        )
        e.check(f"k3_diff_exact_{z_test}", diff_k3 == Fraction(-9, 4) * (z_test ** 3))
    k3_p_02 = grand_partition_fraction(3, k3_edges, 3, Fraction(1, 5), w_potts3)
    k3_w_02 = grand_partition_fraction(3, k3_edges, 3, Fraction(1, 5), w_wr3)
    e.emit("k3_potts_02", float(k3_p_02), fmt=".3f")
    e.emit("k3_wr_02", float(k3_w_02), fmt=".3f")
    e.emit("k3_gap_02", float(abs(k3_p_02 - k3_w_02)), fmt=".3f")

    # -------------------------------------------------------------------------
    # 4. Bethe-Tree Sign-Flip Depths (C17, b = Delta - 1 at root & internal)
    # -------------------------------------------------------------------------
    bethe_cases = [
        ("bethe_d3_5pct_L", 3, 3, 1, 5, 100),
        ("bethe_d3_1pct_L", 3, 3, 1, 1, 100),
        ("bethe_d4_5pct_L", 4, 3, 1, 5, 100),
        ("bethe_d4q2_2pct_L", 4, 2, 1, 2, 100),
    ]
    for key, delta, q, f_int, eps_num, eps_den in bethe_cases:
        l_flip, _ = bethe_tree_first_sign_flip(delta, q, float(f_int), eps_num / eps_den)
        prev_sign = bethe_tree_sign_dec(delta, q, f_int, eps_num, eps_den, l_flip - 1)
        curr_sign = bethe_tree_sign_dec(delta, q, f_int, eps_num, eps_den, l_flip)
        e.check(f"{key}_first_flip_dec", prev_sign > Decimal("1e-6") and curr_sign <= Decimal("-1e-6"))
        e.emit(key, l_flip)

    # -------------------------------------------------------------------------
    # 5. Periodic Rings C_n (C18-C20)
    # -------------------------------------------------------------------------
    c6_edges = [(idx, (idx + 1) % 6) for idx in range(6)]
    w_beg_6 = [[0.25 + 0j if i == j else 0.85 + 0j for j in range(3)] for i in range(3)]
    lam_c6 = -0.11 + 0.06j
    xi_c6_enum = grand_partition(6, c6_edges, 3, [[lam_c6] * 3 for _ in range(6)], {edge: w_beg_6 for edge in c6_edges})
    xi_c6_tm = ring_transfer_formula(6, 3, lam_c6, 0.25, 0.85)
    c6_err = abs(xi_c6_enum - xi_c6_tm)
    e.check("ring_c6_trace_match", c6_err < 1e-13)

    # C_5 disorder variety exact zeros (w0=w1=0.5, q=2, F=1)
    for k_mode in (0, 1):
        theta = (2 * k_mode + 1) * math.pi / 10.0
        lam_mode = -1.0 / (ring_mode_denom_plus(2, 1.0, theta) ** 2)
        res = abs(ring_transfer_formula(5, 2, lam_mode, 0.5, 0.5))
        e.check(f"ring_c5_disorder_mode_{k_mode}", res < 1e-12)

    # 3-Potts (q=3, w0=0, w1=1, F=1) even ring O(1/n^2) pinching (outward lower alpha_c, upper 1/D_n^2)
    ac_ring_3_dec = alpha_crit_dec_any(2, 3, Decimal(1))
    ac_ring_3_lb = quantize_outward(ac_ring_3_dec, "0.000001", ROUND_FLOOR)
    e.check("ring_ac_q3_outward_lb", ac_ring_3_lb <= ac_ring_3_dec)
    e.emit("ring_ac_q3", ac_ring_3_lb)
    c4_exact_invdn2 = (Decimal(3) - Decimal(5).sqrt()) / Decimal(4)
    e.check("ring_c4_exact_dn2", abs(Decimal(1) / (ring_mode_denom_plus_dec(3, 1, 4) ** 2) - c4_exact_invdn2) < Decimal("1e-45"))
    for n_sites in (4, 6, 8, 12, 20, 40):
        z0, ac2, inv_dn2 = ring_leading_real_zero(n_sites, 3, 0.0, 1.0)
        dn_dec = ring_mode_denom_plus_dec(3, 1, n_sites)
        inv_dn2_dec = Decimal(1) / (dn_dec * dn_dec)
        inv_dn2_ub = quantize_outward(inv_dn2_dec, "0.000001", ROUND_CEILING)
        spin_test = 2.0 * ((1.0 / ring_mode_denom_plus(3, 1.0, math.pi / n_sites)) ** n_sites)
        ub_formula = ac2 + 2.0 * (math.pi ** 2) * ac2 / (n_sites * n_sites)
        e.check(f"ring_c{n_sites}_spin_subdom", spin_test < 2.0)
        e.check(f"ring_c{n_sites}_sandwich", ac2 < abs(z0) < inv_dn2 <= ub_formula + 1e-15)
        e.check(f"ring_c{n_sites}_outward_ub", inv_dn2_ub >= inv_dn2_dec)
        gap = abs(z0) - ac2
        scaled_gap = gap * (n_sites * n_sites)
        e.emit(f"ring_c{n_sites}_absz", abs(z0), fmt=".6f")
        e.emit(f"ring_c{n_sites}_invdn2", inv_dn2_ub)
        e.emit(f"ring_c{n_sites}_n2gap", scaled_gap, fmt=".4f")

    # -------------------------------------------------------------------------
    # 6. Bipartite Sublattice Bidisk Certificates (C21-C23)
    # -------------------------------------------------------------------------
    # Rational brackets (r_lo, r_hi) for r_*(Delta_A, q, 1) from PeriodicRingAndBipartite.lean
    rstar_brackets = {
        (4, 3): (Fraction(240253, 1000000), Fraction(240254, 1000000)),
        (4, 2): (Fraction(274291, 1000000), Fraction(274292, 1000000)),
        (6, 3): (Fraction(157259, 1000000), Fraction(157260, 1000000)),
    }
    for (da_b, q_b), (r_lo, r_hi) in rstar_brackets.items():
        quad_lo = q_b * (da_b - 1) * (r_lo ** 2) + (da_b - 2) * r_lo
        quad_hi = q_b * (da_b - 1) * (r_hi ** 2) + (da_b - 2) * r_hi
        e.check(f"prop23_bracket_{da_b}_{q_b}", quad_lo < 1 < quad_hi)
        e.emit(f"prop23_{da_b}{q_b}_lo", Decimal(r_lo.numerator) / Decimal(r_lo.denominator), fmt=".6f")
        e.emit(f"prop23_{da_b}{q_b}_hi", Decimal(r_hi.numerator) / Decimal(r_hi.denominator), fmt=".6f")

    bip_specs = [
        ("lieb_q3", 4, 2, 3, Fraction(1873, 3641), Fraction(125, 462), Fraction(13474, 10000)),
        ("lieb_q2", 4, 2, 2, Fraction(2497, 4073), Fraction(826, 2601), Fraction(14065, 10000)),
        ("dice_q3", 6, 3, 3, Fraction(1030, 3481), Fraction(709, 3983), Fraction(13422, 10000)),
        ("hhex_q3", 3, 2, 3, Fraction(61, 113), Fraction(995, 2788), Fraction(11939, 10000)),
    ]
    for tag, da, db, q, r_a, r_b, cert_factor in bip_specs:
        e.check(f"{tag}_prod_lt1", q * r_a * r_b < 1)
        aa = bipartite_alpha_frac(da, q, 1, r_a, r_b)
        ab = bipartite_alpha_frac(db, q, 1, r_b, r_a)
        a_min_frac = min(aa, ab)
        a_min_dec = Decimal(a_min_frac.numerator) / Decimal(a_min_frac.denominator)
        ac_dec = Decimal(3) / Decimal(32) if (da == 3 and q == 3) else alpha_crit_dec(da, q, 1)
        if (da, q) in rstar_brackets:
            r_lo, r_hi = rstar_brackets[(da, q)]
            ac_ub_frac = r_hi / ((1 + q * r_lo) * ((1 + r_lo) ** (da - 1)))
        else:
            ac_ub_frac = Fraction(3, 32)
        e.check(f"{tag}_cert_rational", cert_factor * ac_ub_frac < a_min_frac)
        cert_dec = Decimal(cert_factor.numerator) / Decimal(cert_factor.denominator)
        e.check(f"{tag}_cert_strict", a_min_dec > cert_dec * ac_dec)
        abip_lb = quantize_outward(a_min_dec, "0.000001", ROUND_FLOOR)
        e.check(f"{tag}_outward_lb", abip_lb <= a_min_dec)
        gain_dec = (a_min_dec / ac_dec - Decimal(1)) * Decimal(100)
        cert_pct_dec = (cert_dec - Decimal(1)) * Decimal(100)
        ac_ub_display = quantize_outward(ac_dec, "0.000001", ROUND_CEILING)
        e.check(f"{tag}_ac_outward_ub", ac_ub_display >= ac_dec)
        e.emit(f"{tag}_ac", ac_ub_display)
        e.emit(f"{tag}_abip", abip_lb)
        if tag != "hhex_q3":
            e.emit(f"{tag}_gain_exact", quantize_outward(gain_dec, "0.01", ROUND_FLOOR))
        e.emit(f"{tag}_gain_cert", quantize_outward(cert_pct_dec, "0.01", ROUND_FLOOR))

    # 6-vertex CuO_2 Lieb plaquette adversarial check (2 Cu deg 4, 4 O deg 2)
    lieb_edges = [(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)]
    rng = random.Random(20261202)
    aa_l3 = float(bipartite_alpha_frac(4, 3, 1, Fraction(1873, 3641), Fraction(125, 462)))
    ab_l3 = float(bipartite_alpha_frac(2, 3, 1, Fraction(125, 462), Fraction(1873, 3641)))
    w_p3_cplx = {edge: [[0.0 + 0j if i == j else 1.0 + 0j for j in range(3)] for i in range(3)] for edge in lieb_edges}
    min_lieb_xi = min(
        abs(
            grand_partition(
                6,
                lieb_edges,
                3,
                [
                    [cmath.rect(aa_l3 if v < 2 else ab_l3, rng.uniform(-math.pi, math.pi)) for _ in range(3)]
                    for v in range(6)
                ],
                w_p3_cplx,
            )
        )
        for _ in range(80)
    )
    e.check("lieb_plaquette_nonvanishing", min_lieb_xi > 0.05)

    # -------------------------------------------------------------------------
    # 7. Exact C12/C13 Witness & C24 Uniform Dissipative Sharpness Checks
    # -------------------------------------------------------------------------
    # C12 (1, 1): sup_{mu > 0} mu / (1 + 2*mu) = 1/2 = alpha_c(1, 1, 1)
    e.check(
        "bfps_11_lt_half",
        all(Fraction(m) / (Fraction(m) + (1 + Fraction(m))) < Fraction(1, 2) for m in (1, 10, 1000)),
    )
    e.check("bfps_11_approach_half", Fraction(10000) / (Fraction(10000) + 10001) > Fraction(4999, 10000))

    # C13 (2, 3): exact maximum of temmelPhi(2, 3, mu) at mu = 1/3 is 27/256
    tem23_third = Fraction(1, 3) / ((1 + Fraction(1, 3)) * (1 + Fraction(1, 3)) * ((1 + Fraction(1, 3)) ** 2))
    e.check("temmel_23_exact_27_256", tem23_third == Fraction(27, 256))

    # C24: uniformDissipativeMatrix(q, F) = 1 - F/q across 0 < F <= 2q
    for q_u in (1, 2, 3, 5):
        for f_u in (Fraction(1, 2), Fraction(q_u, 1), Fraction(2 * q_u, 1)):
            w_entry = Fraction(1, 1) - f_u / q_u
            e.check(f"unif_diss_{q_u}_{f_u}", abs(w_entry) <= 1)
            e.check(f"unif_boltz_{q_u}_{f_u}", q_u * w_entry == q_u - f_u)
            e.check(f"unif_mayer_{q_u}_{f_u}", q_u * abs(Fraction(1, 1) - w_entry) == f_u)

    # Exact rational K_2 zero for uniformDissipativeMatrix(3, 4/3) at -alpha_c(1, 3, 4/3) = -1/5
    w_unif_k2 = [[Fraction(5, 9) for _ in range(3)] for _ in range(3)]
    e.check("unif_k2_zero_exact", grand_partition_fraction(2, [(0, 1)], 3, Fraction(-1, 5), w_unif_k2) == 0)

    # Extreme F = 2q (W = -1) Bethe-tree flip check at Delta=3, q=2, F=4
    l_unif_bethe, _ = bethe_tree_first_sign_flip(3, 2, 4.0, 0.05)
    e.check(
        "unif_bethe_d3q2F4_flip",
        l_unif_bethe >= 1 and bethe_tree_sign_dec(3, 2, 4, 5, 100, l_unif_bethe) <= 0,
    )

    # Unconditional even-ring spin-sector bound: 4*(q - 1)/q^2 <= 1 < 2 for all q >= 2
    for q_ring in (2, 3, 4, 5, 10):
        e.check(f"ring_uncond_spin_cap_q{q_ring}", Fraction(4 * (q_ring - 1), q_ring * q_ring) <= 1)

    # Emit exact theorem / declaration counts matching Lean Verify.lean & comparator.json
    e.emit("num_main_groups", 6, note="input_param: 6 theorem groups in MultiSpeciesLatticeGas")
    e.emit("num_compared_theorems", 27, note="input_param: 27 compared Lean 4 statements C01-C27 in comparator.json")
    e.emit("num_main_results", 14, note="input_param: 14 core general theorems across 6 groups (Thms. 6, 7, 8, 11, 12, 13, 15, 18, 20, 23, 24, 25; Props. 14, 21)")
    e.emit("num_corollary_stmts", 2, note="input_param: 2 packaging corollaries (Thm. 19, Cor. 27)")
    e.emit("num_witness_cert_stmts", 4, note="input_param: 4 concrete witnesses and rational certificates (Props. 9, 16, 17, 26)")
    e.emit("num_supporting_stmts", 7, note="input_param: 7 supporting lemmas and identities (Thms. 1, 3; Props. 2, 10, 22; Lemmas 4, 5)")
    e.emit("num_verified_decls", 68, note="input_param: 68 #print axioms-verified declarations in Verify.lean")
    e.emit("num_sanity_theorems", 73, note="input_param: 73 public theorems in Sanity.lean (including 25 non-vacuity witnesses)")
    e.emit("num_nonvacuity_witnesses", 25, note="input_param: 25 non-vacuity witness theorems inside Sanity.lean")
    e.emit("num_barriers", 0, note="input_param: zero outside-Lean barriers")

    e.save()
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
