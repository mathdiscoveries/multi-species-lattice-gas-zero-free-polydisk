/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Shared Public Definitions for `MultiSpeciesLatticeGas`

Unified definition surface for multi-species repulsive and dissipative lattice gases on finite
simple graphs, mirrored verbatim in `Challenge.lean` so Palomar Comparator kernel expressions
match identically.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MultiSpeciesLatticeGas

/-- Symmetry of two-site species Boltzmann couplings `W^{(uv)}_{c, c'} = W^{(vu)}_{c', c}`. -/
def IsSymmetricCoupling {V : Type} {q : ℕ} (W : V → V → Fin q → Fin q → ℂ) : Prop :=
  ∀ u v c c', W u v c c' = W v u c' c

/-- Dissipative (repulsive/oscillatory) coupling disk `|W^{(uv)}_{c, c'}| ≤ 1` on edges of `G`. -/
def IsDissipativeCoupling {V : Type} {q : ℕ} (G : SimpleGraph V)
    (W : V → V → Fin q → Fin q → ℂ) : Prop :=
  ∀ u v, G.Adj u v → ∀ c c', ‖W u v c c'‖ ≤ 1

/-- Two-site Boltzmann factor for a configuration `σ : V → Option (Fin q)` (`none` = vacancy). -/
abbrev siteBondWeight {V : Type} {q : ℕ}
    (W : V → V → Fin q → Fin q → ℂ) (σ : V → Option (Fin q)) (u v : V) : ℂ :=
  match σ u, σ v with
  | some c, some c' => W u v c c'
  | _, _ => 1

/-- Multi-species grand canonical partition function `Ξ_G(S; λ, W)` restricted to configurations
supported on active vertex subset `S ⊆ V` (`σ(v) = none` for `v ∉ S`). -/
noncomputable def grandPartition {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) : ℂ :=
  ∑ σ : V → Option (Fin q),
    if (∀ v, v ∉ S → σ v = none) then
      (∏ v ∈ S, match σ v with | none => 1 | some c => lam v c) *
      (∏ e ∈ G.edgeFinset,
        Sym2.lift ⟨siteBondWeight W σ, fun u v =>
          Option.casesOn (motive := fun a =>
            (match a, σ v with | some c, some c' => W u v c c' | _, _ => (1 : ℂ)) =
            (match σ v, a with | some c, some c' => W v u c c' | _, _ => (1 : ℂ))) (σ u)
            (Option.casesOn (motive := fun b =>
              (1 : ℂ) = (match b, (none : Option (Fin q)) with
                | some c, some c' => W v u c c' | _, _ => (1 : ℂ)))
              (σ v) rfl (fun _ => rfl))
            (fun c => Option.casesOn (motive := fun b =>
              (match some c, b with | some c, some c' => W u v c c' | _, _ => (1 : ℂ)) =
              (match b, some c with | some c, some c' => W v u c c' | _, _ => (1 : ℂ)))
              (σ v) rfl (fun c' => hW u v c c'))⟩ e)
    else 0

/-- Neighbor-damped site fugacity `λ^{(u, c, W)}` obtained upon conditioning site `u` to carry
species `c` and deleting `u`. -/
def dampedFugacity {V : Type} {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (c : Fin q)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) : V → Fin q → ℂ :=
  fun v c' => if G.Adj u v then W u v c c' * lam v c' else lam v c'

/-- Single-site fugacity rescaling `λ̃_{v, c} = m_c λ_{v, c}` (unchanged off site `v`). -/
def rescaledSiteFugacity {V : Type} [DecidableEq V] {q : ℕ}
    (lam : V → Fin q → ℂ) (v : V) (m : Fin q → ℂ) : V → Fin q → ℂ :=
  fun x c => if x = v then m c * lam v c else lam x c

/-- Pinned species-`c` occupation ratio `z_c(v) = λ_{v, c} Ξ_G(S \ {v}; λ^{(v,c,W)}) / Ξ_G(S \ {v}; λ)`. -/
noncomputable def pinnedOccupationRatio {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (v : V) (c : Fin q) : ℂ :=
  lam v c * grandPartition G (S.erase v) (dampedFugacity G v c lam W) W hW /
    grandPartition G (S.erase v) lam W hW

/-- Optimal positive tree-gauge parameter `r_*(Δ, q, F)`: equal to `1 / √(q F)` for `Δ ∈ {1, 2}`
and the unique positive root of `q(Δ - 1) F r^2 + (Δ - 2) F r - 1 = 0` for `Δ ≥ 3`. -/
noncomputable def rStar (Δ q : ℕ) (F : ℝ) : ℝ :=
  match Δ with
  | 0 => 0
  | 1 => 1 / Real.sqrt ((q : ℝ) * F)
  | 2 => 1 / Real.sqrt ((q : ℝ) * F)
  | d + 3 =>
    let b : ℝ := ((d : ℝ) + 1) * F
    let a : ℝ := (q : ℝ) * ((d : ℝ) + 2) * F
    2 / (Real.sqrt (b ^ 2 + 4 * a) + b)

/-- Homogeneous `(Δ - 1)`-branching tree-gauge objective `Φ_{Δ, q, F}(r) = r / ((1 + q r)(1 + F r)^{Δ - 1})`. -/
noncomputable def treeGaugePhi (Δ q : ℕ) (F r : ℝ) : ℝ :=
  r / ((1 + (q : ℝ) * r) * (1 + F * r) ^ (Δ - 1))

/-- Bounded-degree multi-species Lee–Yang–Fisher zero-free polydisk radius `α_c(Δ, q, F)`. -/
noncomputable def alphaCrit (Δ q : ℕ) (F : ℝ) : ℝ :=
  match Δ with
  | 0 => 0
  | 1 => 1 / ((q : ℝ) + Real.sqrt ((q : ℝ) * F))
  | 2 => 1 / (Real.sqrt (q : ℝ) + Real.sqrt F) ^ 2
  | d + 3 =>
    let r := rStar (d + 3) q F
    r / ((1 + (q : ℝ) * r) * (1 + F * r) ^ (d + 2))

/-- Scott–Sokal (2005, Cor. 5.2) single-species (`q = 1`) soft-core Dobrushin objective
`r / ((1 + r)(1 + F r)^Δ)`. -/
noncomputable def scottSokalPhi (Δ : ℕ) (F r : ℝ) : ℝ :=
  r / ((1 + r) * (1 + F * r) ^ Δ)

/-- Bissacot–Fernández–Procacci–Scoppola (2011, Theorem 4, Eqs. 2.12–2.13) closed-neighborhood
cluster-expansion scalar rational objective `μ / (μ + (1 + (q - 1) μ)(1 + μ)^Δ)` at `F = 1`.
Lean formalizes this scalar rational objective directly; the finite-graph `G □ K_q` neighborhood
calculation over a triangle-free base graph `G` of maximum degree `Δ` is proved in the companion paper. -/
noncomputable def bfpsPhi (Δ q : ℕ) (μ : ℝ) : ℝ :=
  μ / (μ + (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ)

/-- Temmel (2014, Eq. 21) Returning SCUB scalar rational objective
`μ / ((1 + μ)(1 + (q - 2) μ)(1 + μ)^Δ)` at `F = 1` (attained by removing a same-site color neighbor
`ε ∈ I*(γ)`, which dominates spatial-neighbor removal for all `q ≥ 2, μ > 0`). Lean formalizes this
scalar rational objective directly; the finite-graph `G □ K_q` neighborhood calculation over a
triangle-free base graph `G` of maximum degree `Δ` is proved in the companion paper. -/
noncomputable def temmelPhi (Δ q : ℕ) (μ : ℝ) : ℝ :=
  μ / ((1 + μ) * (1 + ((q : ℝ) - 2) * μ) * (1 + μ) ^ Δ)

/-- Zero-temperature 3-state Potts antiferromagnet Boltzmann matrix (`w_0 = 0`, `w_1 = 1`, `F = 1`). -/
def pottsCoupling3 : Fin 3 → Fin 3 → ℂ :=
  fun c c' => if c = c' then 0 else 1

/-- Symmetric 3-species soft-core Widom–Rowlinson Boltzmann matrix (`w_0 = 1`, unlike occupied
weight `w_1 = 1/2`, `F = 1`; distinct from hard Widom–Rowlinson where `w_1 = 0`). -/
noncomputable def widomRowlinsonCoupling3 : Fin 3 → Fin 3 → ℂ :=
  fun c c' => if c = c' then 1 else (1 / 2 : ℂ)

/-- Vertex type of the finite `b`-ary rooted Bethe tree of depth `L`: pairs `(d, p)` where
`0 ≤ d ≤ L` is the depth and `p : Fin d → Fin b` is the root-to-vertex address. -/
abbrev BetheVertex (b L : ℕ) : Type :=
  Σ d : Fin (L + 1), Fin d.val → Fin b

/-- Directed parent-child relation on `BetheVertex b L`: `u` has depth `d`, `v` has depth `d + 1`,
and `v`'s address extends `u`'s address on its first `d` steps. -/
def betheParent (b L : ℕ) (u v : BetheVertex b L) : Prop :=
  u.1.val + 1 = v.1.val ∧ ∀ (i : Fin u.1.val) (j : Fin v.1.val), i.val = j.val → u.2 i = v.2 j

/-- Finite `b`-ary rooted Bethe tree of depth `L` as a `SimpleGraph (BetheVertex b L)`. -/
def betheTree (b L : ℕ) : SimpleGraph (BetheVertex b L) where
  Adj u v := betheParent b L u v ∨ betheParent b L v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h =>
    h.elim (fun hp => Nat.succ_ne_self u.1.val hp.1)
           (fun hp => Nat.succ_ne_self u.1.val hp.1)⟩

instance instDecidableRelBetheTree (b L : ℕ) : DecidableRel (betheTree b L).Adj :=
  fun u v =>
    haveI : Decidable (betheParent b L u v) :=
      inferInstanceAs (Decidable (u.1.val + 1 = v.1.val ∧
        ∀ (i : Fin u.1.val) (j : Fin v.1.val), i.val = j.val → u.2 i = v.2 j))
    haveI : Decidable (betheParent b L v u) :=
      inferInstanceAs (Decidable (v.1.val + 1 = u.1.val ∧
        ∀ (i : Fin v.1.val) (j : Fin u.1.val), i.val = j.val → v.2 i = u.2 j))
    inferInstanceAs (Decidable (betheParent b L u v ∨ betheParent b L v u))

/-- Species-permutationally symmetric BEG / Potts–Widom–Rowlinson Boltzmann coupling with
diagonal weight `w0` (`c = c'`) and off-diagonal weight `w1` (`c ≠ c'`). -/
def begCoupling (q : ℕ) (w0 w1 : ℂ) : Fin q → Fin q → ℂ :=
  fun c c' => if c = c' then w0 else w1

/-- `(q + 1) × (q + 1)` periodic-ring transfer matrix indexed by `Option (Fin q)` with uniform
fugacity `z` and symmetric BEG coupling `(w0, w1)`. -/
def ringTransferMatrix (q : ℕ) (z w0 w1 : ℂ) : Matrix (Option (Fin q)) (Option (Fin q)) ℂ :=
  fun s t =>
    (match s with | none => 1 | some _ => z) *
    (match s, t with | some c, some c' => if c = c' then w0 else w1 | _, _ => 1)

/-- Periodic-ring mode denominator `√F cos θ + √(q - F sin^2 θ)`. -/
noncomputable def ringModeDenomPlus (q : ℕ) (F θ : ℝ) : ℝ :=
  Real.sqrt F * Real.cos θ + Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2)

/-- Sublattice-asymmetric bipartite bidisk radius
`r_self / ((1 + q_side r_self)(1 + F_dir r_other)^{Δ_side - 1})`. -/
noncomputable def bipartiteAlpha (Δ_side q_side : ℕ) (F_dir r_self r_other : ℝ) : ℝ :=
  r_self / ((1 + (q_side : ℝ) * r_self) * (1 + F_dir * r_other) ^ (Δ_side - 1))

/-- Uniform real Boltzmann interaction matrix `W_{c, c'} = 1 - F / q` satisfying the dissipative
entry bound `|W_{c, c'}| ≤ 1` (attaining `|W_{c, c'}| = 1` only at `F = 2q`, with entries `0` at
`F = q`) and saturating the Mayer row-sum cap `F` (Boltzmann row sum `q - F`) across `0 < F ≤ 2q`. -/
noncomputable def uniformDissipativeMatrix (q : ℕ) (F : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun _ _ => 1 - F / (q : ℝ)

end MultiSpeciesLatticeGas
