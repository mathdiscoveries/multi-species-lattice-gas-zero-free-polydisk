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
# Palomar Challenge: Multi-Species Repulsive Lattice Gases (`MultiSpeciesLatticeGas`)
Statement-first specification of the public definitions used by the 27 compared statements (Theorems 1–6).
Generated and checked by AI systems.
-/

@[expose] public section
namespace MultiSpeciesLatticeGas

/-! ## 1. Public Definitions Used by the Compared Statements (Mirrored in `Defs.lean`) -/
def IsSymmetricCoupling {V : Type} {q : ℕ} (W : V → V → Fin q → Fin q → ℂ) : Prop :=
  ∀ u v c c', W u v c c' = W v u c' c
def IsDissipativeCoupling {V : Type} {q : ℕ} (G : SimpleGraph V) (W : V → V → Fin q → Fin q → ℂ) : Prop :=
  ∀ u v, G.Adj u v → ∀ c c', ‖W u v c c'‖ ≤ 1
abbrev siteBondWeight {V : Type} {q : ℕ} (W : V → V → Fin q → Fin q → ℂ) (σ : V → Option (Fin q)) (u v : V) : ℂ :=
  match σ u, σ v with | some c, some c' => W u v c c' | _, _ => 1
noncomputable def grandPartition {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) : ℂ :=
  ∑ σ : V → Option (Fin q), if (∀ v, v ∉ S → σ v = none) then
    (∏ v ∈ S, match σ v with | none => 1 | some c => lam v c) *
    (∏ e ∈ G.edgeFinset, Sym2.lift ⟨siteBondWeight W σ, fun u v =>
      Option.casesOn (motive := fun a =>
        (match a, σ v with | some c, some c' => W u v c c' | _, _ => (1 : ℂ)) =
        (match σ v, a with | some c, some c' => W v u c c' | _, _ => (1 : ℂ))) (σ u)
        (Option.casesOn (motive := fun b =>
          (1 : ℂ) = (match b, (none : Option (Fin q)) with | some c, some c' => W v u c c' | _, _ => (1 : ℂ)))
          (σ v) rfl (fun _ => rfl))
        (fun c => Option.casesOn (motive := fun b =>
          (match some c, b with | some c, some c' => W u v c c' | _, _ => (1 : ℂ)) =
          (match b, some c with | some c, some c' => W v u c c' | _, _ => (1 : ℂ)))
          (σ v) rfl (fun c' => hW u v c c'))⟩ e) else 0
def dampedFugacity {V : Type} {q : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (c : Fin q)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) : V → Fin q → ℂ :=
  fun v c' => if G.Adj u v then W u v c c' * lam v c' else lam v c'
def rescaledSiteFugacity {V : Type} [DecidableEq V] {q : ℕ} (lam : V → Fin q → ℂ) (v : V) (m : Fin q → ℂ) :
    V → Fin q → ℂ := fun x c => if x = v then m c * lam v c else lam x c
noncomputable def pinnedOccupationRatio {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (v : V) (c : Fin q) : ℂ :=
  lam v c * grandPartition G (S.erase v) (dampedFugacity G v c lam W) W hW / grandPartition G (S.erase v) lam W hW
noncomputable def rStar (Δ q : ℕ) (F : ℝ) : ℝ :=
  match Δ with
  | 0 => 0
  | 1 => 1 / Real.sqrt ((q : ℝ) * F)
  | 2 => 1 / Real.sqrt ((q : ℝ) * F)
  | d + 3 => let b : ℝ := ((d : ℝ) + 1) * F; let a : ℝ := (q : ℝ) * ((d : ℝ) + 2) * F; 2 / (Real.sqrt (b ^ 2 + 4 * a) + b)
noncomputable def treeGaugePhi (Δ q : ℕ) (F r : ℝ) : ℝ := r / ((1 + (q : ℝ) * r) * (1 + F * r) ^ (Δ - 1))
noncomputable def alphaCrit (Δ q : ℕ) (F : ℝ) : ℝ :=
  match Δ with
  | 0 => 0
  | 1 => 1 / ((q : ℝ) + Real.sqrt ((q : ℝ) * F))
  | 2 => 1 / (Real.sqrt (q : ℝ) + Real.sqrt F) ^ 2
  | d + 3 => let r := rStar (d + 3) q F; r / ((1 + (q : ℝ) * r) * (1 + F * r) ^ (d + 2))
noncomputable def scottSokalPhi (Δ : ℕ) (F r : ℝ) : ℝ := r / ((1 + r) * (1 + F * r) ^ Δ)
noncomputable def bfpsPhi (Δ q : ℕ) (μ : ℝ) : ℝ := μ / (μ + (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ)
noncomputable def temmelPhi (Δ q : ℕ) (μ : ℝ) : ℝ := μ / ((1 + μ) * (1 + ((q : ℝ) - 2) * μ) * (1 + μ) ^ Δ)
def pottsCoupling3 : Fin 3 → Fin 3 → ℂ := fun c c' => if c = c' then 0 else 1
noncomputable def widomRowlinsonCoupling3 : Fin 3 → Fin 3 → ℂ := fun c c' => if c = c' then 1 else (1 / 2 : ℂ)
abbrev BetheVertex (b L : ℕ) : Type := Σ d : Fin (L + 1), Fin d.val → Fin b
def betheParent (b L : ℕ) (u v : BetheVertex b L) : Prop :=
  u.1.val + 1 = v.1.val ∧ ∀ (i : Fin u.1.val) (j : Fin v.1.val), i.val = j.val → u.2 i = v.2 j
def betheTree (b L : ℕ) : SimpleGraph (BetheVertex b L) where
  Adj u v := betheParent b L u v ∨ betheParent b L v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (fun hp => Nat.succ_ne_self u.1.val hp.1) (fun hp => Nat.succ_ne_self u.1.val hp.1)⟩
instance instDecidableRelBetheTree (b L : ℕ) : DecidableRel (betheTree b L).Adj := fun u v =>
  haveI : Decidable (betheParent b L u v) :=
    inferInstanceAs (Decidable (u.1.val + 1 = v.1.val ∧ ∀ (i : Fin u.1.val) (j : Fin v.1.val), i.val = j.val → u.2 i = v.2 j))
  haveI : Decidable (betheParent b L v u) :=
    inferInstanceAs (Decidable (v.1.val + 1 = u.1.val ∧ ∀ (i : Fin v.1.val) (j : Fin u.1.val), i.val = j.val → v.2 i = u.2 j))
  inferInstanceAs (Decidable (betheParent b L u v ∨ betheParent b L v u))
def begCoupling (q : ℕ) (w0 w1 : ℂ) : Fin q → Fin q → ℂ := fun c c' => if c = c' then w0 else w1
def ringTransferMatrix (q : ℕ) (z w0 w1 : ℂ) : Matrix (Option (Fin q)) (Option (Fin q)) ℂ :=
  fun s t => (match s with | none => 1 | some _ => z) * (match s, t with | some c, some c' => if c = c' then w0 else w1 | _, _ => 1)
noncomputable def ringModeDenomPlus (q : ℕ) (F θ : ℝ) : ℝ :=
  Real.sqrt F * Real.cos θ + Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2)
noncomputable def bipartiteAlpha (Δ_side q_side : ℕ) (F_dir r_self r_other : ℝ) : ℝ :=
  r_self / ((1 + (q_side : ℝ) * r_self) * (1 + F_dir * r_other) ^ (Δ_side - 1))
noncomputable def uniformDissipativeMatrix (q : ℕ) (F : ℝ) : Matrix (Fin q) (Fin q) ℝ := fun _ _ => 1 - F / (q : ℝ)

/-! ## 2. Compared Theorem Specifications (`C01`–`C27`) -/
theorem grandPartition_erase_add_damped {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {u : V} (hu : u ∈ S)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) :
    grandPartition G S lam W hW = grandPartition G (S.erase u) lam W hW +
      ∑ c : Fin q, lam u c * grandPartition G (S.erase u) (dampedFugacity G u c lam W) W hW := by sorry
theorem pinnedOccupationRatio_one_add_sum {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W)
    (hErase : grandPartition G (S.erase v) lam W hW ≠ 0) (hFull : grandPartition G S lam W hW ≠ 0) :
    1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c = grandPartition G S lam W hW / grandPartition G (S.erase v) lam W hW ∧
      1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c ≠ 0 := by sorry
theorem grandPartition_update_site_ratio {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) (m : Fin q → ℂ)
    (hErase : grandPartition G (S.erase v) lam W hW ≠ 0) (hFull : grandPartition G S lam W hW ≠ 0) :
    grandPartition G S (rescaledSiteFugacity lam v m) W hW / grandPartition G S lam W hW =
      1 - (∑ c : Fin q, (1 - m c) * pinnedOccupationRatio G S lam W hW v c) /
            (1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c) := by sorry
theorem single_neighbor_damping_bound {q : ℕ} (r F : ℝ) (hr : 0 < r) (hF : 0 ≤ F) (w z : Fin q → ℂ)
    (hz : ∀ c, ‖z c‖ ≤ r / (1 + (q : ℝ) * r)) (hMayer : ∑ c : Fin q, ‖1 - w c‖ ≤ F) :
    1 + ∑ c : Fin q, z c ≠ 0 ∧ ‖1 - (∑ c : Fin q, (1 - w c) * z c) / (1 + ∑ c : Fin q, z c)‖ ≤ 1 + F * r := by sorry
theorem rStar_pos_and_quad {Δ q : ℕ} {F : ℝ} (hΔ : 3 ≤ Δ) (hq : 1 ≤ q) (hF : 0 < F) :
    0 < rStar Δ q F ∧ (q : ℝ) * ((Δ : ℝ) - 1) * F * rStar Δ q F ^ 2 + ((Δ : ℝ) - 2) * F * rStar Δ q F = 1 ∧
      (q : ℝ) * F * rStar Δ q F ^ 2 < 1 := by sorry
theorem grandPartition_norm_ge_pow {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (Q : V → Finset (Fin q)) (α r : V → ℝ) (F : V → V → ℝ) (η : ℝ) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hα : ∀ v, 0 ≤ α v) (hr : ∀ v, 0 < r v) (hF_nonneg : ∀ u v, G.Adj u v → 0 ≤ F u v)
    (hMayer : ∀ u v, G.Adj u v → ∀ c ∈ Q u, ∑ c' ∈ Q v, ‖1 - W u v c c'‖ ≤ F u v)
    (hlam_in : ∀ v c, c ∈ Q v → ‖lam v c‖ ≤ α v) (hlam_out : ∀ v c, c ∉ Q v → lam v c = 0)
    (hBranch : ∀ u : V, ∀ U ⊆ G.neighborFinset u, U.card < G.degree u ∨ U = ∅ →
      α u * (∏ v ∈ U, (1 + F u v * r v)) ≤ r u / (1 + ((Q u).card : ℝ) * r u))
    (hRoot : ∀ u : V, ((Q u).card : ℝ) * α u * (∏ v ∈ G.neighborFinset u, (1 + F u v * r v)) ≤ 1 - η) :
    η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ ∧ grandPartition G Finset.univ lam W hW ≠ 0 := by sorry
theorem polydisk_zero_free_open {V : Type} [Fintype V] [DecidableEq V] {Δ q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : Δ = 1 ∨ Δ = 2) (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F)
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayer : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ F) :
    (∀ (lam : V → Fin q → ℂ) (η : ℝ), 0 < η → η ≤ 1 → (∀ v c, ‖lam v c‖ ≤ (1 - η) * alphaCrit Δ q F) →
      η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖) ∧
    (∀ (lam : V → Fin q → ℂ), (∀ v c, ‖lam v c‖ < alphaCrit Δ q F) → grandPartition G Finset.univ lam W hW ≠ 0) := by sorry
theorem polydisk_zero_free_closed {V : Type} [Fintype V] [DecidableEq V] {Δ q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 3 ≤ Δ) (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F)
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayer : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ F)
    (hlam : ∀ v c, ‖lam v c‖ ≤ alphaCrit Δ q F) :
    let r := rStar Δ q F
    0 < (1 - (q : ℝ) * F * r ^ 2) / (1 + (q : ℝ) * r) ∧
      ((1 - (q : ℝ) * F * r ^ 2) / (1 + (q : ℝ) * r)) ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ ∧
      grandPartition G Finset.univ lam W hW ≠ 0 := by sorry
theorem ferromagnetic_K11_lee_yang_counterexample :
    let G : SimpleGraph (Fin 11) := ⊤
    let W : Fin 11 → Fin 11 → Fin 1 → Fin 1 → ℂ := fun _ _ _ _ => (2 : ℂ)
    let hW : IsSymmetricCoupling W := fun _ _ _ _ => rfl
    let z : ℂ := (-1 / 32 : ℂ)
    (∀ v : Fin 11, G.degree v ≤ 10) ∧ (∀ u v c, ∑ c' : Fin 1, ‖1 - W u v c c'‖ ≤ 1) ∧
      alphaCrit 10 1 1 = (9 : ℝ) ^ 9 / (10 : ℝ) ^ 10 ∧ ‖z‖ = 1 / 32 ∧ ‖z‖ < alphaCrit 10 1 1 ∧
      grandPartition G Finset.univ (fun _ _ => z) W hW = 0 := by sorry
theorem alphaCrit_isGreatest_treeGaugePhi {Δ q : ℕ} {F : ℝ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) (hF : 0 < F) :
    rStar Δ q F > 0 ∧ treeGaugePhi Δ q F (rStar Δ q F) = alphaCrit Δ q F ∧
      IsGreatest {y : ℝ | ∃ r : ℝ, 0 < r ∧ treeGaugePhi Δ q F r = y} (alphaCrit Δ q F) := by sorry
theorem scott_sokal_soft_strict_lt {Δ : ℕ} {F : ℝ} (hΔ : 1 ≤ Δ) (hF : 0 < F) :
    ∃ α_ss : ℝ, IsGreatest {y : ℝ | ∃ r : ℝ, 0 < r ∧ scottSokalPhi Δ F r = y} α_ss ∧ α_ss < alphaCrit Δ 1 F := by sorry
theorem bfps_strict_lt {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hq : 1 ≤ q) (hgt : 2 ≤ Δ ∨ 2 ≤ q) :
    IsLUB {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ bfpsPhi 1 1 μ = y} (alphaCrit 1 1 1) ∧
      ∃ α_bfps : ℝ, IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ bfpsPhi Δ q μ = y} α_bfps ∧ α_bfps < alphaCrit Δ q 1 := by sorry
theorem temmel_scub_strict_lt {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hq : 2 ≤ q) :
    IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi 2 3 μ = y} (27 / 256 : ℝ) ∧
      ∃ α_tem : ℝ, IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi Δ q μ = y} α_tem ∧ α_tem < alphaCrit Δ q 1 := by sorry
theorem grandPartition_forest_mayer_universal {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hForest : G.IsAcyclic) (S : Finset V) (lamSite : V → ℂ)
    (W₁ W₂ : V → V → Fin q → Fin q → ℂ) (hW₁ : IsSymmetricCoupling W₁) (hW₂ : IsSymmetricCoupling W₂) (F : V → V → ℂ)
    (hRow₁ : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, W₁ u v c c' = (q : ℂ) - F u v)
    (hRow₂ : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, W₂ u v c c' = (q : ℂ) - F u v) :
    grandPartition G S (fun v _ => lamSite v) W₁ hW₁ = grandPartition G S (fun v _ => lamSite v) W₂ hW₂ := by sorry
theorem K3_potts_sub_widomRowlinson (z : ℂ) :
    (∀ c : Fin 3, ∑ c' : Fin 3, pottsCoupling3 c c' = 2) ∧ (∀ c : Fin 3, ∑ c' : Fin 3, widomRowlinsonCoupling3 c c' = 2) ∧
      ∃ (hPotts : IsSymmetricCoupling (fun (_ _ : Fin 3) => pottsCoupling3))
        (hWR : IsSymmetricCoupling (fun (_ _ : Fin 3) => widomRowlinsonCoupling3)),
        grandPartition (⊤ : SimpleGraph (Fin 3)) Finset.univ (fun _ _ => z) (fun _ _ => pottsCoupling3) hPotts -
          grandPartition (⊤ : SimpleGraph (Fin 3)) Finset.univ (fun _ _ => z) (fun _ _ => widomRowlinsonCoupling3) hWR =
            -(9 / 4 : ℂ) * z ^ 3 := by sorry
theorem K2_boundary_zero {q : ℕ} (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F) (W : Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling (fun (_ _ : Fin 2) => W)) (hRow : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℂ) - (F : ℂ)) :
    let G : SimpleGraph (Fin 2) := ⊤
    let z : ℂ := -(alphaCrit 1 q F : ℂ)
    grandPartition G Finset.univ (fun _ _ => z) (fun _ _ => W) hW = 0 := by sorry
theorem bethe_tree_zero_above_alphaCrit {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F)
    (W : Fin q → Fin q → ℝ) (hW_sym : ∀ c c', W c c' = W c' c)
    (hRow : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℝ) - F) {α : ℝ} (hα : alphaCrit Δ q F < α) :
    ∃ (L : ℕ) (α₀ : ℝ) (hW : IsSymmetricCoupling (fun (_ _ : BetheVertex (Δ - 1) L) (c c' : Fin q) => (W c c' : ℂ))),
      1 ≤ L ∧ alphaCrit Δ q F < α₀ ∧ α₀ ≤ α ∧ (betheTree (Δ - 1) L).IsAcyclic ∧
      (∀ v : BetheVertex (Δ - 1) L, (betheTree (Δ - 1) L).degree v ≤ Δ) ∧
      grandPartition (betheTree (Δ - 1) L) Finset.univ (fun _ _ => -(α₀ : ℂ)) (fun _ _ c c' => (W c c' : ℂ)) hW = 0 := by sorry
theorem ring_grandPartition_transfer_trace {n q : ℕ} (hn : 3 ≤ n) (z w0 w1 μp μm : ℂ)
    (hsum : μp + μm = 1 + ((q : ℂ) - ((1 - w0) + ((q : ℂ) - 1) * (1 - w1))) * z)
    (hprod : μp * μm = -((1 - w0) + ((q : ℂ) - 1) * (1 - w1)) * z) :
    ∃ hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q w0 w1),
      grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => z) (fun _ _ => begCoupling q w0 w1) hW =
        (ringTransferMatrix q z w0 w1 ^ n).trace ∧
      grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => z) (fun _ _ => begCoupling q w0 w1) hW =
        μp ^ n + μm ^ n + ((q : ℂ) - 1) * ((w0 - w1) * z) ^ n := by sorry
theorem ring_disorder_variety_exact_zero {n q k : ℕ} (hn : 3 ≤ n) (hq : 1 ≤ q)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (hk : 2 * k + 1 < n) :
    let F : ℝ := (q : ℝ) * (1 - w)
    let θ : ℝ := ((2 * k + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))
    let lam : ℝ := -1 / ringModeDenomPlus q F θ ^ 2
    lam < 0 ∧ ∃ hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q (w : ℂ) (w : ℂ)),
      grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => (lam : ℂ)) (fun _ _ => begCoupling q (w : ℂ) (w : ℂ)) hW = 0 := by sorry
theorem ring_real_zero_sandwich {n q : ℕ} (hq : 1 ≤ q) {w0 w1 : ℝ}
    (hw0_0 : 0 ≤ w0) (hw0_1 : w0 ≤ 1) (hw1_0 : 0 ≤ w1) (hw1_1 : w1 ≤ 1)
    (hF_pos : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1)) (hn4 : 4 ≤ n) (heven : Even n)
    (hdom : ((q : ℝ) - 1) * (|w0 - w1| / (Real.sqrt ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) *
      ringModeDenomPlus q ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) (Real.pi / (n : ℝ)))) ^ n < 2) :
    let F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
    let Dn : ℝ := ringModeDenomPlus q F (Real.pi / (n : ℝ))
    (2 ≤ q → |w0 - w1| ≤ F) ∧ F < Real.sqrt F * (Real.sqrt (q : ℝ) + Real.sqrt F) ∧
      ∃ (lam0 : ℝ) (hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q (w0 : ℂ) (w1 : ℂ))),
        lam0 < 0 ∧ alphaCrit 2 q F < |lam0| ∧ |lam0| < 1 / Dn ^ 2 ∧
        1 / Dn ^ 2 ≤ alphaCrit 2 q F + 2 * Real.pi ^ 2 * alphaCrit 2 q F / (n : ℝ) ^ 2 ∧
        grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => (lam0 : ℂ)) (fun _ _ => begCoupling q (w0 : ℂ) (w1 : ℂ)) hW = 0 := by sorry
theorem bipartite_bidisk_zero_free {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (sideA : V → Bool) (hbip : ∀ u v, G.Adj u v → sideA u ≠ sideA v)
    {Δ_A Δ_B : ℕ} (hΔA : 1 ≤ Δ_A) (hΔB : 1 ≤ Δ_B)
    (hdegA : ∀ a, sideA a = true → G.degree a ≤ Δ_A) (hdegB : ∀ b, sideA b = false → G.degree b ≤ Δ_B)
    (Q_A Q_B : Finset (Fin q)) {F_AB F_BA r_A r_B : ℝ}
    (hFAB : 0 < F_AB) (hFBA : 0 < F_BA) (hrA : 0 < r_A) (hrB : 0 < r_B)
    (hprodA : (Q_A.card : ℝ) * F_AB * r_A * r_B < 1) (hprodB : (Q_B.card : ℝ) * F_BA * r_A * r_B < 1)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayerAB : ∀ a b, G.Adj a b → sideA a = true → ∀ c ∈ Q_A, ∑ c' ∈ Q_B, ‖1 - W a b c c'‖ ≤ F_AB)
    (hMayerBA : ∀ b a, G.Adj b a → sideA b = false → ∀ c ∈ Q_B, ∑ c' ∈ Q_A, ‖1 - W b a c c'‖ ≤ F_BA)
    (hlamA_in : ∀ a c, sideA a = true → c ∈ Q_A → ‖lam a c‖ ≤ bipartiteAlpha Δ_A Q_A.card F_AB r_A r_B)
    (hlamA_out : ∀ a c, sideA a = true → c ∉ Q_A → lam a c = 0)
    (hlamB_in : ∀ b c, sideA b = false → c ∈ Q_B → ‖lam b c‖ ≤ bipartiteAlpha Δ_B Q_B.card F_BA r_B r_A)
    (hlamB_out : ∀ b c, sideA b = false → c ∉ Q_B → lam b c = 0) :
    let η := min ((1 - (Q_A.card : ℝ) * F_AB * r_A * r_B) / (1 + (Q_A.card : ℝ) * r_A)) ((1 - (Q_B.card : ℝ) * F_BA * r_A * r_B) / (1 + (Q_B.card : ℝ) * r_B))
    0 < η ∧ η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ ∧ grandPartition G Finset.univ lam W hW ≠ 0 := by sorry
theorem bipartite_asymmetric_strict_enhancement {Δ_A Δ_B q : ℕ} (hΔB : 1 ≤ Δ_B) (hgt : Δ_B < Δ_A) (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F) :
    ∃ rA rB : ℚ, 0 < rA ∧ 0 < rB ∧ (q : ℝ) * F * (rA : ℝ) * (rB : ℝ) < 1 ∧
      alphaCrit Δ_A q F < min (bipartiteAlpha Δ_A q F (rA : ℝ) (rB : ℝ)) (bipartiteAlpha Δ_B q F (rB : ℝ) (rA : ℝ)) := by sorry
theorem bipartite_lieb_dice_heavyhex_certificates :
    ((3 : ℝ) * (1873 / 3641 : ℝ) * (125 / 462 : ℝ) < 1 ∧ (13474 / 10000 : ℝ) * alphaCrit 4 3 1 < min (bipartiteAlpha 4 3 1 (1873 / 3641 : ℝ) (125 / 462 : ℝ)) (bipartiteAlpha 2 3 1 (125 / 462 : ℝ) (1873 / 3641 : ℝ))) ∧
    ((2 : ℝ) * (2497 / 4073 : ℝ) * (826 / 2601 : ℝ) < 1 ∧ (14065 / 10000 : ℝ) * alphaCrit 4 2 1 < min (bipartiteAlpha 4 2 1 (2497 / 4073 : ℝ) (826 / 2601 : ℝ)) (bipartiteAlpha 2 2 1 (826 / 2601 : ℝ) (2497 / 4073 : ℝ))) ∧
    ((3 : ℝ) * (1030 / 3481 : ℝ) * (709 / 3983 : ℝ) < 1 ∧ (13422 / 10000 : ℝ) * alphaCrit 6 3 1 < min (bipartiteAlpha 6 3 1 (1030 / 3481 : ℝ) (709 / 3983 : ℝ)) (bipartiteAlpha 3 3 1 (709 / 3983 : ℝ) (1030 / 3481 : ℝ))) ∧
    (alphaCrit 3 3 1 = 3 / 32 ∧ (3 : ℝ) * (61 / 113 : ℝ) * (995 / 2788 : ℝ) < 1 ∧ (11939 / 10000 : ℝ) * alphaCrit 3 3 1 < min (bipartiteAlpha 3 3 1 (61 / 113 : ℝ) (995 / 2788 : ℝ)) (bipartiteAlpha 2 3 1 (995 / 2788 : ℝ) (61 / 113 : ℝ))) := by sorry
theorem uniformDissipativeMatrix_polydisk_sharp {q : ℕ} (hq : 1 ≤ q) {F : ℝ} (hF_pos : 0 < F) (hF_le : F ≤ 2 * (q : ℝ)) :
    (∀ c c' : Fin q, uniformDissipativeMatrix q F c c' = uniformDissipativeMatrix q F c' c) ∧ (∀ c c' : Fin q, |uniformDissipativeMatrix q F c c'| ≤ 1) ∧
      (∀ c : Fin q, ∑ c' : Fin q, uniformDissipativeMatrix q F c c' = (q : ℝ) - F) ∧ (∀ c : Fin q, ∑ c' : Fin q, ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ = F) ∧
      (∃ hW : IsSymmetricCoupling (fun (_ _ : Fin 2) (c c' : Fin q) => (uniformDissipativeMatrix q F c c' : ℂ)),
        (∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1) ∧ IsDissipativeCoupling (⊤ : SimpleGraph (Fin 2)) (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) ∧
        (∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ ≤ F) ∧
        grandPartition (⊤ : SimpleGraph (Fin 2)) Finset.univ (fun _ _ => -(alphaCrit 1 q F : ℂ)) (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) hW = 0) ∧
      (∀ {Δ : ℕ}, 2 ≤ Δ → ∀ {α : ℝ}, alphaCrit Δ q F < α →
        ∃ (L : ℕ) (α₀ : ℝ) (hW : IsSymmetricCoupling (fun (_ _ : BetheVertex (Δ - 1) L) (c c' : Fin q) => (uniformDissipativeMatrix q F c c' : ℂ))),
          1 ≤ L ∧ alphaCrit Δ q F < α₀ ∧ α₀ ≤ α ∧ (betheTree (Δ - 1) L).IsAcyclic ∧
          (∀ v : BetheVertex (Δ - 1) L, (betheTree (Δ - 1) L).degree v ≤ Δ) ∧ IsDissipativeCoupling (betheTree (Δ - 1) L) (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) ∧
          (∀ u v : BetheVertex (Δ - 1) L, (betheTree (Δ - 1) L).Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ ≤ F) ∧
          grandPartition (betheTree (Δ - 1) L) Finset.univ (fun _ _ => -(α₀ : ℂ)) (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) hW = 0) := by sorry
theorem shifted_species_strict_lt {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hq : 2 ≤ q) :
    IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ μ / ((1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ) = y} (alphaCrit (Δ + 1) (q - 1) 1) ∧
      alphaCrit (Δ + 1) (q - 1) 1 < alphaCrit Δ q 1 := by sorry
theorem ring_real_zero_sandwich_unconditional {n q : ℕ} (hq : 1 ≤ q) {w0 w1 : ℝ}
    (hw0_0 : 0 ≤ w0) (hw0_1 : w0 ≤ 1) (hw1_0 : 0 ≤ w1) (hw1_1 : w1 ≤ 1)
    (hF_pos : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1)) (hn4 : 4 ≤ n) (heven : Even n) :
    let F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
    let Dn : ℝ := ringModeDenomPlus q F (Real.pi / (n : ℝ))
    (2 ≤ q → |w0 - w1| ≤ F) ∧ F < Real.sqrt F * (Real.sqrt (q : ℝ) + Real.sqrt F) ∧
      ∃ (lam0 : ℝ) (hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q (w0 : ℂ) (w1 : ℂ))),
        lam0 < 0 ∧ alphaCrit 2 q F < |lam0| ∧ |lam0| < 1 / Dn ^ 2 ∧
        1 / Dn ^ 2 ≤ alphaCrit 2 q F + 2 * Real.pi ^ 2 * alphaCrit 2 q F / (n : ℝ) ^ 2 ∧
        grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => (lam0 : ℂ)) (fun _ _ => begCoupling q (w0 : ℂ) (w1 : ℂ)) hW = 0 := by sorry
theorem bipartite_lieb_dice_heavyhex_zero_free {V : Type} [Fintype V] [DecidableEq V] {Δ_A Δ_B q : ℕ} {gain r_A r_B : ℝ}
    (hcase : (Δ_A = 4 ∧ Δ_B = 2 ∧ q = 3 ∧ gain = 13474 / 10000 ∧ r_A = 1873 / 3641 ∧ r_B = 125 / 462) ∨
      (Δ_A = 4 ∧ Δ_B = 2 ∧ q = 2 ∧ gain = 14065 / 10000 ∧ r_A = 2497 / 4073 ∧ r_B = 826 / 2601) ∨
      (Δ_A = 6 ∧ Δ_B = 3 ∧ q = 3 ∧ gain = 13422 / 10000 ∧ r_A = 1030 / 3481 ∧ r_B = 709 / 3983) ∨
      (Δ_A = 3 ∧ Δ_B = 2 ∧ q = 3 ∧ gain = 11939 / 10000 ∧ r_A = 61 / 113 ∧ r_B = 995 / 2788))
    (G : SimpleGraph V) [DecidableRel G.Adj] (sideA : V → Bool) (hbip : ∀ u v, G.Adj u v → sideA u ≠ sideA v)
    (hdegA : ∀ a, sideA a = true → G.degree a ≤ Δ_A) (hdegB : ∀ b, sideA b = false → G.degree b ≤ Δ_B)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayer : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ 1)
    (hlamA : ∀ a c, sideA a = true → ‖lam a c‖ ≤ bipartiteAlpha Δ_A q 1 r_A r_B)
    (hlamB : ∀ b c, sideA b = false → ‖lam b c‖ ≤ bipartiteAlpha Δ_B q 1 r_B r_A) :
    gain * alphaCrit Δ_A q 1 < min (bipartiteAlpha Δ_A q 1 r_A r_B) (bipartiteAlpha Δ_B q 1 r_B r_A) ∧
      let η := min ((1 - (q : ℝ) * r_A * r_B) / (1 + (q : ℝ) * r_A)) ((1 - (q : ℝ) * r_A * r_B) / (1 + (q : ℝ) * r_B))
      0 < η ∧ η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ ∧ grandPartition G Finset.univ lam W hW ≠ 0 := by sorry

end MultiSpeciesLatticeGas
