/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MultiSpeciesLatticeGas

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Sanity Tests and Non-Vacuity Witnesses for `MultiSpeciesLatticeGas`

Provides:
1. Non-vacuity witnesses (`∃ …, True`) matching the exact kernel binder telescopes of all `25`
   binder-bearing compared theorems in `Challenge.lean` (`C01`–`C08`, `C10`–`C22`, `C24`–`C27`; `C09`
   and `C23` are zero-binder closed statements).
2. Affirmative (`*_pos`) and negative (`*_neg`) tests referencing every single public definition
   in `Defs.lean` / `Challenge.lean` (`24 × 2 = 48` definition tests).

Named theorems only (no `example`), zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace MultiSpeciesLatticeGas.Sanity

open MultiSpeciesLatticeGas

/-! ## 1. Non-Vacuity Witnesses for All 25 Binder-Bearing Compared Theorems -/

-- C01: grandPartition_erase_add_damped
theorem grandPartition_erase_add_damped_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (S : Finset V) (u : V) (_ : u ∈ S) (lam : V → Fin q → ℂ)
      (W : V → V → Fin q → Fin q → ℂ) (_ : IsSymmetricCoupling W), True :=
  ⟨Fin 1, inferInstance, inferInstance, 1, ⊥, inferInstance, {0}, 0,
    Finset.mem_singleton_self 0, (fun _ _ => 0), (fun _ _ _ _ => 1),
    (fun _ _ _ _ => rfl), trivial⟩

-- C02: pinnedOccupationRatio_one_add_sum
theorem pinnedOccupationRatio_one_add_sum_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (S : Finset V) (v : V) (_ : v ∈ S) (lam : V → Fin q → ℂ)
      (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W)
      (_ : grandPartition G (S.erase v) lam W hW ≠ 0)
      (_ : grandPartition G S lam W hW ≠ 0), True := by
  have hW : IsSymmetricCoupling (fun (_ _ : Fin 1) (_ _ : Fin 1) => (1 : ℂ)) :=
    fun _ _ _ _ => rfl
  exact ⟨Fin 1, inferInstance, inferInstance, 1, ⊥, inferInstance, {0}, 0,
    Finset.mem_singleton_self 0, (fun _ _ => 0), (fun _ _ _ _ => 1), hW,
    by rw [grandPartition_zero_lam]; exact one_ne_zero,
    by rw [grandPartition_zero_lam]; exact one_ne_zero,
    trivial⟩

-- C03: grandPartition_update_site_ratio
theorem grandPartition_update_site_ratio_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (S : Finset V) (v : V) (_ : v ∈ S) (lam : V → Fin q → ℂ)
      (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) (m : Fin q → ℂ)
      (_ : grandPartition G (S.erase v) lam W hW ≠ 0)
      (_ : grandPartition G S lam W hW ≠ 0), True := by
  have hW : IsSymmetricCoupling (fun (_ _ : Fin 1) (_ _ : Fin 1) => (1 : ℂ)) :=
    fun _ _ _ _ => rfl
  exact ⟨Fin 1, inferInstance, inferInstance, 1, ⊥, inferInstance, {0}, 0,
    Finset.mem_singleton_self 0, (fun _ _ => 0), (fun _ _ _ _ => 1), hW, (fun _ => 1),
    by rw [grandPartition_zero_lam]; exact one_ne_zero,
    by rw [grandPartition_zero_lam]; exact one_ne_zero,
    trivial⟩

-- C04: single_neighbor_damping_bound
theorem single_neighbor_damping_bound_nonvacuous :
    ∃ (q : ℕ) (r F : ℝ) (_ : 0 < r) (_ : 0 ≤ F) (w z : Fin q → ℂ)
      (_ : ∀ c : Fin q, ‖z c‖ ≤ r / (1 + (q : ℝ) * r))
      (_ : ∑ c : Fin q, ‖1 - w c‖ ≤ F), True :=
  ⟨1, 1, 1, zero_lt_one, zero_le_one, (fun _ => 0), (fun _ => 0),
    (fun _ => by norm_num), (by norm_num), trivial⟩

-- C05: rStar_pos_and_quad
theorem rStar_pos_and_quad_nonvacuous :
    ∃ (Δ q : ℕ) (F : ℝ) (_ : 3 ≤ Δ) (_ : 1 ≤ q) (_ : 0 < F), True :=
  ⟨3, 1, 1, le_rfl, le_rfl, zero_lt_one, trivial⟩

-- C06: grandPartition_norm_ge_pow
theorem grandPartition_norm_ge_pow_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
      (_ : IsSymmetricCoupling W) (_ : IsDissipativeCoupling G W)
      (Q : V → Finset (Fin q)) (α r : V → ℝ) (F : V → V → ℝ) (η : ℝ)
      (_ : 0 < η) (_ : η ≤ 1) (_ : ∀ v : V, 0 ≤ α v) (_ : ∀ v : V, 0 < r v)
      (_ : ∀ u v : V, G.Adj u v → 0 ≤ F u v)
      (_ : ∀ u v : V, G.Adj u v → ∀ c ∈ Q u, ∑ c' ∈ Q v, ‖1 - W u v c c'‖ ≤ F u v)
      (_ : ∀ v : V, ∀ c ∈ Q v, ‖lam v c‖ ≤ α v)
      (_ : ∀ v : V, ∀ c ∉ Q v, lam v c = 0)
      (_ : ∀ u : V, ∀ U ⊆ G.neighborFinset u, U.card < G.degree u ∨ U = ∅ →
        α u * (∏ v ∈ U, (1 + F u v * r v)) ≤ r u / (1 + ((Q u).card : ℝ) * r u))
      (_ : ∀ u : V,
        ((Q u).card : ℝ) * α u * (∏ v ∈ G.neighborFinset u, (1 + F u v * r v)) ≤ 1 - η), True :=
  ⟨Fin 1, inferInstance, inferInstance, 1, ⊥, inferInstance,
    (fun _ _ => 0), (fun _ _ _ _ => 1),
    (fun _ _ _ _ => rfl), (fun _ _ h => False.elim h),
    (fun _ => Finset.univ), (fun _ => 0), (fun _ => 1), (fun _ _ => 1), (1 / 2 : ℝ),
    (by norm_num), (by norm_num), (fun _ => le_rfl), (fun _ => zero_lt_one),
    (fun _ _ h => False.elim h), (fun _ _ h => False.elim h),
    (fun _ _ _ => by simp), (fun _ c hc => absurd (Finset.mem_univ c) hc),
    (fun _ _ _ _ => by norm_num),
    (fun u => by
      have hnb : (⊥ : SimpleGraph (Fin 1)).neighborFinset u = ∅ := by simp
      rw [hnb]
      norm_num),
    trivial⟩

-- C07: polydisk_zero_free_open
theorem polydisk_zero_free_open_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Δ q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : Δ = 1 ∨ Δ = 2) (_ : 1 ≤ q) (F : ℝ) (_ : 0 < F)
      (_ : ∀ v : V, G.degree v ≤ Δ) (W : V → V → Fin q → Fin q → ℂ)
      (_ : IsSymmetricCoupling W) (_ : IsDissipativeCoupling G W)
      (_ : ∀ u v : V, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ F), True :=
  ⟨Fin 2, inferInstance, inferInstance, 1, 1, ⊥, inferInstance,
    Or.inl rfl, le_rfl, 1, zero_lt_one, (fun _ => by simp),
    (fun _ _ _ _ => 0), (fun _ _ _ _ => rfl), (fun _ _ h => False.elim h),
    (fun _ _ h => False.elim h), trivial⟩

-- C08: polydisk_zero_free_closed
theorem polydisk_zero_free_closed_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Δ q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : 3 ≤ Δ) (_ : 1 ≤ q) (F : ℝ) (_ : 0 < F)
      (_ : ∀ v : V, G.degree v ≤ Δ) (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
      (_ : IsSymmetricCoupling W) (_ : IsDissipativeCoupling G W)
      (_ : ∀ u v : V, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ F)
      (_ : ∀ (v : V) (c : Fin q), ‖lam v c‖ ≤ alphaCrit Δ q F), True :=
  ⟨Fin 2, inferInstance, inferInstance, 3, 1, ⊥, inferInstance,
    le_rfl, le_rfl, 1, zero_lt_one, (fun _ => by simp),
    (fun _ _ => 0), (fun _ _ _ _ => 0), (fun _ _ _ _ => rfl), (fun _ _ h => False.elim h),
    (fun _ _ h => False.elim h),
    (fun _ _ => by
      have hr := (rStar_pos_and_quad (le_rfl : 3 ≤ 3) (le_rfl : 1 ≤ 1) zero_lt_one).1
      simp only [norm_zero, alphaCrit]
      positivity),
    trivial⟩

-- C10: alphaCrit_isGreatest_treeGaugePhi
theorem alphaCrit_isGreatest_treeGaugePhi_nonvacuous :
    ∃ (Δ q : ℕ) (F : ℝ) (_ : 2 ≤ Δ) (_ : 1 ≤ q) (_ : 0 < F), True :=
  ⟨2, 1, 1, le_rfl, le_rfl, zero_lt_one, trivial⟩

-- C11: scott_sokal_soft_strict_lt
theorem scott_sokal_soft_strict_lt_nonvacuous :
    ∃ (Δ : ℕ) (F : ℝ) (_ : 1 ≤ Δ) (_ : 0 < F), True :=
  ⟨2, 1, by decide, zero_lt_one, trivial⟩

-- C12: bfps_strict_lt
theorem bfps_strict_lt_nonvacuous :
    ∃ (Δ q : ℕ) (_ : 1 ≤ Δ) (_ : 1 ≤ q) (_ : 2 ≤ Δ ∨ 2 ≤ q), True :=
  ⟨2, 2, by decide, by decide, Or.inl (by decide), trivial⟩

-- C13: temmel_scub_strict_lt
theorem temmel_scub_strict_lt_nonvacuous :
    ∃ (Δ q : ℕ) (_ : 1 ≤ Δ) (_ : 2 ≤ q), True :=
  ⟨2, 2, by decide, le_rfl, trivial⟩

-- C14: grandPartition_forest_mayer_universal
theorem grandPartition_forest_mayer_universal_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.IsAcyclic) (S : Finset V) (lamSite : V → ℂ)
      (W₁ W₂ : V → V → Fin q → Fin q → ℂ) (_ : IsSymmetricCoupling W₁)
      (_ : IsSymmetricCoupling W₂) (F : V → V → ℂ)
      (_ : ∀ u v : V, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, W₁ u v c c' = (q : ℂ) - F u v)
      (_ : ∀ u v : V, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, W₂ u v c c' = (q : ℂ) - F u v), True :=
  ⟨Fin 2, inferInstance, inferInstance, 1, ⊥, inferInstance, SimpleGraph.isAcyclic_bot,
    Finset.univ, (fun _ => 1), (fun _ _ _ _ => 0), (fun _ _ _ _ => 0),
    (fun _ _ _ _ => rfl), (fun _ _ _ _ => rfl), (fun _ _ => 1),
    (fun _ _ h => False.elim h), (fun _ _ h => False.elim h), trivial⟩

-- C15: K3_potts_sub_widomRowlinson
theorem K3_potts_sub_widomRowlinson_nonvacuous :
    ∃ (_ : ℂ), True :=
  ⟨1, trivial⟩

-- C16: K2_boundary_zero
theorem K2_boundary_zero_nonvacuous :
    ∃ (q : ℕ) (_ : 1 ≤ q) (F : ℝ) (_ : 0 < F) (W : Fin q → Fin q → ℂ)
      (_ : IsSymmetricCoupling (fun (_ _ : Fin 2) => W))
      (_ : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℂ) - (F : ℂ)), True :=
  ⟨1, le_rfl, 1, zero_lt_one, (fun _ _ => 0), (fun _ _ _ _ => rfl),
    (fun _ => by norm_num), trivial⟩

-- C17: bethe_tree_zero_above_alphaCrit
theorem bethe_tree_zero_above_alphaCrit_nonvacuous :
    ∃ (Δ q : ℕ) (_ : 2 ≤ Δ) (_ : 1 ≤ q) (F : ℝ) (_ : 0 < F) (W : Fin q → Fin q → ℝ)
      (_ : ∀ c c' : Fin q, W c c' = W c' c)
      (_ : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℝ) - F)
      (α : ℝ) (_ : alphaCrit Δ q F < α), True :=
  ⟨2, 1, le_rfl, le_rfl, 1, zero_lt_one, (fun _ _ => 0), (fun _ _ => rfl),
    (fun _ => by norm_num), 1,
    (by
      unfold alphaCrit
      rw [Real.sqrt_one]
      norm_num),
    trivial⟩

-- C18: ring_grandPartition_transfer_trace
theorem ring_grandPartition_transfer_trace_nonvacuous :
    ∃ (n q : ℕ) (_ : 3 ≤ n) (z w0 w1 μp μm : ℂ)
      (_ : μp + μm = 1 + ((q : ℂ) - ((1 - w0) + ((q : ℂ) - 1) * (1 - w1))) * z)
      (_ : μp * μm = -((1 - w0) + ((q : ℂ) - 1) * (1 - w1)) * z), True :=
  ⟨3, 1, le_rfl, 0, 0, 1, 1, 0, (by norm_num), (by norm_num), trivial⟩

-- C19: ring_disorder_variety_exact_zero
theorem ring_disorder_variety_exact_zero_nonvacuous :
    ∃ (n q k : ℕ) (_ : 3 ≤ n) (_ : 1 ≤ q) (w : ℝ) (_ : 0 ≤ w) (_ : w < 1)
      (_ : 2 * k + 1 < n), True :=
  ⟨3, 1, 0, le_rfl, le_rfl, 0, le_rfl, zero_lt_one, (by decide), trivial⟩

-- C20: ring_real_zero_sandwich
theorem ring_real_zero_sandwich_nonvacuous :
    ∃ (n q : ℕ) (_ : 1 ≤ q) (w0 w1 : ℝ) (_ : 0 ≤ w0) (_ : w0 ≤ 1)
      (_ : 0 ≤ w1) (_ : w1 ≤ 1) (_ : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1))
      (_ : 4 ≤ n) (_ : Even n)
      (_ : ((q : ℝ) - 1) *
          (|w0 - w1| /
            (Real.sqrt ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) *
              ringModeDenomPlus q ((1 - w0) + ((q : ℝ) - 1) * (1 - w1))
                (Real.pi / (n : ℝ)))) ^ n < 2), True :=
  ⟨4, 1, le_rfl, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one,
    (by norm_num), le_rfl, ⟨2, rfl⟩, (by norm_num), trivial⟩

-- C21: bipartite_bidisk_zero_free
theorem bipartite_bidisk_zero_free_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (q : ℕ) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (sideA : V → Bool) (_ : ∀ u v : V, G.Adj u v → sideA u ≠ sideA v)
      (Δ_A Δ_B : ℕ) (_ : 1 ≤ Δ_A) (_ : 1 ≤ Δ_B)
      (_ : ∀ a : V, sideA a = true → G.degree a ≤ Δ_A)
      (_ : ∀ b : V, sideA b = false → G.degree b ≤ Δ_B)
      (Q_A Q_B : Finset (Fin q)) (F_AB F_BA r_A r_B : ℝ)
      (_ : 0 < F_AB) (_ : 0 < F_BA) (_ : 0 < r_A) (_ : 0 < r_B)
      (_ : (Q_A.card : ℝ) * F_AB * r_A * r_B < 1)
      (_ : (Q_B.card : ℝ) * F_BA * r_A * r_B < 1)
      (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
      (_ : IsSymmetricCoupling W) (_ : IsDissipativeCoupling G W)
      (_ : ∀ a b : V, G.Adj a b → sideA a = true → ∀ c ∈ Q_A, ∑ c' ∈ Q_B, ‖1 - W a b c c'‖ ≤ F_AB)
      (_ : ∀ b a : V, G.Adj b a → sideA b = false → ∀ c ∈ Q_B, ∑ c' ∈ Q_A, ‖1 - W b a c c'‖ ≤ F_BA)
      (_ : ∀ (a : V) (c : Fin q), sideA a = true → c ∈ Q_A →
        ‖lam a c‖ ≤ bipartiteAlpha Δ_A Q_A.card F_AB r_A r_B)
      (_ : ∀ (a : V) (c : Fin q), sideA a = true → c ∉ Q_A → lam a c = 0)
      (_ : ∀ (b : V) (c : Fin q), sideA b = false → c ∈ Q_B →
        ‖lam b c‖ ≤ bipartiteAlpha Δ_B Q_B.card F_BA r_B r_A)
      (_ : ∀ (b : V) (c : Fin q), sideA b = false → c ∉ Q_B → lam b c = 0), True :=
  ⟨Fin 2, inferInstance, inferInstance, 1, ⊥, inferInstance,
    (fun i => i == 0), (fun _ _ h => False.elim h),
    2, 1, (by decide), le_rfl, (fun _ _ => by simp), (fun _ _ => by simp),
    Finset.univ, Finset.univ, 1, 1, (1 / 2 : ℝ), (1 / 2 : ℝ),
    zero_lt_one, zero_lt_one, (by norm_num), (by norm_num),
    (by norm_num), (by norm_num),
    (fun _ _ => 0), (fun _ _ _ _ => 1),
    (fun _ _ _ _ => rfl), (fun _ _ h => False.elim h),
    (fun _ _ h => False.elim h), (fun _ _ h => False.elim h),
    (fun _ _ _ _ => by unfold bipartiteAlpha; norm_num),
    (fun _ c _ hc => absurd (Finset.mem_univ c) hc),
    (fun _ _ _ _ => by unfold bipartiteAlpha; norm_num),
    (fun _ c _ hc => absurd (Finset.mem_univ c) hc),
    trivial⟩

-- C22: bipartite_asymmetric_strict_enhancement
theorem bipartite_asymmetric_strict_enhancement_nonvacuous :
    ∃ (Δ_A Δ_B q : ℕ) (_ : 1 ≤ Δ_B) (_ : Δ_B < Δ_A) (_ : 1 ≤ q) (F : ℝ) (_ : 0 < F), True :=
  ⟨4, 2, 3, (by decide), (by decide), (by decide), 1, zero_lt_one, trivial⟩

-- C24: uniformDissipativeMatrix_polydisk_sharp
theorem uniformDissipativeMatrix_polydisk_sharp_nonvacuous :
    ∃ (q : ℕ) (_ : 1 ≤ q) (F : ℝ) (_ : 0 < F) (_ : F ≤ 2 * (q : ℝ)), True :=
  ⟨1, le_rfl, 1, zero_lt_one, (by norm_num), trivial⟩

-- C25: shifted_species_strict_lt
theorem shifted_species_strict_lt_nonvacuous :
    ∃ (Δ q : ℕ) (_ : 1 ≤ Δ) (_ : 2 ≤ q), True :=
  ⟨1, 2, le_rfl, le_rfl, trivial⟩

-- C26: ring_real_zero_sandwich_unconditional
theorem ring_real_zero_sandwich_unconditional_nonvacuous :
    ∃ (n q : ℕ) (_ : 1 ≤ q) (w0 w1 : ℝ) (_ : 0 ≤ w0) (_ : w0 ≤ 1)
      (_ : 0 ≤ w1) (_ : w1 ≤ 1) (_ : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1))
      (_ : 4 ≤ n) (_ : Even n), True :=
  ⟨4, 1, le_rfl, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one,
    (by norm_num), le_rfl, ⟨2, rfl⟩, trivial⟩

-- C27: bipartite_lieb_dice_heavyhex_zero_free
theorem bipartite_lieb_dice_heavyhex_zero_free_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (Δ_A Δ_B q : ℕ) (gain r_A r_B : ℝ)
      (_ :
        (Δ_A = 4 ∧ Δ_B = 2 ∧ q = 3 ∧ gain = 13474 / 10000 ∧ r_A = 1873 / 3641 ∧ r_B = 125 / 462) ∨
        (Δ_A = 4 ∧ Δ_B = 2 ∧ q = 2 ∧ gain = 14065 / 10000 ∧ r_A = 2497 / 4073 ∧ r_B = 826 / 2601) ∨
        (Δ_A = 6 ∧ Δ_B = 3 ∧ q = 3 ∧ gain = 13422 / 10000 ∧ r_A = 1030 / 3481 ∧ r_B = 709 / 3983) ∨
        (Δ_A = 3 ∧ Δ_B = 2 ∧ q = 3 ∧ gain = 11939 / 10000 ∧ r_A = 61 / 113 ∧ r_B = 995 / 2788))
      (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (sideA : V → Bool) (_ : ∀ u v : V, G.Adj u v → sideA u ≠ sideA v)
      (_ : ∀ a : V, sideA a = true → G.degree a ≤ Δ_A)
      (_ : ∀ b : V, sideA b = false → G.degree b ≤ Δ_B)
      (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
      (_ : IsSymmetricCoupling W) (_ : IsDissipativeCoupling G W)
      (_ : ∀ u v : V, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ 1)
      (_ : ∀ (a : V) (c : Fin q), sideA a = true → ‖lam a c‖ ≤ bipartiteAlpha Δ_A q 1 r_A r_B)
      (_ : ∀ (b : V) (c : Fin q), sideA b = false → ‖lam b c‖ ≤ bipartiteAlpha Δ_B q 1 r_B r_A),
      True :=
  ⟨Fin 2, inferInstance, inferInstance,
    4, 2, 3, (13474 / 10000 : ℝ), (1873 / 3641 : ℝ), (125 / 462 : ℝ),
    Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⊥, inferInstance, (fun i => i == 0), (fun _ _ h => False.elim h),
    (fun _ _ => by simp), (fun _ _ => by simp),
    (fun _ _ => 0), (fun _ _ _ _ => 1),
    (fun _ _ _ _ => rfl), (fun _ _ h => False.elim h), (fun _ _ h => False.elim h),
    (fun _ _ _ => by unfold bipartiteAlpha; norm_num),
    (fun _ _ _ => by unfold bipartiteAlpha; norm_num),
    trivial⟩

/-! ## 2. Affirmative and Negative Tests for Every Public Definition (`24 × 2 = 48` Tests) -/

-- 1. IsSymmetricCoupling
theorem sanity_IsSymmetricCoupling_pos :
    IsSymmetricCoupling (fun (_ _ : Fin 2) (_ _ : Fin 1) => (0 : ℂ)) :=
  fun _ _ _ _ => rfl

theorem sanity_IsSymmetricCoupling_neg :
    ¬ IsSymmetricCoupling (fun (u _ : Fin 2) (_ _ : Fin 1) => if u = 0 then (1 : ℂ) else 0) := by
  intro h
  have h01 := h 0 1 0 0
  norm_num at h01

-- 2. IsDissipativeCoupling
theorem sanity_IsDissipativeCoupling_pos :
    IsDissipativeCoupling (⊤ : SimpleGraph (Fin 2)) (fun _ _ (_ _ : Fin 1) => (0 : ℂ)) := by
  intro _ _ _ _ _
  simp

theorem sanity_IsDissipativeCoupling_neg :
    ¬ IsDissipativeCoupling (⊤ : SimpleGraph (Fin 2)) (fun _ _ (_ _ : Fin 1) => (2 : ℂ)) := by
  intro h
  have h01 := h 0 1 (by decide) 0 0
  norm_num at h01

-- 3. siteBondWeight
theorem sanity_siteBondWeight_pos :
    siteBondWeight (fun (_ _ : Fin 2) (_ _ : Fin 1) => (0 : ℂ))
      (fun _ => some 0) 0 1 = 0 := rfl

theorem sanity_siteBondWeight_neg :
    siteBondWeight (fun (_ _ : Fin 2) (_ _ : Fin 1) => (0 : ℂ))
      (fun _ => none) 0 1 ≠ 0 := by
  simp [siteBondWeight]

-- 4. grandPartition
theorem sanity_grandPartition_pos :
    grandPartition (⊥ : SimpleGraph (Fin 1)) Finset.univ (fun _ (_ : Fin 1) => (0 : ℂ))
      (fun _ _ _ _ => (1 : ℂ)) (fun _ _ _ _ => rfl : IsSymmetricCoupling _) = 1 :=
  grandPartition_zero_lam ⊥ Finset.univ _ _

theorem sanity_grandPartition_neg :
    grandPartition (⊥ : SimpleGraph (Fin 1)) Finset.univ (fun _ (_ : Fin 1) => (0 : ℂ))
      (fun _ _ _ _ => (1 : ℂ)) (fun _ _ _ _ => rfl : IsSymmetricCoupling _) ≠ 0 :=
  ne_of_eq_of_ne sanity_grandPartition_pos one_ne_zero

-- 5. dampedFugacity
theorem sanity_dampedFugacity_pos :
    dampedFugacity (⊤ : SimpleGraph (Fin 2)) 0 (0 : Fin 1) (fun _ _ => (3 : ℂ))
      (fun _ _ _ _ => (2 : ℂ)) 1 0 = 6 := by
  unfold dampedFugacity
  norm_num

theorem sanity_dampedFugacity_neg :
    dampedFugacity (⊥ : SimpleGraph (Fin 2)) 0 (0 : Fin 1) (fun _ _ => (3 : ℂ))
      (fun _ _ _ _ => (2 : ℂ)) 1 0 ≠ 6 := by
  unfold dampedFugacity
  norm_num

-- 6. rescaledSiteFugacity
theorem sanity_rescaledSiteFugacity_pos :
    rescaledSiteFugacity (fun (_ : Fin 2) (_ : Fin 1) => (4 : ℂ)) 0 (fun _ => (5 : ℂ)) 0 0 = 20 := by
  unfold rescaledSiteFugacity
  norm_num

theorem sanity_rescaledSiteFugacity_neg :
    rescaledSiteFugacity (fun (_ : Fin 2) (_ : Fin 1) => (4 : ℂ)) 0 (fun _ => (5 : ℂ)) 1 0 ≠ 20 := by
  unfold rescaledSiteFugacity
  norm_num

-- 7. pinnedOccupationRatio
theorem sanity_pinnedOccupationRatio_pos :
    pinnedOccupationRatio (⊥ : SimpleGraph (Fin 1)) {0} (fun _ (_ : Fin 1) => (0 : ℂ))
      (fun _ _ _ _ => (1 : ℂ)) (fun _ _ _ _ => rfl) 0 0 = 0 := by
  simp [pinnedOccupationRatio]

theorem sanity_pinnedOccupationRatio_neg :
    pinnedOccupationRatio (⊥ : SimpleGraph (Fin 1)) {0} (fun _ (_ : Fin 1) => (2 : ℂ))
      (fun _ _ _ _ => (1 : ℂ)) (fun _ _ _ _ => rfl : IsSymmetricCoupling _) 0 0 ≠ 0 := by
  have hW : IsSymmetricCoupling (fun (_ _ : Fin 1) (_ _ : Fin 1) => (1 : ℂ)) :=
    fun _ _ _ _ => rfl
  change pinnedOccupationRatio (⊥ : SimpleGraph (Fin 1)) {0} (fun _ (_ : Fin 1) => (2 : ℂ))
    (fun _ _ _ _ => (1 : ℂ)) hW 0 0 ≠ 0
  unfold pinnedOccupationRatio
  have her : ({0} : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [her, grandPartition_empty, grandPartition_empty]
  norm_num

-- 8. rStar
theorem sanity_rStar_pos :
    rStar 1 1 1 = 1 := by
  unfold rStar
  norm_num

theorem sanity_rStar_neg :
    rStar 0 1 1 ≠ 1 := by
  unfold rStar
  norm_num

-- 9. treeGaugePhi
theorem sanity_treeGaugePhi_pos :
    treeGaugePhi 2 1 1 1 = (1 / 4 : ℝ) := by
  unfold treeGaugePhi
  norm_num

theorem sanity_treeGaugePhi_neg :
    treeGaugePhi 2 1 1 1 ≠ 0 := by
  unfold treeGaugePhi
  norm_num

-- 10. alphaCrit
theorem sanity_alphaCrit_pos :
    alphaCrit 2 1 1 = (1 / 4 : ℝ) := by
  unfold alphaCrit
  norm_num

theorem sanity_alphaCrit_neg :
    alphaCrit 0 1 1 ≠ (1 / 4 : ℝ) := by
  unfold alphaCrit
  norm_num

-- 11. scottSokalPhi
theorem sanity_scottSokalPhi_pos :
    scottSokalPhi 1 1 1 = (1 / 4 : ℝ) := by
  unfold scottSokalPhi
  norm_num

theorem sanity_scottSokalPhi_neg :
    scottSokalPhi 1 1 1 ≠ (1 / 2 : ℝ) := by
  unfold scottSokalPhi
  norm_num

-- 12. bfpsPhi
theorem sanity_bfpsPhi_pos :
    bfpsPhi 1 2 1 = (1 / 5 : ℝ) := by
  unfold bfpsPhi
  norm_num

theorem sanity_bfpsPhi_neg :
    bfpsPhi 1 2 1 ≠ (1 / 4 : ℝ) := by
  unfold bfpsPhi
  norm_num

-- 13. temmelPhi
theorem sanity_temmelPhi_pos :
    temmelPhi 2 3 1 = (1 / 16 : ℝ) := by
  unfold temmelPhi
  norm_num

theorem sanity_temmelPhi_neg :
    temmelPhi 2 3 1 ≠ (1 / 8 : ℝ) := by
  unfold temmelPhi
  norm_num

-- 14. pottsCoupling3
theorem sanity_pottsCoupling3_pos :
    pottsCoupling3 0 1 = 1 := by
  unfold pottsCoupling3
  norm_num

theorem sanity_pottsCoupling3_neg :
    pottsCoupling3 0 0 ≠ 1 := by
  unfold pottsCoupling3
  norm_num

-- 15. widomRowlinsonCoupling3
theorem sanity_widomRowlinsonCoupling3_pos :
    widomRowlinsonCoupling3 0 0 = 1 := by
  unfold widomRowlinsonCoupling3
  norm_num

theorem sanity_widomRowlinsonCoupling3_neg :
    widomRowlinsonCoupling3 0 1 ≠ 1 := by
  unfold widomRowlinsonCoupling3
  norm_num

-- 16. BetheVertex
theorem sanity_BetheVertex_pos :
    Fintype.card (BetheVertex 2 0) = 1 := by
  decide

theorem sanity_BetheVertex_neg :
    Fintype.card (BetheVertex 2 1) ≠ 1 := by
  decide

-- 17. betheParent
theorem sanity_betheParent_pos :
    betheParent 2 1 ⟨⟨0, by decide⟩, Fin.elim0⟩ ⟨⟨1, by decide⟩, fun _ => 0⟩ :=
  ⟨rfl, fun i => i.elim0⟩

theorem sanity_betheParent_neg :
    ¬ betheParent 2 1 ⟨⟨0, by decide⟩, Fin.elim0⟩ ⟨⟨0, by decide⟩, Fin.elim0⟩ := by
  intro h
  exact Nat.succ_ne_zero 0 h.1

-- 18. betheTree
theorem sanity_betheTree_pos :
    (betheTree 2 1).Adj ⟨⟨0, by decide⟩, Fin.elim0⟩ ⟨⟨1, by decide⟩, fun _ => 0⟩ :=
  Or.inl ⟨rfl, fun i => i.elim0⟩

theorem sanity_betheTree_neg :
    ¬ (betheTree 2 1).Adj ⟨⟨0, by decide⟩, Fin.elim0⟩ ⟨⟨0, by decide⟩, Fin.elim0⟩ :=
  (betheTree 2 1).loopless.irrefl _

-- 19. instDecidableRelBetheTree
theorem sanity_instDecidableRelBetheTree_pos :
    decide (@SimpleGraph.Adj _ (betheTree 2 1)
      ⟨⟨0, by decide⟩, Fin.elim0⟩ ⟨⟨1, by decide⟩, fun _ => 0⟩) = true := by
  decide

theorem sanity_instDecidableRelBetheTree_neg :
    decide (@SimpleGraph.Adj _ (betheTree 2 1)
      ⟨⟨0, by decide⟩, Fin.elim0⟩ ⟨⟨0, by decide⟩, Fin.elim0⟩) ≠ true := by
  decide

-- 20. begCoupling
theorem sanity_begCoupling_pos :
    begCoupling 2 (3 : ℂ) (5 : ℂ) 0 0 = 3 := rfl

theorem sanity_begCoupling_neg :
    begCoupling 2 (3 : ℂ) (5 : ℂ) 0 1 ≠ 3 := by
  unfold begCoupling
  norm_num

-- 21. ringTransferMatrix
theorem sanity_ringTransferMatrix_pos :
    ringTransferMatrix 2 (2 : ℂ) (0 : ℂ) (1 : ℂ) none none = 1 := by
  unfold ringTransferMatrix
  norm_num

theorem sanity_ringTransferMatrix_neg :
    ringTransferMatrix 2 (2 : ℂ) (0 : ℂ) (1 : ℂ) (some 0) (some 0) ≠ 1 := by
  unfold ringTransferMatrix
  norm_num

-- 22. ringModeDenomPlus
theorem sanity_ringModeDenomPlus_pos :
    ringModeDenomPlus 1 1 0 = 2 := by
  unfold ringModeDenomPlus
  norm_num

theorem sanity_ringModeDenomPlus_neg :
    ringModeDenomPlus 1 1 0 ≠ 0 := by
  unfold ringModeDenomPlus
  norm_num

-- 23. bipartiteAlpha
theorem sanity_bipartiteAlpha_pos :
    bipartiteAlpha 2 1 1 1 1 = (1 / 4 : ℝ) := by
  unfold bipartiteAlpha
  norm_num

theorem sanity_bipartiteAlpha_neg :
    bipartiteAlpha 2 1 1 1 1 ≠ 0 := by
  unfold bipartiteAlpha
  norm_num

-- 24. uniformDissipativeMatrix
theorem sanity_uniformDissipativeMatrix_pos :
    uniformDissipativeMatrix 2 1 0 1 = (1 / 2 : ℝ) := by
  unfold uniformDissipativeMatrix
  norm_num

theorem sanity_uniformDissipativeMatrix_neg :
    uniformDissipativeMatrix 2 1 0 1 ≠ 1 := by
  unfold uniformDissipativeMatrix
  norm_num

end MultiSpeciesLatticeGas.Sanity
