/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MultiSpeciesLatticeGas.DeletionDamping

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 2: Inhomogeneous Tree-Gauge Master Criterion & Bounded-Degree Lee–Yang–Fisher Polydisks

Formalizes:
- `single_neighbor_damping_bound`: complex single-neighbor Möbius/triangle-inequality step;
- `rStar_pos_and_quad`: positivity, quadratic root identity, and `q F r_*^2 < 1` for `Δ ≥ 3`;
- `grandPartition_norm_ge_pow`: Theorem 2(a) inhomogeneous tree-gauge master criterion;
- `polydisk_zero_free_open`: Theorem 2(b) bounded-degree open polydisk `α_c(Δ, q, F)` for
  `Δ ∈ {1, 2}`, `q ≥ 1`, and `F > 0` (sharp across the admissible dissipative range `0 < F ≤ 2q`,
  as witnessed by `uniformDissipativeMatrix_polydisk_sharp`; since `‖W‖ ≤ 1` already implies
  `∑_{c'} ‖1 - W_{c, c'}‖ ≤ 2q`, any Mayer cap `F > 2q` can be reduced to `2q`);
- `polydisk_zero_free_closed`: Theorem 2(b) bounded-degree closed polydisk `α_c(Δ, q, F)` for
  `Δ ≥ 3`, `q ≥ 1`, and `F > 0` (likewise sharp across `0 < F ≤ 2q`, with caps `F > 2q` reducible
  to `2q` under `‖W‖ ≤ 1`);
- `ferromagnetic_K11_lee_yang_counterexample`: Theorem 2(c) necessity of `|W^{(e)}_{c,c'}| ≤ 1`
  via the exact root `λ = -1/32` of `Ξ_{K_{11}}(λ; 2) = 0` inside `α_c(10, 1, 1) = 9^9 / 10^{10}`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MultiSpeciesLatticeGas

/-- Subset-indexed complex single-neighbor damping lemma (supports site-dependent active species
sets `Qv ⊆ Fin q` in Theorem 2(a)). -/
theorem single_neighbor_damping_bound_sub {q : ℕ}
    (Qv : Finset (Fin q)) (r F : ℝ) (hr : 0 < r) (hF : 0 ≤ F)
    (w z : Fin q → ℂ)
    (hz_in : ∀ c ∈ Qv, ‖z c‖ ≤ r / (1 + (Qv.card : ℝ) * r))
    (hz_out : ∀ c, c ∉ Qv → z c = 0)
    (hMayer : ∑ c ∈ Qv, ‖1 - w c‖ ≤ F) :
    1 + ∑ c : Fin q, z c ≠ 0 ∧
      ‖1 - (∑ c : Fin q, (1 - w c) * z c) / (1 + ∑ c : Fin q, z c)‖ ≤ 1 + F * r := by
  have hqr_pos : 0 < 1 + (Qv.card : ℝ) * r := by positivity
  have hsum_eq : (∑ c : Fin q, z c) = ∑ c ∈ Qv, z c := by
    symm
    exact Finset.sum_subset (Finset.subset_univ Qv) (fun c _ hc => hz_out c hc)
  have hnum_eq : (∑ c : Fin q, (1 - w c) * z c) = ∑ c ∈ Qv, (1 - w c) * z c := by
    symm
    refine Finset.sum_subset (Finset.subset_univ Qv) (fun c _ hc => ?_)
    simp [hz_out c hc]
  have hsum_norm : ‖∑ c : Fin q, z c‖ ≤ (Qv.card : ℝ) * r / (1 + (Qv.card : ℝ) * r) := by
    rw [hsum_eq]
    calc ‖∑ c ∈ Qv, z c‖
      _ ≤ ∑ c ∈ Qv, ‖z c‖ := norm_sum_le _ _
      _ ≤ ∑ _c ∈ Qv, (r / (1 + (Qv.card : ℝ) * r)) := Finset.sum_le_sum hz_in
      _ = (Qv.card : ℝ) * (r / (1 + (Qv.card : ℝ) * r)) := by simp
      _ = (Qv.card : ℝ) * r / (1 + (Qv.card : ℝ) * r) := by ring
  have hdenom_lb : 1 / (1 + (Qv.card : ℝ) * r) ≤ ‖1 + ∑ c : Fin q, z c‖ := by
    have h1 : (1 : ℝ) - ‖∑ c : Fin q, z c‖ ≤ ‖(1 : ℂ) + ∑ c : Fin q, z c‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (-∑ c : Fin q, z c)
    have h2 : 1 / (1 + (Qv.card : ℝ) * r) ≤ 1 - ‖∑ c : Fin q, z c‖ := by
      have : 1 - (Qv.card : ℝ) * r / (1 + (Qv.card : ℝ) * r) = 1 / (1 + (Qv.card : ℝ) * r) := by
        field_simp
        ring
      linarith
    exact h2.trans h1
  have hne : 1 + ∑ c : Fin q, z c ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hdenom_lb
    have : 0 < 1 / (1 + (Qv.card : ℝ) * r) := by positivity
    linarith
  refine ⟨hne, ?_⟩
  have hnum_le : ‖∑ c : Fin q, (1 - w c) * z c‖ ≤ F * (r / (1 + (Qv.card : ℝ) * r)) := by
    rw [hnum_eq]
    calc ‖∑ c ∈ Qv, (1 - w c) * z c‖
      _ ≤ ∑ c ∈ Qv, ‖(1 - w c) * z c‖ := norm_sum_le _ _
      _ = ∑ c ∈ Qv, ‖1 - w c‖ * ‖z c‖ := by simp
      _ ≤ ∑ c ∈ Qv, ‖1 - w c‖ * (r / (1 + (Qv.card : ℝ) * r)) := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          exact mul_le_mul_of_nonneg_left (hz_in c hc) (norm_nonneg _)
      _ = (∑ c ∈ Qv, ‖1 - w c‖) * (r / (1 + (Qv.card : ℝ) * r)) := by
          rw [← Finset.sum_mul]
      _ ≤ F * (r / (1 + (Qv.card : ℝ) * r)) :=
          mul_le_mul_of_nonneg_right hMayer (by positivity)
  have hquot_le :
      ‖(∑ c : Fin q, (1 - w c) * z c) / (1 + ∑ c : Fin q, z c)‖ ≤ F * r := by
    rw [norm_div]
    have hden_pos : 0 < ‖1 + ∑ c : Fin q, z c‖ := lt_of_lt_of_le (by positivity) hdenom_lb
    rw [div_le_iff₀ hden_pos]
    calc ‖∑ c : Fin q, (1 - w c) * z c‖
      _ ≤ F * (r / (1 + (Qv.card : ℝ) * r)) := hnum_le
      _ = (F * r) * (1 / (1 + (Qv.card : ℝ) * r)) := by ring
      _ ≤ (F * r) * ‖1 + ∑ c : Fin q, z c‖ :=
          mul_le_mul_of_nonneg_left hdenom_lb (by positivity)
  calc ‖(1 : ℂ) - (∑ c : Fin q, (1 - w c) * z c) / (1 + ∑ c : Fin q, z c)‖
    _ ≤ ‖(1 : ℂ)‖ + ‖(∑ c : Fin q, (1 - w c) * z c) / (1 + ∑ c : Fin q, z c)‖ := norm_sub_le _ _
    _ = 1 + ‖(∑ c : Fin q, (1 - w c) * z c) / (1 + ∑ c : Fin q, z c)‖ := by simp
    _ ≤ 1 + F * r := by linarith

/-- **Supporting Lemma (Single-Neighbor Complex Damping Bound):**
For real parameters `r > 0` and `F ≥ 0`, `z : Fin q → ℂ` bounded componentwise by
`‖z_c‖ ≤ r / (1 + q r)`, and complex weights `w : Fin q → ℂ` with Mayer row-sum
`∑_c ‖1 - w_c‖ ≤ F`, we have `1 + ∑_c z_c ≠ 0` and
`‖1 - (∑_c (1 - w_c) z_c) / (1 + ∑_c z_c)‖ ≤ 1 + F r`. -/
theorem single_neighbor_damping_bound {q : ℕ}
    (r F : ℝ) (hr : 0 < r) (hF : 0 ≤ F)
    (w z : Fin q → ℂ)
    (hz : ∀ c, ‖z c‖ ≤ r / (1 + (q : ℝ) * r))
    (hMayer : ∑ c : Fin q, ‖1 - w c‖ ≤ F) :
    1 + ∑ c : Fin q, z c ≠ 0 ∧
      ‖1 - (∑ c : Fin q, (1 - w c) * z c) / (1 + ∑ c : Fin q, z c)‖ ≤ 1 + F * r := by
  refine single_neighbor_damping_bound_sub Finset.univ r F hr hF w z ?_ ?_ hMayer
  · intro c _
    simpa using hz c
  · intro c hc
    exact absurd (Finset.mem_univ c) hc

/-- **Supporting Theorem (`rStar` Positivity, Quadratic Identity, and Root Margin `< 1`):**
For every `Δ ≥ 3`, `q ≥ 1`, and `F > 0`, `r = rStar Δ q F` satisfies `r > 0`,
`q (Δ - 1) F r^2 + (Δ - 2) F r = 1`, and `q F r^2 < 1`. -/
theorem rStar_pos_and_quad {Δ q : ℕ} {F : ℝ}
    (hΔ : 3 ≤ Δ) (hq : 1 ≤ q) (hF : 0 < F) :
    0 < rStar Δ q F ∧
      (q : ℝ) * ((Δ : ℝ) - 1) * F * rStar Δ q F ^ 2 +
          ((Δ : ℝ) - 2) * F * rStar Δ q F = 1 ∧
      (q : ℝ) * F * rStar Δ q F ^ 2 < 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hΔ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set b : ℝ := ((d : ℝ) + 1) * F
  set a : ℝ := (q : ℝ) * ((d : ℝ) + 2) * F
  have hb_pos : 0 < b := by positivity
  have ha_pos : 0 < a := by positivity
  have hdisc_pos : 0 < b ^ 2 + 4 * a := by positivity
  set s : ℝ := Real.sqrt (b ^ 2 + 4 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc_pos
  have hs_sq : s ^ 2 = b ^ 2 + 4 * a := Real.sq_sqrt (le_of_lt hdisc_pos)
  have hden_pos : 0 < s + b := by positivity
  have hr_eq : rStar (d + 3) q F = 2 / (s + b) := rfl
  have hr_pos : 0 < rStar (d + 3) q F := by rw [hr_eq]; positivity
  -- Verify `a * r^2 + b * r = 1` by clearing `(s + b)^2` and substituting `s^2 = b^2 + 4*a`.
  have hquad_ab : a * rStar (d + 3) q F ^ 2 + b * rStar (d + 3) q F = 1 := by
    rw [hr_eq]
    have hne : s + b ≠ 0 := ne_of_gt hden_pos
    apply mul_right_cancel₀ (pow_ne_zero 2 hne)
    have hcalc : (a * (2 / (s + b)) ^ 2 + b * (2 / (s + b))) * (s + b) ^ 2 =
        4 * a + 2 * b * (s + b) := by
      field_simp
      ring
    rw [hcalc, one_mul]
    linear_combination -hs_sq
  have hcast1 : ((d + 3 : ℕ) : ℝ) - 1 = (d : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((d + 3 : ℕ) : ℝ) - 2 = (d : ℝ) + 1 := by push_cast; ring
  have hquad :
      (q : ℝ) * (((d + 3 : ℕ) : ℝ) - 1) * F * rStar (d + 3) q F ^ 2 +
          (((d + 3 : ℕ) : ℝ) - 2) * F * rStar (d + 3) q F = 1 := by
    rw [hcast1, hcast2]
    exact hquad_ab
  have hlt1 : (q : ℝ) * F * rStar (d + 3) q F ^ 2 < 1 := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hd2 : (2 : ℝ) ≤ (d : ℝ) + 2 := by linarith
    have h1 : (q : ℝ) * F * rStar (d + 3) q F ^ 2 < a * rStar (d + 3) q F ^ 2 := by
      have hr2 : 0 < rStar (d + 3) q F ^ 2 := sq_pos_of_pos hr_pos
      have ha_gt : (q : ℝ) * F < a := by
        dsimp [a]
        nlinarith
      exact mul_lt_mul_of_pos_right ha_gt hr2
    have hbr : 0 < b * rStar (d + 3) q F := mul_pos hb_pos hr_pos
    linarith
  exact ⟨hr_pos, hquad, hlt1⟩

/-- **Theorem 2(a) (Inhomogeneous Tree-Gauge Master Criterion):**
Suppose `W` is symmetric and dissipative (`‖W u v c c'‖ ≤ 1` on edges of `G`). Assign each site
`v ∈ V` an active species set `Q v ⊆ Fin q`, fugacity cap `α v ≥ 0`, and gauge `r v > 0`, with
directional Mayer caps `F u v ≥ 0` satisfying `∑_{c' ∈ Q v} ‖1 - W u v c c'‖ ≤ F u v` (`c ∈ Q u`).
Assume the fugacities are supported on `Q` (`‖λ_{v, c}‖ ≤ α v` for `c ∈ Q v` and `λ_{v, c} = 0`
for every inactive species `c ∉ Q v`). If for some `η ∈ (0, 1]` every `u ∈ V` satisfies the
`(deg_G(u) - 1)`-branching bound and the root-margin bound
`|Q u| α_u ∏_{v ∈ N_G(u)} (1 + F_{u→v} r_v) ≤ 1 - η`, then
`‖Ξ_G(V; λ, W)‖ ≥ η^{|V|} > 0` and `Ξ_G(V; λ, W) ≠ 0`. -/
theorem grandPartition_norm_ge_pow {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (Q : V → Finset (Fin q)) (α r : V → ℝ) (F : V → V → ℝ) (η : ℝ)
    (hη_pos : 0 < η) (_hη_le : η ≤ 1)
    (hα : ∀ v, 0 ≤ α v) (hr : ∀ v, 0 < r v)
    (hF_nonneg : ∀ u v, G.Adj u v → 0 ≤ F u v)
    (hMayer : ∀ u v, G.Adj u v → ∀ c ∈ Q u, ∑ c' ∈ Q v, ‖1 - W u v c c'‖ ≤ F u v)
    (hlam_in : ∀ v c, c ∈ Q v → ‖lam v c‖ ≤ α v)
    (hlam_out : ∀ v c, c ∉ Q v → lam v c = 0)
    (hBranch : ∀ u : V, ∀ U ⊆ G.neighborFinset u, U.card < G.degree u ∨ U = ∅ →
      α u * (∏ v ∈ U, (1 + F u v * r v)) ≤ r u / (1 + ((Q u).card : ℝ) * r u))
    (hRoot : ∀ u : V,
      ((Q u).card : ℝ) * α u * (∏ v ∈ G.neighborFinset u, (1 + F u v * r v)) ≤ 1 - η) :
    η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ ∧
      grandPartition G Finset.univ lam W hW ≠ 0 := by
  classical
  -- Admissibility predicate for intermediate damped fugacity profiles `μ`.
  let Admissible (μ : V → Fin q → ℂ) : Prop :=
    (∀ v c, c ∈ Q v → ‖μ v c‖ ≤ α v) ∧ (∀ v c, c ∉ Q v → μ v c = 0)
  -- Strong induction on `n = S.card` proving simultaneously:
  -- (I) `η ^ S.card ≤ ‖grandPartition G S μ W hW‖` and
  -- (II) `‖pinnedOccupationRatio G S μ W hW u c‖ ≤ r u / (1 + |Q u| r u)` when active degree < deg.
  have hind : ∀ (n : ℕ) (S : Finset V), S.card = n → ∀ (μ : V → Fin q → ℂ), Admissible μ →
      (η ^ S.card ≤ ‖grandPartition G S μ W hW‖) ∧
      (∀ u ∈ S, ((S.erase u).filter (G.Adj u)).card < G.degree u ∨
          (S.erase u).filter (G.Adj u) = ∅ →
        ∀ c ∈ Q u,
          ‖pinnedOccupationRatio G S μ W hW u c‖ ≤ r u / (1 + ((Q u).card : ℝ) * r u)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard μ hμ
      by_cases hSemp : S = ∅
      · subst hSemp
        refine ⟨?_, fun u hu => absurd hu (Finset.notMem_empty u)⟩
        rw [Finset.card_empty, pow_zero, grandPartition_empty]
        simp
      · -- Core ratio bound for any `u ∈ S` and `c ∈ Q u` by telescoping across `N_S(u) = (S.erase u).filter (G.Adj u)`.
        have hdamp_ratio : ∀ u ∈ S, ∀ c ∈ Q u,
            ‖grandPartition G (S.erase u) (dampedFugacity G u c μ W) W hW /
                grandPartition G (S.erase u) μ W hW‖ ≤
              ∏ v ∈ (S.erase u).filter (G.Adj u), (1 + F u v * r v) := by
          intro u hu c hc
          set H : Finset V := S.erase u
          have hH_lt : H.card < n := by
            rw [← hScard]
            exact Finset.card_erase_lt_of_mem hu
          set Nu : Finset V := H.filter (G.Adj u)
          -- Partial neighbor-damped profile updating `μ` on `U ⊆ Nu`.
          let partMu (U : Finset V) : V → Fin q → ℂ :=
            fun x c' => if x ∈ U then W u x c c' * μ x c' else μ x c'
          have hpart_adm : ∀ U ⊆ Nu, Admissible (partMu U) := by
            intro U hU
            refine ⟨fun x c' hc' => ?_, fun x c' hc' => ?_⟩
            · dsimp [partMu]
              split_ifs with hxU
              · have hadj : G.Adj u x := (Finset.mem_filter.mp (hU hxU)).2
                calc ‖W u x c c' * μ x c'‖
                  _ = ‖W u x c c'‖ * ‖μ x c'‖ := norm_mul _ _
                  _ ≤ 1 * α x := mul_le_mul (hDiss u x hadj c c') (hμ.1 x c' hc')
                        (norm_nonneg _) zero_le_one
                  _ = α x := one_mul _
              · exact hμ.1 x c' hc'
            · dsimp [partMu]
              split_ifs with hxU
              · simp [hμ.2 x c' hc']
              · exact hμ.2 x c' hc'
          -- Induct on `U ⊆ Nu` to telescope `grandPartition G H (partMu U) / grandPartition G H μ`.
          have htele : ∀ U : Finset V, U ⊆ Nu →
              ‖grandPartition G H (partMu U) W hW / grandPartition G H μ W hW‖ ≤
                ∏ v ∈ U, (1 + F u v * r v) := by
            intro U
            induction U using Finset.induction_on with
            | empty =>
              intro _
              have h0 : partMu ∅ = μ := by funext x c'; simp [partMu]
              have hH_ih := (ih H.card hH_lt H rfl μ hμ).1
              have hH_ne : grandPartition G H μ W hW ≠ 0 := by
                intro hz
                rw [hz, norm_zero] at hH_ih
                have : 0 < η ^ H.card := pow_pos hη_pos _
                linarith
              rw [h0, div_self hH_ne, norm_one, Finset.prod_empty]
            | @insert v U' hvU' ihU =>
              intro hUsub
              have hvNu : v ∈ Nu := hUsub (Finset.mem_insert_self v U')
              have hU'sub : U' ⊆ Nu := (Finset.subset_insert v U').trans hUsub
              obtain ⟨hvH, huv⟩ := Finset.mem_filter.mp hvNu
              have hadm' := hpart_adm U' hU'sub
              -- Both `H` and `H.erase v` have nonvanishing partition functions by `ih`.
              have hH_pos : 0 < ‖grandPartition G H (partMu U') W hW‖ :=
                lt_of_lt_of_le (pow_pos hη_pos _) (ih H.card hH_lt H rfl (partMu U') hadm').1
              have hH_ne : grandPartition G H (partMu U') W hW ≠ 0 := norm_pos_iff.mp hH_pos
              have hHe_lt : (H.erase v).card < n := lt_trans (Finset.card_erase_lt_of_mem hvH) hH_lt
              have hHe_pos : 0 < ‖grandPartition G (H.erase v) (partMu U') W hW‖ :=
                lt_of_lt_of_le (pow_pos hη_pos _)
                  (ih (H.erase v).card hHe_lt (H.erase v) rfl (partMu U') hadm').1
              have hHe_ne : grandPartition G (H.erase v) (partMu U') W hW ≠ 0 :=
                norm_pos_iff.mp hHe_pos
              -- Inside `H = S.erase u`, `v` has lost neighbor `u ∉ H`, so its active degree in `H` is `< deg_G(v)`.
              have hv_deg_lt : ((H.erase v).filter (G.Adj v)).card < G.degree v := by
                have hsub_er : (H.erase v).filter (G.Adj v) ⊆ (G.neighborFinset v).erase u := by
                  intro x hx
                  rw [Finset.mem_filter] at hx
                  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
                  refine ⟨?_, hx.2⟩
                  intro hxu
                  subst hxu
                  exact Finset.notMem_erase x S (Finset.mem_of_mem_erase hx.1)
                have hu_mem : u ∈ G.neighborFinset v :=
                  (G.mem_neighborFinset v u).mpr huv.symm
                calc ((H.erase v).filter (G.Adj v)).card
                  _ ≤ ((G.neighborFinset v).erase u).card := Finset.card_le_card hsub_er
                  _ < (G.neighborFinset v).card := Finset.card_erase_lt_of_mem hu_mem
                  _ = G.degree v := rfl
              have hz_bd : ∀ c' ∈ Q v,
                  ‖pinnedOccupationRatio G H (partMu U') W hW v c'‖ ≤
                    r v / (1 + ((Q v).card : ℝ) * r v) :=
                (ih H.card hH_lt H rfl (partMu U') hadm').2 v hvH (Or.inl hv_deg_lt)
              have hz_out : ∀ c', c' ∉ Q v →
                  pinnedOccupationRatio G H (partMu U') W hW v c' = 0 := by
                intro c' hc'
                simp [pinnedOccupationRatio, hadm'.2 v c' hc']
              -- Notice `partMu (insert v U') = rescaledSiteFugacity (partMu U') v (W u v c)`.
              have hpart_ins :
                  partMu (insert v U') = rescaledSiteFugacity (partMu U') v (fun c' => W u v c c') := by
                funext x c'
                dsimp [partMu, rescaledSiteFugacity]
                by_cases hxv : x = v
                · subst hxv
                  simp [hvU']
                · simp [hxv]
              have hstep_eq :=
                grandPartition_update_site_ratio G H hvH (partMu U') W hW
                  (fun c' => W u v c c') hHe_ne hH_ne
              have hstep_bd :=
                (single_neighbor_damping_bound_sub (Q v) (r v) (F u v) (hr v)
                  (hF_nonneg u v huv) (fun c' => W u v c c')
                  (fun c' => pinnedOccupationRatio G H (partMu U') W hW v c')
                  hz_bd hz_out (hMayer u v huv c hc)).2
              have hstep_norm :
                  ‖grandPartition G H (partMu (insert v U')) W hW /
                      grandPartition G H (partMu U') W hW‖ ≤ 1 + F u v * r v := by
                rw [hpart_ins, hstep_eq]
                exact hstep_bd
              have hmul_div :
                  grandPartition G H (partMu (insert v U')) W hW / grandPartition G H μ W hW =
                    (grandPartition G H (partMu (insert v U')) W hW /
                      grandPartition G H (partMu U') W hW) *
                    (grandPartition G H (partMu U') W hW / grandPartition G H μ W hW) := by
                field_simp
              rw [hmul_div, norm_mul, Finset.prod_insert hvU']
              exact mul_le_mul hstep_norm (ihU hU'sub) (norm_nonneg _)
                (by have := hF_nonneg u v huv; have := hr v; positivity)
          -- Match `partMu Nu` with `dampedFugacity G u c μ W` on `H`.
          have hNu_eq :
              grandPartition G H (dampedFugacity G u c μ W) W hW =
                grandPartition G H (partMu Nu) W hW := by
            refine grandPartition_congr_lam G H (fun x hx c' => ?_) W hW
            dsimp [dampedFugacity, partMu, Nu]
            simp [Finset.mem_filter, hx]
          rw [hNu_eq]
          exact htele Nu (Finset.Subset.refl Nu)
        -- Deduce (II): pinned occupation bound whenever `|N_S(u)| < deg_G(u)` or `N_S(u) = ∅`.
        have hII : ∀ u ∈ S, ((S.erase u).filter (G.Adj u)).card < G.degree u ∨
            (S.erase u).filter (G.Adj u) = ∅ →
            ∀ c ∈ Q u,
              ‖pinnedOccupationRatio G S μ W hW u c‖ ≤ r u / (1 + ((Q u).card : ℝ) * r u) := by
          intro u hu hdeg c hc
          have hsub_nbr : (S.erase u).filter (G.Adj u) ⊆ G.neighborFinset u := by
            intro x hx
            exact (G.mem_neighborFinset u x).mpr (Finset.mem_filter.mp hx).2
          unfold pinnedOccupationRatio
          rw [mul_div_assoc, norm_mul]
          calc ‖μ u c‖ *
                ‖grandPartition G (S.erase u) (dampedFugacity G u c μ W) W hW /
                  grandPartition G (S.erase u) μ W hW‖
            _ ≤ α u * (∏ v ∈ (S.erase u).filter (G.Adj u), (1 + F u v * r v)) :=
                mul_le_mul (hμ.1 u c hc) (hdamp_ratio u hu c hc) (norm_nonneg _) (hα u)
            _ ≤ r u / (1 + ((Q u).card : ℝ) * r u) :=
                hBranch u ((S.erase u).filter (G.Adj u)) hsub_nbr hdeg
        -- Deduce (I): pick any `u₀ ∈ S` and apply root-margin bound `≤ 1 - η`.
        obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSemp
        have hH₀_lt : (S.erase u₀).card < n := by
          rw [← hScard]
          exact Finset.card_erase_lt_of_mem hu₀
        have hH₀_ih := (ih (S.erase u₀).card hH₀_lt (S.erase u₀) rfl μ hμ).1
        have hH₀_pos : 0 < ‖grandPartition G (S.erase u₀) μ W hW‖ :=
          lt_of_lt_of_le (pow_pos hη_pos _) hH₀_ih
        have hH₀_ne : grandPartition G (S.erase u₀) μ W hW ≠ 0 := norm_pos_iff.mp hH₀_pos
        have hsub_nbr₀ : (S.erase u₀).filter (G.Adj u₀) ⊆ G.neighborFinset u₀ := by
          intro x hx
          exact (G.mem_neighborFinset u₀ x).mpr (Finset.mem_filter.mp hx).2
        have hprod_le_full :
            (∏ v ∈ (S.erase u₀).filter (G.Adj u₀), (1 + F u₀ v * r v)) ≤
              ∏ v ∈ G.neighborFinset u₀, (1 + F u₀ v * r v) := by
          rw [← Finset.prod_sdiff hsub_nbr₀]
          refine le_mul_of_one_le_left ?_ ?_
          · refine Finset.prod_nonneg (fun v hv => ?_)
            have hadj : G.Adj u₀ v := (Finset.mem_filter.mp hv).2
            have := hF_nonneg u₀ v hadj
            have := hr v
            positivity
          · refine Finset.prod_induction _ (fun x => 1 ≤ x)
              (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun v hv => ?_)
            have hadj : G.Adj u₀ v := (G.mem_neighborFinset u₀ v).mp (Finset.sdiff_subset hv)
            exact le_add_of_nonneg_right (mul_nonneg (hF_nonneg u₀ v hadj) (le_of_lt (hr v)))
        have hsum_z_le :
            ‖∑ c : Fin q, pinnedOccupationRatio G S μ W hW u₀ c‖ ≤ 1 - η := by
          have hsum_Q :
              (∑ c : Fin q, pinnedOccupationRatio G S μ W hW u₀ c) =
                ∑ c ∈ Q u₀, pinnedOccupationRatio G S μ W hW u₀ c := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => ?_)
            simp [pinnedOccupationRatio, hμ.2 u₀ c hc]
          rw [hsum_Q]
          calc ‖∑ c ∈ Q u₀, pinnedOccupationRatio G S μ W hW u₀ c‖
            _ ≤ ∑ c ∈ Q u₀, ‖pinnedOccupationRatio G S μ W hW u₀ c‖ := norm_sum_le _ _
            _ ≤ ∑ _c ∈ Q u₀, (α u₀ * ∏ v ∈ (S.erase u₀).filter (G.Adj u₀), (1 + F u₀ v * r v)) := by
                refine Finset.sum_le_sum (fun c hc => ?_)
                unfold pinnedOccupationRatio
                rw [mul_div_assoc, norm_mul]
                exact mul_le_mul (hμ.1 u₀ c hc) (hdamp_ratio u₀ hu₀ c hc) (norm_nonneg _) (hα u₀)
            _ = ((Q u₀).card : ℝ) * α u₀ *
                  (∏ v ∈ (S.erase u₀).filter (G.Adj u₀), (1 + F u₀ v * r v)) := by
                simp [mul_assoc]
            _ ≤ ((Q u₀).card : ℝ) * α u₀ *
                  (∏ v ∈ G.neighborFinset u₀, (1 + F u₀ v * r v)) := by
                refine mul_le_mul_of_nonneg_left hprod_le_full ?_
                have := hα u₀
                positivity
            _ ≤ 1 - η := hRoot u₀
        have hone_add_lb : η ≤ ‖(1 : ℂ) + ∑ c : Fin q, pinnedOccupationRatio G S μ W hW u₀ c‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (-∑ c : Fin q, pinnedOccupationRatio G S μ W hW u₀ c)
          simp only [norm_one, norm_neg, sub_neg_eq_add] at htri
          linarith
        have hfact :
            grandPartition G S μ W hW =
              grandPartition G (S.erase u₀) μ W hW *
                (1 + ∑ c : Fin q, pinnedOccupationRatio G S μ W hW u₀ c) := by
          rw [grandPartition_erase_add_damped G S hu₀ μ W hW, mul_add, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun c _ => ?_)
          unfold pinnedOccupationRatio
          field_simp
        have hI : η ^ S.card ≤ ‖grandPartition G S μ W hW‖ := by
          have hcard_eq : S.card = (S.erase u₀).card + 1 :=
            (Finset.card_erase_add_one hu₀).symm
          rw [hcard_eq, pow_succ, hfact, norm_mul]
          exact mul_le_mul hH₀_ih hone_add_lb (le_of_lt hη_pos) (norm_nonneg _)
        exact ⟨hI, hII⟩
  have hmain := (hind (Finset.univ : Finset V).card Finset.univ rfl lam ⟨hlam_in, hlam_out⟩).1
  rw [Finset.card_univ] at hmain
  refine ⟨hmain, ?_⟩
  intro hzero
  rw [hzero, norm_zero] at hmain
  have : 0 < η ^ Fintype.card V := pow_pos hη_pos _
  linarith

/-- Algebraic evaluations of `alphaCrit Δ q F` at `r = 1 / √(q F)` for `Δ ∈ {1, 2}`. -/
theorem alphaCrit_low_degree_identities {q : ℕ} {F : ℝ} (hq : 1 ≤ q) (hF : 0 < F) :
    let r := 1 / Real.sqrt ((q : ℝ) * F)
    alphaCrit 1 q F = r / (1 + (q : ℝ) * r) ∧
      (q : ℝ) * alphaCrit 1 q F * (1 + F * r) = 1 ∧
      alphaCrit 2 q F * (1 + F * r) = r / (1 + (q : ℝ) * r) ∧
      (q : ℝ) * alphaCrit 2 q F * (1 + F * r) ^ 2 = 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsqrt_mul : Real.sqrt ((q : ℝ) * F) = Real.sqrt (q : ℝ) * Real.sqrt F :=
    Real.sqrt_mul (le_of_lt hq_pos) F
  dsimp only [alphaCrit]
  rw [hsqrt_mul]
  generalize hsq_def : Real.sqrt (q : ℝ) = sq
  generalize hsF_def : Real.sqrt F = sF
  have hsq_pos : 0 < sq := hsq_def ▸ Real.sqrt_pos.mpr hq_pos
  have hsF_pos : 0 < sF := hsF_def ▸ Real.sqrt_pos.mpr hF
  have hsq_sq : (q : ℝ) = sq ^ 2 := by rw [← hsq_def, Real.sq_sqrt (le_of_lt hq_pos)]
  have hsF_sq : F = sF ^ 2 := by rw [← hsF_def, Real.sq_sqrt (le_of_lt hF)]
  rw [hsq_sq, hsF_sq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; try ring)

/-- **Theorem 2(b, Open Polydisk for `Δ ∈ {1, 2}`):**
For `Δ ∈ {1, 2}`, `q ≥ 1`, `F > 0`, and any finite simple graph `G` of maximum degree `≤ Δ` with
symmetric dissipative couplings of Mayer row-sum `≤ F`:
1. If `‖lam v c‖ ≤ (1 - η) α_c(Δ, q, F)` for `η ∈ (0, 1]`, then `‖Ξ_G(V; λ, W)‖ ≥ η^{|V|}`;
2. On the open polydisk `‖lam v c‖ < α_c(Δ, q, F)` (`∀ v, c`), `Ξ_G(V; λ, W) ≠ 0`. -/
theorem polydisk_zero_free_open {V : Type} [Fintype V] [DecidableEq V] {Δ q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : Δ = 1 ∨ Δ = 2) (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F)
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayer : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ F) :
    (∀ (lam : V → Fin q → ℂ) (η : ℝ), 0 < η → η ≤ 1 →
      (∀ v c, ‖lam v c‖ ≤ (1 - η) * alphaCrit Δ q F) →
      η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖) ∧
    (∀ (lam : V → Fin q → ℂ),
      (∀ v c, ‖lam v c‖ < alphaCrit Δ q F) →
      grandPartition G Finset.univ lam W hW ≠ 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hid1_br, hid1_rt, hid2_br, hid2_rt⟩ := alphaCrit_low_degree_identities hq hF
  set r0 : ℝ := 1 / Real.sqrt ((q : ℝ) * F)
  have hr0_pos : 0 < r0 := by dsimp [r0]; positivity
  have hac_pos : 0 < alphaCrit Δ q F := by
    rcases hΔ with rfl | rfl <;> { unfold alphaCrit; positivity }
  have hpart1 : ∀ (lam : V → Fin q → ℂ) (η : ℝ), 0 < η → η ≤ 1 →
      (∀ v c, ‖lam v c‖ ≤ (1 - η) * alphaCrit Δ q F) →
      η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ := by
    intro lam η hη_pos hη_le hlam
    refine (grandPartition_norm_ge_pow G lam W hW hDiss
      (fun _ => Finset.univ) (fun _ => (1 - η) * alphaCrit Δ q F) (fun _ => r0)
      (fun _ _ => F) η hη_pos hη_le
      (fun _ => mul_nonneg (by linarith) (le_of_lt hac_pos))
      (fun _ => hr0_pos)
      (fun _ _ _ => le_of_lt hF)
      (fun u v huv c _ => hMayer u v huv c)
      (fun v c _ => hlam v c)
      (fun v c hc => absurd (Finset.mem_univ c) hc)
      ?_ ?_).1
    · intro u U hU hcard
      simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const]
      have hU_le : U.card ≤ Δ - 1 := by
        have hdu := hdeg u
        rcases hcard with hlt | rfl
        · omega
        · simp
      have h1Fr : 1 ≤ 1 + F * r0 := by have := mul_pos hF hr0_pos; linarith
      have hpow_le : (1 + F * r0) ^ U.card ≤ (1 + F * r0) ^ (Δ - 1) :=
        pow_le_pow_right₀ h1Fr hU_le
      have h1m : 1 - η ≤ 1 := by linarith
      calc (1 - η) * alphaCrit Δ q F * (1 + F * r0) ^ U.card
        _ ≤ 1 * alphaCrit Δ q F * (1 + F * r0) ^ (Δ - 1) := by
            refine mul_le_mul ?_ hpow_le (by positivity) (by positivity)
            nlinarith
        _ = r0 / (1 + (q : ℝ) * r0) := by
            rw [one_mul]
            rcases hΔ with rfl | rfl
            · simpa using hid1_br
            · simpa using hid2_br
    · intro u
      simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const]
      have h1Fr : 1 ≤ 1 + F * r0 := by have := mul_pos hF hr0_pos; linarith
      have hpow_le : (1 + F * r0) ^ (G.neighborFinset u).card ≤ (1 + F * r0) ^ Δ :=
        pow_le_pow_right₀ h1Fr (hdeg u)
      calc (q : ℝ) * ((1 - η) * alphaCrit Δ q F) * (1 + F * r0) ^ (G.neighborFinset u).card
        _ = (1 - η) * ((q : ℝ) * alphaCrit Δ q F * (1 + F * r0) ^ (G.neighborFinset u).card) := by
            ring
        _ ≤ (1 - η) * ((q : ℝ) * alphaCrit Δ q F * (1 + F * r0) ^ Δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 1 - η := by
            rcases hΔ with rfl | rfl
            · rw [pow_one, hid1_rt, mul_one]
            · rw [hid2_rt, mul_one]
  refine ⟨hpart1, ?_⟩
  intro lam hlt
  by_cases hV : IsEmpty V
  · have hcard0 : (Finset.univ : Finset V) = ∅ := Finset.univ_eq_empty_iff.mpr hV
    rw [hcard0, grandPartition_empty]
    exact one_ne_zero
  · rw [not_isEmpty_iff] at hV
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    -- Since `V × Fin q` is finite and nonempty, `max_{v,c} ‖lam v c‖ < alphaCrit Δ q F`.
    let S_all : Finset (V × Fin q) := Finset.univ
    have hS_ne : S_all.Nonempty := Finset.univ_nonempty
    let M : ℝ := S_all.sup' hS_ne (fun p => ‖lam p.1 p.2‖)
    have hM_lt : M < alphaCrit Δ q F := by
      rw [Finset.sup'_lt_iff]
      intro p _
      exact hlt p.1 p.2
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨p0, hp0⟩ := hS_ne
      exact le_trans (norm_nonneg _) (Finset.le_sup' (fun p : V × Fin q => ‖lam p.1 p.2‖) hp0)
    let η : ℝ := 1 - M / alphaCrit Δ q F
    have hη_pos : 0 < η := by
      dsimp [η]
      rw [sub_pos, div_lt_one hac_pos]
      exact hM_lt
    have hη_le : η ≤ 1 := by
      dsimp [η]
      have : 0 ≤ M / alphaCrit Δ q F := div_nonneg hM_nonneg (le_of_lt hac_pos)
      linarith
    have hlam_le : ∀ v c, ‖lam v c‖ ≤ (1 - η) * alphaCrit Δ q F := by
      intro v c
      have hle_M : ‖lam v c‖ ≤ M :=
        Finset.le_sup' (fun p : V × Fin q => ‖lam p.1 p.2‖) (Finset.mem_univ (v, c))
      have heq : (1 - η) * alphaCrit Δ q F = M := by
        dsimp [η]
        field_simp
        ring
      linarith
    have hlb := hpart1 lam η hη_pos hη_le hlam_le
    intro hzero
    rw [hzero, norm_zero] at hlb
    have : 0 < η ^ Fintype.card V := pow_pos hη_pos _
    linarith

/-- **Theorem 2(b, Closed Polydisk for `Δ ≥ 3`):**
For `Δ ≥ 3`, `q ≥ 1`, `F > 0`, and any finite simple graph `G` of maximum degree `≤ Δ` with
symmetric dissipative couplings of Mayer row-sum `≤ F`, on the **closed** polydisk
`‖lam v c‖ ≤ α_c(Δ, q, F)` (`∀ v, c`),
`‖Ξ_G(V; λ, W)‖ ≥ ((1 - q F r_*^2) / (1 + q r_*))^{|V|} > 0` and `Ξ_G(V; λ, W) ≠ 0`. -/
theorem polydisk_zero_free_closed {V : Type} [Fintype V] [DecidableEq V] {Δ q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : 3 ≤ Δ) (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F)
    (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayer : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ F)
    (hlam : ∀ v c, ‖lam v c‖ ≤ alphaCrit Δ q F) :
    let r := rStar Δ q F
    0 < (1 - (q : ℝ) * F * r ^ 2) / (1 + (q : ℝ) * r) ∧
      ((1 - (q : ℝ) * F * r ^ 2) / (1 + (q : ℝ) * r)) ^ Fintype.card V ≤
        ‖grandPartition G Finset.univ lam W hW‖ ∧
      grandPartition G Finset.univ lam W hW ≠ 0 := by
  obtain ⟨hr_pos, _hquad, hqFr2_lt⟩ := rStar_pos_and_quad hΔ hq hF
  set r : ℝ := rStar Δ q F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set η : ℝ := (1 - (q : ℝ) * F * r ^ 2) / (1 + (q : ℝ) * r)
  have hη_pos : 0 < η := by
    dsimp [η]
    exact div_pos (by linarith) (by positivity)
  have hη_le : η ≤ 1 := by
    dsimp [η]
    rw [div_le_one (by positivity)]
    have h1 : 0 ≤ (q : ℝ) * F * r ^ 2 := by positivity
    have h2 : 0 ≤ (q : ℝ) * r := by positivity
    linarith
  have hac_eq : alphaCrit Δ q F = r / ((1 + (q : ℝ) * r) * (1 + F * r) ^ (Δ - 1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hΔ
    rfl
  have hac_nonneg : 0 ≤ alphaCrit Δ q F := by
    rw [hac_eq]
    positivity
  have hres := grandPartition_norm_ge_pow G lam W hW hDiss
    (fun _ => Finset.univ) (fun _ => alphaCrit Δ q F) (fun _ => r) (fun _ _ => F) η
    hη_pos hη_le (fun _ => hac_nonneg) (fun _ => hr_pos) (fun _ _ _ => le_of_lt hF)
    (fun u v huv c _ => hMayer u v huv c)
    (fun v c _ => hlam v c) (fun v c hc => absurd (Finset.mem_univ c) hc) ?_ ?_
  · exact ⟨hη_pos, hres.1, hres.2⟩
  · intro u U _ hcard
    simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const]
    have hU_le : U.card ≤ Δ - 1 := by
      have hdu := hdeg u
      rcases hcard with hlt | rfl
      · omega
      · simp
    have h1Fr : 1 ≤ 1 + F * r := by have := mul_pos hF hr_pos; linarith
    calc alphaCrit Δ q F * (1 + F * r) ^ U.card
      _ ≤ alphaCrit Δ q F * (1 + F * r) ^ (Δ - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1Fr hU_le) hac_nonneg
      _ = r / (1 + (q : ℝ) * r) := by
          rw [hac_eq]
          field_simp
  · intro u
    simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_const]
    have h1Fr : 1 ≤ 1 + F * r := by have := mul_pos hF hr_pos; linarith
    have hpow_eq : (1 + F * r) ^ Δ = (1 + F * r) ^ (Δ - 1) * (1 + F * r) := by
      rw [← pow_succ]
      congr 1
      omega
    calc (q : ℝ) * alphaCrit Δ q F * (1 + F * r) ^ (G.neighborFinset u).card
      _ ≤ (q : ℝ) * alphaCrit Δ q F * (1 + F * r) ^ Δ := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1Fr (hdeg u)) ?_
          positivity
      _ = 1 - η := by
          rw [hac_eq, hpow_eq]
          dsimp [η]
          field_simp
          ring

/-- **Theorem 2(c) (Necessity of the Dissipative Disk `|W^{(e)}_{c, c'}| ≤ 1`):**
On `K_{11} = (⊤ : SimpleGraph (Fin 11))` (`Δ = 10`, `q = 1`), the ferromagnetic coupling
`W ≡ 2 > 1` has the same Mayer magnitude `|1 - W| = 1 = F` as hard-core repulsion (`W = 0`), where
`α_c(10, 1, 1) = 9^9 / 10^{10}`; yet at `z = -1/32`, `‖z‖ = 1/32 < α_c(10, 1, 1)` and
`Ξ_{K_{11}}(-1/32; 2) = 0`. -/
theorem ferromagnetic_K11_lee_yang_counterexample :
    let G : SimpleGraph (Fin 11) := ⊤
    let W : Fin 11 → Fin 11 → Fin 1 → Fin 1 → ℂ := fun _ _ _ _ => (2 : ℂ)
    let hW : IsSymmetricCoupling W := fun _ _ _ _ => rfl
    let z : ℂ := (-1 / 32 : ℂ)
    (∀ v : Fin 11, G.degree v ≤ 10) ∧
      (∀ u v c, ∑ c' : Fin 1, ‖1 - W u v c c'‖ ≤ 1) ∧
      alphaCrit 10 1 1 = (9 : ℝ) ^ 9 / (10 : ℝ) ^ 10 ∧
      ‖z‖ = 1 / 32 ∧
      ‖z‖ < alphaCrit 10 1 1 ∧
      grandPartition G Finset.univ (fun _ _ => z) W hW = 0 := by
  dsimp only
  have hdeg : ∀ v : Fin 11, (⊤ : SimpleGraph (Fin 11)).degree v ≤ 10 := by
    intro v
    have hsub : (⊤ : SimpleGraph (Fin 11)).neighborFinset v ⊆ Finset.univ.erase v := by
      intro x hx
      have hadj := ((⊤ : SimpleGraph (Fin 11)).mem_neighborFinset v x).mp hx
      exact Finset.mem_erase.mpr ⟨hadj.symm, Finset.mem_univ x⟩
    calc (⊤ : SimpleGraph (Fin 11)).degree v
      _ = ((⊤ : SimpleGraph (Fin 11)).neighborFinset v).card := rfl
      _ ≤ ((Finset.univ : Finset (Fin 11)).erase v).card := Finset.card_le_card hsub
      _ = 10 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hmayer : ∀ (u v : Fin 11) (c : Fin 1),
      ∑ c' : Fin 1, ‖(1 : ℂ) - (2 : ℂ)‖ ≤ (1 : ℝ) := by
    intro _ _ _
    norm_num
  have hr10 : rStar 10 1 1 = 1 / 9 := by
    unfold rStar
    dsimp only
    have hb2 : ((((7 : ℕ) : ℝ) + 1) * 1) ^ 2 + 4 * (((1 : ℕ) : ℝ) * (((7 : ℕ) : ℝ) + 2) * 1) =
        (10 : ℝ) ^ 2 := by norm_num
    rw [hb2, Real.sqrt_sq (by norm_num)]
    norm_num
  have hac10 : alphaCrit 10 1 1 = (9 : ℝ) ^ 9 / (10 : ℝ) ^ 10 := by
    unfold alphaCrit
    dsimp only
    rw [show rStar (7 + 3) 1 1 = 1 / 9 from hr10]
    norm_num
  have hznorm : ‖(-1 / 32 : ℂ)‖ = 1 / 32 := by norm_num
  have hz_lt : ‖(-1 / 32 : ℂ)‖ < alphaCrit 10 1 1 := by
    rw [hznorm, hac10]
    norm_num
  -- Prove `grandPartition ⊤ univ (-1/32) 2 = 0` via the complement involution `τ(σ) v := isNone`.
  refine ⟨hdeg, hmayer, hac10, hznorm, hz_lt, ?_⟩
  have hW2 : IsSymmetricCoupling (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) :=
    fun _ _ _ _ => rfl
  let term (σ : Fin 11 → Option (Fin 1)) : ℂ :=
    (∏ v : Fin 11, match σ v with | none => (1 : ℂ) | some _ => (-1 / 32 : ℂ)) *
    (∏ e ∈ (⊤ : SimpleGraph (Fin 11)).edgeFinset,
      edgeLiftWeight (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 σ e)
  have hgp_term :
      grandPartition (⊤ : SimpleGraph (Fin 11)) Finset.univ
        (fun (_ : Fin 11) (_ : Fin 1) => (-1 / 32 : ℂ))
        (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 =
      ∑ σ : Fin 11 → Option (Fin 1), term σ := by
    unfold grandPartition
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs with hcond
    · dsimp only [term, edgeLiftWeight]
      congr 1
      refine Finset.prod_congr rfl (fun v _ => ?_)
      cases σ v <;> rfl
    · exfalso
      exact hcond (fun v hv => absurd (Finset.mem_univ v) hv)
  change grandPartition (⊤ : SimpleGraph (Fin 11)) Finset.univ
    (fun (_ : Fin 11) (_ : Fin 1) => (-1 / 32 : ℂ))
    (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 = 0
  rw [hgp_term]
  -- Complement involution flipping `none ↔ some 0`.
  let flipOpt : Option (Fin 1) → Option (Fin 1)
    | none => some 0
    | some _ => none
  have hflip_inv : ∀ o : Option (Fin 1), flipOpt (flipOpt o) = o := by
    rintro (_ | ⟨c, hc⟩)
    · rfl
    · have hc0 : c = 0 := Nat.lt_one_iff.mp hc
      subst hc0
      rfl
  let τ : (Fin 11 → Option (Fin 1)) ≃ (Fin 11 → Option (Fin 1)) :=
    { toFun := fun σ v => flipOpt (σ v)
      invFun := fun σ v => flipOpt (σ v)
      left_inv := fun σ => funext (fun v => hflip_inv (σ v))
      right_inv := fun σ => funext (fun v => hflip_inv (σ v)) }
  -- Express `term σ` purely in terms of occupied cardinality `k = |{v | (σ v).isSome}|`.
  have hterm_card : ∀ σ : Fin 11 → Option (Fin 1),
      let A := Finset.univ.filter (fun v : Fin 11 => (σ v).isSome)
      term σ = (-1 / 32 : ℂ) ^ A.card * (2 : ℂ) ^ (A.card * (A.card - 1) / 2) := by
    intro σ
    set A : Finset (Fin 11) := Finset.univ.filter (fun v : Fin 11 => (σ v).isSome)
    have hsite :
        (∏ v : Fin 11, match σ v with | none => (1 : ℂ) | some _ => (-1 / 32 : ℂ)) =
          (-1 / 32 : ℂ) ^ A.card := by
      have hsplit := (Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun v : Fin 11 => (σ v).isSome)
        (fun v : Fin 11 => match σ v with | none => (1 : ℂ) | some _ => (-1 / 32 : ℂ))).symm
      rw [hsplit]
      have h1 : (∏ v ∈ A, match σ v with | none => (1 : ℂ) | some _ => (-1 / 32 : ℂ)) =
          (-1 / 32 : ℂ) ^ A.card := by
        calc (∏ v ∈ A, match σ v with | none => (1 : ℂ) | some _ => (-1 / 32 : ℂ))
          _ = ∏ _v ∈ A, (-1 / 32 : ℂ) := by
              refine Finset.prod_congr rfl (fun v hv => ?_)
              have his : (σ v).isSome = true := (Finset.mem_filter.mp hv).2
              cases hσ : σ v <;> simp_all
          _ = (-1 / 32 : ℂ) ^ A.card := Finset.prod_const _
      have h2 : (∏ v ∈ Finset.univ.filter (fun v : Fin 11 => ¬ (σ v).isSome = true),
          match σ v with | none => (1 : ℂ) | some _ => (-1 / 32 : ℂ)) = 1 := by
        refine Finset.prod_eq_one (fun v hv => ?_)
        have his : ¬ (σ v).isSome = true := (Finset.mem_filter.mp hv).2
        cases hσ : σ v <;> simp_all
      rw [h1, h2, mul_one]
    -- Count edges of `⊤` with both endpoints in `A`.
    let E_A := (⊤ : SimpleGraph (Fin 11)).edgeFinset.filter
      (fun e => ∀ v ∈ e, v ∈ A)
    have hedge :
        (∏ e ∈ (⊤ : SimpleGraph (Fin 11)).edgeFinset,
          edgeLiftWeight (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 σ e) =
        (2 : ℂ) ^ E_A.card := by
      have hsplit := (Finset.prod_filter_mul_prod_filter_not (⊤ : SimpleGraph (Fin 11)).edgeFinset
        (fun e => ∀ v ∈ e, v ∈ A)
        (fun e => edgeLiftWeight (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 σ e)).symm
      rw [hsplit]
      have h1 : (∏ e ∈ E_A,
          edgeLiftWeight (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 σ e) =
          (2 : ℂ) ^ E_A.card := by
        calc (∏ e ∈ E_A, edgeLiftWeight (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 σ e)
          _ = ∏ _e ∈ E_A, (2 : ℂ) := by
              refine Finset.prod_congr rfl (fun e he => ?_)
              have hall := (Finset.mem_filter.mp he).2
              induction e using Sym2.ind with
              | _ x y =>
                have hx : (σ x).isSome = true :=
                  (Finset.mem_filter.mp (hall x (Sym2.mem_mk_left x y))).2
                have hy : (σ y).isSome = true :=
                  (Finset.mem_filter.mp (hall y (Sym2.mem_mk_right x y))).2
                cases hσx : σ x <;> cases hσy : σ y <;>
                  simp_all [edgeLiftWeight, siteBondWeight]
          _ = (2 : ℂ) ^ E_A.card := Finset.prod_const _
      have h2 : (∏ e ∈ (⊤ : SimpleGraph (Fin 11)).edgeFinset.filter (fun e => ¬ ∀ v ∈ e, v ∈ A),
          edgeLiftWeight (fun (_ _ : Fin 11) (_ _ : Fin 1) => (2 : ℂ)) hW2 σ e) = 1 := by
        refine Finset.prod_eq_one (fun e he => ?_)
        have hnot := (Finset.mem_filter.mp he).2
        push_neg at hnot
        obtain ⟨v, hve, hvA⟩ := hnot
        have hnone : σ v = none := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
          cases hσ : σ v <;> simp_all
        induction e using Sym2.ind with
        | _ x y =>
          rcases Sym2.mem_iff.mp hve with rfl | rfl <;>
            simp [edgeLiftWeight, siteBondWeight, hnone]
      rw [h1, h2, mul_one]
    -- Show `2 * E_A.card = A.offDiag.card = A.card * (A.card - 1)` via `Sym2.mk` 2-to-1 map.
    have hcard_EA : E_A.card = A.card * (A.card - 1) / 2 := by
      have h2 : 2 * E_A.card = A.offDiag.card := by
        have himg : A.offDiag.image (fun p => s(p.1, p.2)) = E_A := by
          ext e
          simp only [Finset.mem_image, Finset.mem_offDiag, E_A, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset]
          induction e using Sym2.ind with
          | _ x y =>
            constructor
            · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, heq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · refine ⟨hab, fun v hv => ?_⟩
                rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
              · refine ⟨hab.symm, fun v hv => ?_⟩
                rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
            · rintro ⟨hxy, hall⟩
              exact ⟨(x, y), ⟨hall x (Sym2.mem_mk_left x y),
                hall y (Sym2.mem_mk_right x y), hxy⟩, rfl⟩
        rw [← himg]
        have hfib : ∀ e ∈ A.offDiag.image (fun p => s(p.1, p.2)),
            (A.offDiag.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
          intro e he
          rw [himg, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := he.1
            have hxA : x ∈ A := he.2 x (Sym2.mem_mk_left x y)
            have hyA : y ∈ A := he.2 y (Sym2.mem_mk_right x y)
            have hset : A.offDiag.filter (fun p => s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩
              simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
              constructor
              · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                · left; exact ⟨rfl, rfl⟩
                · right; exact ⟨rfl, rfl⟩
              · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact ⟨⟨hxA, hyA, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩
                · exact ⟨⟨hyA, hxA, hxy.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
            rw [hset, Finset.card_pair]
            intro hpair
            exact hxy (Prod.mk.inj hpair).1
        have hsum_fib := Finset.card_eq_sum_card_image (fun p : Fin 11 × Fin 11 => s(p.1, p.2)) A.offDiag
        rw [hsum_fib, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [Finset.offDiag_card] at h2
      have hAle : A.card ≤ 11 := by simpa using Finset.card_le_univ A
      set k := A.card
      interval_cases k <;> omega
    dsimp [term]
    rw [hsite, hedge, hcard_EA]
  -- Pair `σ` with `τ σ`: `|(τ σ) occupied| = 11 - |σ occupied|`, so `term (τ σ) = - term σ`.
  have hanti : ∀ σ : Fin 11 → Option (Fin 1), term (τ σ) = - term σ := by
    intro σ
    set A := Finset.univ.filter (fun v : Fin 11 => (σ v).isSome)
    set B := Finset.univ.filter (fun v : Fin 11 => (τ σ v).isSome)
    have hBA : B = Aᶜ := by
      ext v
      simp only [B, A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, τ,
        Equiv.coe_fn_mk]
      cases σ v <;> simp [flipOpt]
    have hBcard : B.card = 11 - A.card := by
      rw [hBA, Finset.card_compl, Fintype.card_fin]
    have hAle : A.card ≤ 11 := by
      simpa using Finset.card_le_univ A
    rw [hterm_card (τ σ), hterm_card σ]
    change (-1 / 32 : ℂ) ^ B.card * (2 : ℂ) ^ (B.card * (B.card - 1) / 2) =
      -((-1 / 32 : ℂ) ^ A.card * (2 : ℂ) ^ (A.card * (A.card - 1) / 2))
    rw [hBcard]
    set k := A.card
    interval_cases k <;> norm_num
  have hsum_tau : (∑ σ : Fin 11 → Option (Fin 1), term (τ σ)) =
      ∑ σ : Fin 11 → Option (Fin 1), term σ :=
    Equiv.sum_comp τ term
  have hsum_neg : (∑ σ : Fin 11 → Option (Fin 1), term (τ σ)) =
      -(∑ σ : Fin 11 → Option (Fin 1), term σ) := by
    simp_rw [hanti, Finset.sum_neg_distrib]
  have h2zero : (2 : ℂ) * (∑ σ : Fin 11 → Option (Fin 1), term σ) = 0 := by
    have heq : (∑ σ : Fin 11 → Option (Fin 1), term σ) =
        -(∑ σ : Fin 11 → Option (Fin 1), term σ) := hsum_tau.symm.trans hsum_neg
    calc (2 : ℂ) * (∑ σ : Fin 11 → Option (Fin 1), term σ)
      _ = (∑ σ : Fin 11 → Option (Fin 1), term σ) +
            (∑ σ : Fin 11 → Option (Fin 1), term σ) := two_mul _
      _ = (∑ σ : Fin 11 → Option (Fin 1), term σ) +
            (-(∑ σ : Fin 11 → Option (Fin 1), term σ)) := by nth_rw 2 [heq]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2zero).resolve_left (by norm_num)

end MultiSpeciesLatticeGas
