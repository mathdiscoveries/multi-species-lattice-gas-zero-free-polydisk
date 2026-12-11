/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MultiSpeciesLatticeGas.PolydiskZeroFree

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 3: Variational Global Maxima & Strict Dominance Over Scott–Sokal, BFPS, and Temmel

Proves:
1. `alphaCrit_isGreatest_treeGaugePhi`: for every `Δ ≥ 2, q ≥ 1, F > 0`, `α_c(Δ, q, F)` is the
   global maximum (`IsGreatest`) of `treeGaugePhi Δ q F` on `(0, ∞)`.
2. `scott_sokal_soft_strict_lt`: for every `Δ ≥ 1, F > 0`, Scott–Sokal's (2005, Cor. 5.2) `q = 1`
   soft-core objective attains its global maximum `α_SS(Δ, F)` on `(0, ∞)` and satisfies
   `α_SS(Δ, F) < α_c(Δ, 1, F)`.
3. `bfps_strict_lt`: for Bissacot–Fernández–Procacci–Scoppola's (2011, Theorem 4) closed-neighborhood
   hard `q`-Potts scalar objective `bfpsPhi Δ q μ = μ / (μ + (1 + (q - 1)μ)(1 + μ)^Δ)` (`F = 1`,
   arising from `G □ K_q` over a triangle-free base graph `G` of maximum degree `Δ`), at
   `(Δ, q) = (1, 1)` (`K_2`) its supremum (`IsLUB`) on `(0, ∞)` equals `α_c(1, 1, 1) = 1/2`, while
   for every `Δ ≥ 1, q ≥ 1` with `2 ≤ Δ ∨ 2 ≤ q` it attains a global maximum `α_BFPS(Δ, q)`
   (`IsGreatest`) on `(0, ∞)` satisfying `α_BFPS(Δ, q) < α_c(Δ, q, 1)`.
4. `temmel_scub_strict_lt`: for Temmel's (2014, Eq. 21) Returning SCUB scalar objective
   `temmelPhi Δ q μ = μ / ((1 + μ)(1 + (q - 2)μ)(1 + μ)^Δ)` (`F = 1`, arising from `G □ K_q` over
   a triangle-free base graph `G` of maximum degree `Δ`), at `(Δ, q) = (2, 3)` its global maximum on
   `(0, ∞)` is `27 / 256`, and for every `Δ ≥ 1, q ≥ 2` it attains a global maximum `α_Tem(Δ, q)`
   (`IsGreatest`) on `(0, ∞)` satisfying `α_Tem(Δ, q) < α_c(Δ, q, 1)`.
5. `shifted_species_strict_lt`: neutral shifted-species scalar baseline comparison at `F = 1` for
   all `Δ ≥ 1, q ≥ 2`, showing `μ / ((1 + (q - 1)μ)(1 + μ)^Δ)` attains global maximum
   `α_c(Δ + 1, q - 1, 1)` on `(0, ∞)` and satisfies `α_c(Δ + 1, q - 1, 1) < α_c(Δ, q, 1)` (with
   `Δ = 1` proved separately from `Δ ≥ 2`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace MultiSpeciesLatticeGas

/-- Core Bernoulli + sum-of-squares global maximizer lemma for `r ↦ r / ((1 + A r)(1 + B r)^m)`:
whenever `m ≥ 1`, `A > 0`, `B > 0`, and `rs > 0` satisfies `m A B rs^2 + (m - 1) B rs = 1`,
`rs` achieves the global maximum of `r / ((1 + A r)(1 + B r)^m)` over all `r > 0`. -/
theorem bernoulli_sos_isGreatest {m : ℕ} (hm : 1 ≤ m) {A B rs : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hrs : 0 < rs)
    (hquad : (m : ℝ) * A * B * rs ^ 2 + ((m : ℝ) - 1) * B * rs = 1) :
    IsGreatest {y : ℝ | ∃ r : ℝ, 0 < r ∧ r / ((1 + A * r) * (1 + B * r) ^ m) = y}
      (rs / ((1 + A * rs) * (1 + B * rs) ^ m)) := by
  refine ⟨⟨rs, hrs, rfl⟩, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  have h1Ar : 0 < 1 + A * r := by positivity
  have h1Br : 0 < 1 + B * r := by positivity
  have h1Ars : 0 < 1 + A * rs := by positivity
  have h1Brs : 0 < 1 + B * rs := by positivity
  rw [div_le_div_iff₀ (mul_pos h1Ar (pow_pos h1Br m)) (mul_pos h1Ars (pow_pos h1Brs m))]
  set x : ℝ := B * (r - rs) / (1 + B * rs)
  have hx_ge : -2 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ h1Brs]
    nlinarith
  have hbern : 1 + (m : ℝ) * x ≤ (1 + x) ^ m := one_add_mul_le_pow hx_ge m
  have h1x_eq : 1 + x = (1 + B * r) / (1 + B * rs) := by
    dsimp [x]
    field_simp
    ring
  rw [h1x_eq, div_pow] at hbern
  have hpow_lb :
      (1 + B * rs) ^ (m - 1) * (1 + B * rs + (m : ℝ) * B * (r - rs)) ≤ (1 + B * r) ^ m := by
    have hmul := mul_le_mul_of_nonneg_left hbern (pow_nonneg (le_of_lt h1Brs) m)
    have hpow_m : (1 + B * rs) ^ m * ((1 + B * r) ^ m / (1 + B * rs) ^ m) = (1 + B * r) ^ m :=
      mul_div_cancel₀ _ (ne_of_gt (pow_pos h1Brs m))
    have hlhs' : (1 + B * rs) ^ m * (1 + (m : ℝ) * x) =
        (1 + B * rs) ^ (m - 1) * (1 + B * rs + (m : ℝ) * B * (r - rs)) := by
      have hsplit : (1 + B * rs) ^ m = (1 + B * rs) ^ (m - 1) * (1 + B * rs) := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hsplit]
      dsimp [x]
      field_simp
    rw [hpow_m, hlhs'] at hmul
    exact hmul
  have hsos :
      r * ((1 + A * rs) * (1 + B * rs)) ≤
        rs * (1 + A * r) * (1 + B * rs + (m : ℝ) * B * (r - rs)) := by
    have hdiff :
        rs * (1 + A * r) * (1 + B * rs + (m : ℝ) * B * (r - rs)) -
            r * ((1 + A * rs) * (1 + B * rs)) =
          A * B * (m : ℝ) * rs * (r - rs) ^ 2 +
            (r - rs) * ((m : ℝ) * A * B * rs ^ 2 + ((m : ℝ) - 1) * B * rs - 1) := by
      ring
    have hq0 : (m : ℝ) * A * B * rs ^ 2 + ((m : ℝ) - 1) * B * rs - 1 = 0 := by
      linarith [hquad]
    rw [hq0, mul_zero, add_zero] at hdiff
    have hnn : 0 ≤ A * B * (m : ℝ) * rs * (r - rs) ^ 2 := by positivity
    linarith [hdiff, hnn]
  have hpow_split : (1 + B * rs) ^ m = (1 + B * rs) * (1 + B * rs) ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc r * ((1 + A * rs) * (1 + B * rs) ^ m)
    _ = (r * ((1 + A * rs) * (1 + B * rs))) * (1 + B * rs) ^ (m - 1) := by
        rw [hpow_split]
        ring
    _ ≤ (rs * (1 + A * r) * (1 + B * rs + (m : ℝ) * B * (r - rs))) * (1 + B * rs) ^ (m - 1) :=
        mul_le_mul_of_nonneg_right hsos (pow_nonneg (le_of_lt h1Brs) _)
    _ = rs * (1 + A * r) * ((1 + B * rs) ^ (m - 1) * (1 + B * rs + (m : ℝ) * B * (r - rs))) := by
        ring
    _ ≤ rs * (1 + A * r) * (1 + B * r) ^ m := by
        refine mul_le_mul_of_nonneg_left hpow_lb ?_
        positivity
    _ = rs * ((1 + A * r) * (1 + B * r) ^ m) := by
        ring

/-- **Supporting Theorem (Variational Characterization of `α_c` for `Δ ≥ 2`):**
For every `Δ ≥ 2`, `q ≥ 1`, and `F > 0`, `alphaCrit Δ q F` is the global maximum (`IsGreatest`)
of `treeGaugePhi Δ q F r = r / ((1 + q r)(1 + F r)^{Δ - 1})` over `r > 0`, attained at
`r = rStar Δ q F`. -/
theorem alphaCrit_isGreatest_treeGaugePhi {Δ q : ℕ} {F : ℝ}
    (hΔ : 2 ≤ Δ) (hq : 1 ≤ q) (hF : 0 < F) :
    rStar Δ q F > 0 ∧
      treeGaugePhi Δ q F (rStar Δ q F) = alphaCrit Δ q F ∧
      IsGreatest {y : ℝ | ∃ r : ℝ, 0 < r ∧ treeGaugePhi Δ q F r = y} (alphaCrit Δ q F) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hΔ2 : Δ = 2
  · subst hΔ2
    have hr_pos : 0 < rStar 2 q F := by unfold rStar; positivity
    obtain ⟨_, _, hid2_br, _⟩ := alphaCrit_low_degree_identities hq hF
    have hval : treeGaugePhi 2 q F (rStar 2 q F) = alphaCrit 2 q F := by
      dsimp only [treeGaugePhi, rStar]
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      have h1Fr : 0 < 1 + F * (1 / Real.sqrt ((q : ℝ) * F)) := by positivity
      apply mul_right_cancel₀ (ne_of_gt h1Fr)
      calc 1 / Real.sqrt ((q : ℝ) * F) /
            ((1 + (q : ℝ) * (1 / Real.sqrt ((q : ℝ) * F))) *
              (1 + F * (1 / Real.sqrt ((q : ℝ) * F)))) *
            (1 + F * (1 / Real.sqrt ((q : ℝ) * F)))
        _ = (1 / Real.sqrt ((q : ℝ) * F)) / (1 + (q : ℝ) * (1 / Real.sqrt ((q : ℝ) * F))) := by
            field_simp
        _ = alphaCrit 2 q F * (1 + F * (1 / Real.sqrt ((q : ℝ) * F))) := hid2_br.symm
    have hquad2 : ((1 : ℕ) : ℝ) * (q : ℝ) * F * rStar 2 q F ^ 2 +
        (((1 : ℕ) : ℝ) - 1) * F * rStar 2 q F = 1 := by
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero, one_mul]
      unfold rStar
      have hqF_pos : 0 < (q : ℝ) * F := mul_pos hq_pos hF
      have hsq : Real.sqrt ((q : ℝ) * F) ^ 2 = (q : ℝ) * F := Real.sq_sqrt (le_of_lt hqF_pos)
      field_simp
      linarith
    have hgreat := bernoulli_sos_isGreatest (by decide : 1 ≤ 1) hq_pos hF hr_pos hquad2
    refine ⟨hr_pos, hval, ?_⟩
    rw [← hval]
    simpa [treeGaugePhi] using hgreat
  · have hΔ3 : 3 ≤ Δ := by omega
    obtain ⟨hr_pos, hquad, _⟩ := rStar_pos_and_quad hΔ3 hq hF
    have hval : treeGaugePhi Δ q F (rStar Δ q F) = alphaCrit Δ q F := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hΔ3
      rfl
    have hm1 : 1 ≤ Δ - 1 := by omega
    have hcast1 : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hquad_m :
        ((Δ - 1 : ℕ) : ℝ) * (q : ℝ) * F * rStar Δ q F ^ 2 +
          (((Δ - 1 : ℕ) : ℝ) - 1) * F * rStar Δ q F = 1 := by
      rw [hcast1]
      linear_combination hquad
    have hgreat := bernoulli_sos_isGreatest hm1 hq_pos hF hr_pos hquad_m
    refine ⟨hr_pos, hval, ?_⟩
    rw [← hval]
    simpa [treeGaugePhi] using hgreat

/-- Since `scottSokalPhi Δ F r = treeGaugePhi (Δ + 1) 1 F r`, its global maximum (`IsGreatest`)
on `(0, ∞)` equals `alphaCrit (Δ + 1) 1 F`. -/
theorem scottSokal_isGreatest_eq_alphaCrit_succ {Δ : ℕ} {F : ℝ}
    (hΔ : 1 ≤ Δ) (hF : 0 < F) :
    IsGreatest {y : ℝ | ∃ r : ℝ, 0 < r ∧ scottSokalPhi Δ F r = y} (alphaCrit (Δ + 1) 1 F) := by
  have hΔ2 : 2 ≤ Δ + 1 := by omega
  obtain ⟨_, _, hgreat⟩ := alphaCrit_isGreatest_treeGaugePhi hΔ2 (le_rfl : 1 ≤ 1) hF
  simpa [scottSokalPhi, treeGaugePhi] using hgreat

/-- **Theorem 3(1) (Strict Dominance Over Scott–Sokal `q = 1` Soft-Core Bound for All `Δ ≥ 1, F > 0`):**
Scott–Sokal's Corollary 5.2 soft-core objective attains its global maximum `α_SS(Δ, F)` on `(0, ∞)`
and satisfies `α_SS(Δ, F) < α_c(Δ, 1, F)`. -/
theorem scott_sokal_soft_strict_lt {Δ : ℕ} {F : ℝ}
    (hΔ : 1 ≤ Δ) (hF : 0 < F) :
    ∃ α_ss : ℝ,
      IsGreatest {y : ℝ | ∃ r : ℝ, 0 < r ∧ scottSokalPhi Δ F r = y} α_ss ∧
      α_ss < alphaCrit Δ 1 F := by
  refine ⟨alphaCrit (Δ + 1) 1 F, scottSokal_isGreatest_eq_alphaCrit_succ hΔ hF, ?_⟩
  by_cases hΔ1 : Δ = 1
  · subst hΔ1
    unfold alphaCrit
    have hsF_pos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
    have hsF_sq : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF)
    rw [Nat.cast_one, one_mul, Real.sqrt_one]
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith
  · have hΔ2 : 2 ≤ Δ := by omega
    obtain ⟨hr_succ_pos, hval_succ, _⟩ :=
      alphaCrit_isGreatest_treeGaugePhi (by omega : 2 ≤ Δ + 1) (le_rfl : 1 ≤ 1) hF
    obtain ⟨_, _, hgreat_Δ⟩ := alphaCrit_isGreatest_treeGaugePhi hΔ2 (le_rfl : 1 ≤ 1) hF
    set μ := rStar (Δ + 1) 1 F
    have hstrict : treeGaugePhi (Δ + 1) 1 F μ < treeGaugePhi Δ 1 F μ := by
      unfold treeGaugePhi
      have hsub : Δ + 1 - 1 = (Δ - 1) + 1 := by omega
      rw [hsub, pow_succ]
      have hden1 : 0 < (1 + (1 : ℝ) * μ) * (1 + F * μ) ^ (Δ - 1) := by positivity
      have h1Fμ : 1 < 1 + F * μ := by have := mul_pos hF hr_succ_pos; linarith
      rw [Nat.cast_one]
      rw [← mul_assoc, div_lt_div_iff₀ (mul_pos hden1 (by linarith)) hden1]
      nlinarith [mul_pos hr_succ_pos hden1]
    have hle_max : treeGaugePhi Δ 1 F μ ≤ alphaCrit Δ 1 F :=
      hgreat_Δ.2 ⟨μ, hr_succ_pos, rfl⟩
    linarith [hval_succ, hstrict, hle_max]

/-! ### Private Helpers for BFPS Theorem 4 Scalar Objective (`bfpsPhi` at `F = 1`) -/

private lemma bfpsPhi_11_isLUB :
    IsLUB {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ bfpsPhi 1 1 μ = y} (alphaCrit 1 1 1) := by
  have hac : alphaCrit 1 1 1 = (1 / 2 : ℝ) := by
    unfold alphaCrit
    norm_num
  rw [hac]
  refine ⟨?_, ?_⟩
  · rintro y ⟨μ, hμ, rfl⟩
    unfold bfpsPhi
    rw [Nat.cast_one]
    have hden : μ + (1 + (1 - 1) * μ) * (1 + μ) ^ 1 = 1 + 2 * μ := by ring
    rw [hden, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · intro b hb
    by_contra! hlt
    set μ : ℝ := 1 / (1 - 2 * b)
    have h12b : 0 < 1 - 2 * b := by linarith
    have h32b : 0 < 3 - 2 * b := by linarith
    have hμ_pos : 0 < μ := div_pos one_pos h12b
    have hmem : bfpsPhi 1 1 μ ≤ b := hb ⟨μ, hμ_pos, rfl⟩
    have hval : bfpsPhi 1 1 μ = 1 / (3 - 2 * b) := by
      unfold bfpsPhi
      rw [Nat.cast_one]
      dsimp [μ]
      field_simp
      ring
    rw [hval] at hmem
    rw [div_le_iff₀ h32b] at hmem
    have h1b : 0 < 1 - b := by linarith
    have hprod : 0 < (1 - b) * (1 - 2 * b) := mul_pos h1b h12b
    nlinarith

private lemma bfpsPhi_denom_bounds {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hq : 1 ≤ q)
    (hgt : 2 ≤ Δ ∨ 2 ≤ q) {μ : ℝ} (hμ : 0 < μ) :
    let D := μ + (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ
    1 < D ∧ μ ^ 2 < D := by
  dsimp only
  have hqm1_nn : 0 ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have h1μ_gt1 : 1 < 1 + μ := by linarith
  have hpow_ge1 : 1 ≤ (1 + μ) ^ Δ := one_le_pow₀ (by linarith)
  have hprod_ge1 : 1 ≤ (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ := by
    have : 1 ≤ 1 + ((q : ℝ) - 1) * μ := by nlinarith
    exact one_le_mul_of_one_le_of_one_le this hpow_ge1
  refine ⟨by linarith, ?_⟩
  rcases hgt with hΔ2 | hq2
  · have hpow_ge_sq : (1 + μ) ^ 2 ≤ (1 + μ) ^ Δ :=
      pow_le_pow_right₀ (by linarith) hΔ2
    have h1q_ge1 : 1 ≤ 1 + ((q : ℝ) - 1) * μ := by nlinarith
    have hmul : (1 + μ) ^ 2 ≤ (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ := by
      calc (1 + μ) ^ 2 = 1 * (1 + μ) ^ 2 := (one_mul _).symm
        _ ≤ (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ :=
            mul_le_mul h1q_ge1 hpow_ge_sq (by positivity) (by positivity)
    nlinarith
  · have hqm1_ge1 : 1 ≤ (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      linarith
    have hpow_ge : 1 + μ ≤ (1 + μ) ^ Δ := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 1 + μ) hΔ
    have h1q_ge : 1 + μ ≤ 1 + ((q : ℝ) - 1) * μ := by nlinarith
    have hmul : (1 + μ) ^ 2 ≤ (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ := by
      calc (1 + μ) ^ 2 = (1 + μ) * (1 + μ) := sq (1 + μ)
        _ ≤ (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ :=
            mul_le_mul h1q_ge hpow_ge (by positivity) (by positivity)
    nlinarith

private lemma bfpsPhi_exists_isGreatest {Δ q : ℕ}
    (hΔ : 1 ≤ Δ) (hq : 1 ≤ q) (hgt : 2 ≤ Δ ∨ 2 ≤ q) :
    ∃ μs : ℝ, 0 < μs ∧
      IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ bfpsPhi Δ q μ = y} (bfpsPhi Δ q μs) := by
  set y1 : ℝ := bfpsPhi Δ q 1
  obtain ⟨hD1_gt1, _⟩ := bfpsPhi_denom_bounds hΔ hq hgt one_pos
  have hy1_pos : 0 < y1 := by
    dsimp [y1, bfpsPhi]
    exact div_pos one_pos (lt_trans zero_lt_one hD1_gt1)
  have hy1_lt1 : y1 < 1 := by
    dsimp [y1, bfpsPhi]
    rw [div_lt_one (lt_trans zero_lt_one hD1_gt1)]
    exact hD1_gt1
  set a : ℝ := y1
  set b : ℝ := 1 / y1
  have h1_mem : (1 : ℝ) ∈ Set.Icc a b := by
    refine ⟨le_of_lt hy1_lt1, ?_⟩
    dsimp [b]
    rw [le_div_iff₀ hy1_pos]
    linarith
  have hcont_den : Continuous (fun μ : ℝ => μ + (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ) :=
    continuous_id.add
      ((continuous_const.add (continuous_const.mul continuous_id)).mul
        ((continuous_const.add continuous_id).pow Δ))
  have hcont : ContinuousOn (bfpsPhi Δ q) (Set.Icc a b) := by
    refine continuousOn_id.div hcont_den.continuousOn (fun μ hμ => ?_)
    have hμ_pos : 0 < μ := lt_of_lt_of_le hy1_pos hμ.1
    exact ne_of_gt (lt_trans zero_lt_one (bfpsPhi_denom_bounds hΔ hq hgt hμ_pos).1)
  obtain ⟨μs, hμs_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, h1_mem⟩ hcont
  have hμs_pos : 0 < μs := lt_of_lt_of_le hy1_pos hμs_mem.1
  have hy1_le_max : y1 ≤ bfpsPhi Δ q μs := hmax h1_mem
  refine ⟨μs, hμs_pos, ⟨μs, hμs_pos, rfl⟩, ?_⟩
  rintro y ⟨μ, hμ, rfl⟩
  by_cases h_in : μ ∈ Set.Icc a b
  · exact hmax h_in
  · simp only [Set.mem_Icc, not_and_or, not_le] at h_in
    obtain ⟨hD_gt1, hD_gt_sq⟩ := bfpsPhi_denom_bounds hΔ hq hgt hμ
    have hD_pos : 0 < μ + (1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ := lt_trans zero_lt_one hD_gt1
    rcases h_in with hlt_a | hgt_b
    · have hle_μ : bfpsPhi Δ q μ ≤ μ := by
        unfold bfpsPhi
        rw [div_le_iff₀ hD_pos]
        nlinarith
      linarith
    · have hle_inv : bfpsPhi Δ q μ ≤ 1 / μ := by
        unfold bfpsPhi
        rw [div_le_div_iff₀ hD_pos hμ]
        nlinarith
      have hinv_le : 1 / μ ≤ y1 := by
        have hb_pos : 0 < b := div_pos one_pos hy1_pos
        rw [div_le_iff₀ hμ]
        have : 1 < μ * y1 := by
          dsimp [b] at hgt_b
          rwa [div_lt_iff₀ hy1_pos] at hgt_b
        linarith
      linarith

private lemma bfpsPhi_lt_alphaCrit_deg1 {q : ℕ} (hq2 : 2 ≤ q) {μ : ℝ} (hμ : 0 < μ) :
    bfpsPhi 1 q μ < alphaCrit 1 q 1 := by
  unfold bfpsPhi alphaCrit
  rw [pow_one, mul_one]
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  set sq : ℝ := Real.sqrt (q : ℝ)
  set sqm1 : ℝ := Real.sqrt ((q : ℝ) - 1)
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr (by linarith)
  have hsqm1_pos : 0 < sqm1 := Real.sqrt_pos.mpr (by linarith)
  have hsq_sq : sq ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
  have hsqm1_sq : sqm1 ^ 2 = (q : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hlt_rad : sq < 1 + 2 * sqm1 := by
    by_contra! hle
    have hprod : 0 ≤ (sq - (1 + 2 * sqm1)) * (sq + (1 + 2 * sqm1)) :=
      mul_nonneg (sub_nonneg.mpr hle) (by positivity)
    nlinarith
  have hden1 : 0 < μ + (1 + ((q : ℝ) - 1) * μ) * (1 + μ) := by
    have : 0 ≤ ((q : ℝ) - 1) * μ := by nlinarith
    positivity
  have hden2 : 0 < (q : ℝ) + sq := by positivity
  rw [div_lt_div_iff₀ hden1 hden2, one_mul]
  have hgap :
      μ + (1 + ((q : ℝ) - 1) * μ) * (1 + μ) - ((q : ℝ) + sq) * μ =
        (1 - sqm1 * μ) ^ 2 + (1 + 2 * sqm1 - sq) * μ +
          (((q : ℝ) - 1) - sqm1 ^ 2) * μ ^ 2 := by
    ring
  rw [hsqm1_sq, sub_self, zero_mul, add_zero] at hgap
  nlinarith [sq_nonneg (1 - sqm1 * μ), mul_pos (sub_pos.mpr hlt_rad) hμ]

private lemma bfpsPhi_lt_alphaCrit_deg_ge2 {Δ q : ℕ} (hΔ2 : 2 ≤ Δ) (hq : 1 ≤ q)
    {μ : ℝ} (hμ : 0 < μ) :
    bfpsPhi Δ q μ < alphaCrit Δ q 1 := by
  obtain ⟨_, _, hgreat_Δ⟩ := alphaCrit_isGreatest_treeGaugePhi hΔ2 hq zero_lt_one
  have hle_max : treeGaugePhi Δ q 1 μ ≤ alphaCrit Δ q 1 := hgreat_Δ.2 ⟨μ, hμ, rfl⟩
  refine lt_of_lt_of_le ?_ hle_max
  unfold bfpsPhi treeGaugePhi
  rw [one_mul]
  have hsub : Δ = (Δ - 1) + 1 := by omega
  have hpow_split : (1 + μ) ^ Δ = (1 + μ) * (1 + μ) ^ (Δ - 1) := by
    conv_lhs => rw [hsub]
    rw [pow_succ']
  rw [hpow_split]
  have hqm1_nn : 0 ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hpow_pos : 0 < (1 + μ) ^ (Δ - 1) := by positivity
  have hden_bfps : 0 < μ + (1 + ((q : ℝ) - 1) * μ) * ((1 + μ) * (1 + μ) ^ (Δ - 1)) := by
    have : 0 ≤ ((q : ℝ) - 1) * μ := mul_nonneg hqm1_nn (le_of_lt hμ)
    positivity
  have hden_our : 0 < (1 + (q : ℝ) * μ) * (1 + μ) ^ (Δ - 1) := by positivity
  rw [div_lt_div_iff₀ hden_bfps hden_our]
  have hgap :
      μ + (1 + ((q : ℝ) - 1) * μ) * ((1 + μ) * (1 + μ) ^ (Δ - 1)) -
          (1 + (q : ℝ) * μ) * (1 + μ) ^ (Δ - 1) =
        μ + ((q : ℝ) - 1) * μ ^ 2 * (1 + μ) ^ (Δ - 1) := by
    ring
  have hextra_nn : 0 ≤ ((q : ℝ) - 1) * μ ^ 2 * (1 + μ) ^ (Δ - 1) := by positivity
  nlinarith [hgap, hextra_nn]

/-- **Theorem 3(2a) (BFPS Scalar Objective `bfpsPhi` at `F = 1`):**
At `(Δ, q) = (1, 1)` (`K_2`), `sup_{μ > 0} bfpsPhi 1 1 μ = α_c(1, 1, 1) = 1/2` (`IsLUB`), while
for every `Δ ≥ 1, q ≥ 1` with `2 ≤ Δ ∨ 2 ≤ q`, `bfpsPhi Δ q` attains a global maximum `α_bfps`
(`IsGreatest`) on `(0, ∞)` satisfying `α_bfps < α_c(Δ, q, 1)`. -/
theorem bfps_strict_lt {Δ q : ℕ}
    (hΔ : 1 ≤ Δ) (hq : 1 ≤ q) (hgt : 2 ≤ Δ ∨ 2 ≤ q) :
    IsLUB {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ bfpsPhi 1 1 μ = y} (alphaCrit 1 1 1) ∧
      ∃ α_bfps : ℝ,
        IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ bfpsPhi Δ q μ = y} α_bfps ∧
        α_bfps < alphaCrit Δ q 1 := by
  refine ⟨bfpsPhi_11_isLUB, ?_⟩
  obtain ⟨μs, hμs_pos, hgreat⟩ := bfpsPhi_exists_isGreatest hΔ hq hgt
  refine ⟨bfpsPhi Δ q μs, hgreat, ?_⟩
  by_cases hΔ2 : 2 ≤ Δ
  · exact bfpsPhi_lt_alphaCrit_deg_ge2 hΔ2 hq hμs_pos
  · have hΔ1 : Δ = 1 := by omega
    have hq2 : 2 ≤ q := hgt.resolve_left hΔ2
    subst hΔ1
    exact bfpsPhi_lt_alphaCrit_deg1 hq2 hμs_pos

/-! ### Private Helpers for Temmel Eq. (21) Scalar Objective (`temmelPhi` at `F = 1`) -/

private lemma pure_bernoulli_pow_isGreatest {m : ℕ} (hm : 1 ≤ m) :
    let μs : ℝ := 1 / (m : ℝ)
    0 < μs ∧
      IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ μ / (1 + μ) ^ (m + 1) = y}
        (μs / (1 + μs) ^ (m + 1)) := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set μs : ℝ := 1 / (m : ℝ)
  have hμs_pos : 0 < μs := div_pos one_pos hm_pos
  refine ⟨hμs_pos, ⟨μs, hμs_pos, rfl⟩, ?_⟩
  rintro y ⟨μ, hμ, rfl⟩
  have h1μ : 0 < 1 + μ := by linarith
  have h1μs : 0 < 1 + μs := by linarith
  rw [div_le_div_iff₀ (pow_pos h1μ _) (pow_pos h1μs _)]
  set x : ℝ := (μ - μs) / (1 + μs)
  have hx_ge : -2 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ h1μs]
    linarith
  have hbern : 1 + ((m + 1 : ℕ) : ℝ) * x ≤ (1 + x) ^ (m + 1) :=
    one_add_mul_le_pow hx_ge (m + 1)
  have h1x : 1 + x = (1 + μ) / (1 + μs) := by
    dsimp [x]
    field_simp
    ring
  have hlhs : 1 + ((m + 1 : ℕ) : ℝ) * x = μ / μs := by
    dsimp [x, μs]
    push_cast
    field_simp
    ring
  rw [h1x, div_pow, hlhs] at hbern
  have hmul := mul_le_mul_of_nonneg_right hbern (mul_nonneg (le_of_lt hμs_pos) (pow_nonneg (le_of_lt h1μs) (m + 1)))
  have h1 : (μ / μs) * (μs * (1 + μs) ^ (m + 1)) = μ * (1 + μs) ^ (m + 1) := by
    field_simp
  have h2 : ((1 + μ) ^ (m + 1) / (1 + μs) ^ (m + 1)) * (μs * (1 + μs) ^ (m + 1)) =
      μs * (1 + μ) ^ (m + 1) := by
    field_simp
  linarith

private lemma temmelPhi_23_isGreatest :
    IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi 2 3 μ = y} (27 / 256 : ℝ) := by
  obtain ⟨_, hgreat⟩ := pure_bernoulli_pow_isGreatest (by decide : 1 ≤ 3)
  have hset : {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi 2 3 μ = y} =
      {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ μ / (1 + μ) ^ 4 = y} := by
    ext y
    refine ⟨?_, ?_⟩ <;> rintro ⟨μ, hμ, rfl⟩ <;> refine ⟨μ, hμ, ?_⟩ <;>
      { unfold temmelPhi; norm_num; ring }
  have hval : (1 / (3 : ℝ)) / (1 + 1 / (3 : ℝ)) ^ 4 = (27 / 256 : ℝ) := by norm_num
  rw [hset, ← hval]
  simpa using hgreat

private lemma temmelPhi_q2_strict_lt {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ α_tem : ℝ,
      IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi Δ 2 μ = y} α_tem ∧
      α_tem < alphaCrit Δ 2 1 := by
  obtain ⟨hμs_pos, hgreat_pow⟩ := pure_bernoulli_pow_isGreatest hΔ
  set μs : ℝ := 1 / (Δ : ℝ)
  have htem_eq : ∀ μ : ℝ, temmelPhi Δ 2 μ = μ / (1 + μ) ^ (Δ + 1) := by
    intro μ
    unfold temmelPhi
    norm_num
    rw [pow_succ']
  refine ⟨temmelPhi Δ 2 μs, ?_, ?_⟩
  · simpa [htem_eq] using hgreat_pow
  · rw [htem_eq μs]
    by_cases hΔ1 : Δ = 1
    · subst hΔ1
      have hμs1 : μs = 1 := by dsimp [μs]; norm_num
      rw [hμs1]
      have hlhs : (1 : ℝ) / (1 + 1) ^ (1 + 1) = 1 / 4 := by norm_num
      rw [hlhs]
      unfold alphaCrit
      rw [Nat.cast_ofNat, mul_one]
      have hs2_lt2 : Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · have hΔ2 : 2 ≤ Δ := by omega
      obtain ⟨_, _, hgreat_Δ⟩ :=
        alphaCrit_isGreatest_treeGaugePhi hΔ2 (by decide : 1 ≤ 2) zero_lt_one
      have hle_max : treeGaugePhi Δ 2 1 μs ≤ alphaCrit Δ 2 1 := hgreat_Δ.2 ⟨μs, hμs_pos, rfl⟩
      refine lt_of_lt_of_le ?_ hle_max
      unfold treeGaugePhi
      rw [Nat.cast_ofNat, one_mul]
      have hsplit : (1 + μs) ^ (Δ + 1) = (1 + μs) ^ 2 * (1 + μs) ^ (Δ - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hsplit]
      have hpow_pos : 0 < (1 + μs) ^ (Δ - 1) := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff :
          μs * ((1 + μs) ^ 2 * (1 + μs) ^ (Δ - 1)) -
              μs * ((1 + 2 * μs) * (1 + μs) ^ (Δ - 1)) =
            μs ^ 3 * (1 + μs) ^ (Δ - 1) := by
        ring
      have hpos : 0 < μs ^ 3 * (1 + μs) ^ (Δ - 1) := by positivity
      linarith

private lemma temmelPhi_q_ge3_strict_lt {Δ q : ℕ} (hΔ : 1 ≤ Δ) (hq3 : 3 ≤ q) :
    ∃ α_tem : ℝ,
      IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi Δ q μ = y} α_tem ∧
      α_tem < alphaCrit Δ q 1 := by
  have hqm2 : 1 ≤ q - 2 := by omega
  have hqm2_cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have htem_eq_tg : ∀ μ : ℝ, temmelPhi Δ q μ = treeGaugePhi (Δ + 2) (q - 2) 1 μ := by
    intro μ
    unfold temmelPhi treeGaugePhi
    rw [hqm2_cast, one_mul, show Δ + 2 - 1 = Δ + 1 from rfl, pow_succ']
    ring
  obtain ⟨hμ_pos, hval_tem, hgreat_tg⟩ :=
    alphaCrit_isGreatest_treeGaugePhi (by omega : 2 ≤ Δ + 2) hqm2 zero_lt_one
  refine ⟨alphaCrit (Δ + 2) (q - 2) 1, ?_, ?_⟩
  · simpa [htem_eq_tg] using hgreat_tg
  · set μ := rStar (Δ + 2) (q - 2) 1
    rw [← hval_tem, ← htem_eq_tg μ]
    have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    by_cases hΔ1 : Δ = 1
    · subst hΔ1
      unfold temmelPhi alphaCrit
      rw [pow_one, mul_one]
      set sq : ℝ := Real.sqrt (q : ℝ)
      set s2q : ℝ := Real.sqrt (2 * (q : ℝ) - 3)
      have hsq_pos : 0 < sq := Real.sqrt_pos.mpr (by linarith)
      have hs2q_pos : 0 < s2q := Real.sqrt_pos.mpr (by linarith)
      have hsq_sq : sq ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
      have hs2q_sq : s2q ^ 2 = 2 * (q : ℝ) - 3 := Real.sq_sqrt (by linarith)
      have hlt_rad : sq < 2 * s2q := by
        by_contra! hle
        have hprod : 0 ≤ (sq - 2 * s2q) * (sq + 2 * s2q) :=
          mul_nonneg (sub_nonneg.mpr hle) (by positivity)
        nlinarith
      have hden_tem : 0 < (1 + μ) * (1 + ((q : ℝ) - 2) * μ) * (1 + μ) := by
        have : 0 ≤ ((q : ℝ) - 2) * μ := by nlinarith
        positivity
      rw [div_lt_div_iff₀ hden_tem (by positivity), one_mul]
      have hgap :
          (1 + μ) * (1 + ((q : ℝ) - 2) * μ) * (1 + μ) - ((q : ℝ) + sq) * μ =
            (1 - s2q * μ) ^ 2 + (2 * s2q - sq) * μ + ((q : ℝ) - 2) * μ ^ 3 +
              ((2 * (q : ℝ) - 3) - s2q ^ 2) * μ ^ 2 := by
        ring
      rw [hs2q_sq, sub_self, zero_mul, add_zero] at hgap
      have hcub_pos : 0 < ((q : ℝ) - 2) * μ ^ 3 := by
        have : 0 < (q : ℝ) - 2 := by linarith
        positivity
      nlinarith [sq_nonneg (1 - s2q * μ), mul_pos (sub_pos.mpr hlt_rad) hμ_pos, hcub_pos]
    · have hΔ2 : 2 ≤ Δ := by omega
      obtain ⟨_, _, hgreat_Δ⟩ :=
        alphaCrit_isGreatest_treeGaugePhi hΔ2 (by omega : 1 ≤ q) zero_lt_one
      have hle_max : treeGaugePhi Δ q 1 μ ≤ alphaCrit Δ q 1 := hgreat_Δ.2 ⟨μ, hμ_pos, rfl⟩
      refine lt_of_lt_of_le ?_ hle_max
      unfold temmelPhi treeGaugePhi
      rw [one_mul]
      have hsplit : (1 + μ) ^ Δ = (1 + μ) * (1 + μ) ^ (Δ - 1) := by
        conv_lhs => rw [show Δ = (Δ - 1) + 1 by omega]
        rw [pow_succ']
      rw [hsplit]
      have hpow_pos : 0 < (1 + μ) ^ (Δ - 1) := by positivity
      have hden_tem : 0 < (1 + μ) * (1 + ((q : ℝ) - 2) * μ) * ((1 + μ) * (1 + μ) ^ (Δ - 1)) := by
        have : 0 ≤ ((q : ℝ) - 2) * μ := by nlinarith
        positivity
      have hden_our : 0 < (1 + (q : ℝ) * μ) * (1 + μ) ^ (Δ - 1) := by positivity
      rw [div_lt_div_iff₀ hden_tem hden_our]
      have hgap :
          (1 + μ) * (1 + ((q : ℝ) - 2) * μ) * (1 + μ) - (1 + (q : ℝ) * μ) =
            (2 * (q : ℝ) - 3) * μ ^ 2 + ((q : ℝ) - 2) * μ ^ 3 := by
        ring
      have hgap_pos : 0 < (2 * (q : ℝ) - 3) * μ ^ 2 + ((q : ℝ) - 2) * μ ^ 3 := by
        have h1 : 0 < 2 * (q : ℝ) - 3 := by linarith
        have h2 : 0 < (q : ℝ) - 2 := by linarith
        positivity
      nlinarith [mul_pos hμ_pos hpow_pos, hgap, hgap_pos]

/-- **Theorem 3(2b) (Temmel Scalar Objective `temmelPhi` at `F = 1` for `Δ ≥ 1, q ≥ 2`):**
At `(Δ, q) = (2, 3)` (arising from `G □ K_3` over a triangle-free degree-2 base graph `G`),
`temmelPhi 2 3` attains global maximum `27 / 256` on `(0, ∞)`, and for every `Δ ≥ 1` and `q ≥ 2`,
`temmelPhi Δ q` attains a global maximum `α_tem` (`IsGreatest`) on `(0, ∞)` satisfying
`α_tem < α_c(Δ, q, 1)`. -/
theorem temmel_scub_strict_lt {Δ q : ℕ}
    (hΔ : 1 ≤ Δ) (hq : 2 ≤ q) :
    IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi 2 3 μ = y} (27 / 256 : ℝ) ∧
      ∃ α_tem : ℝ,
        IsGreatest {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ temmelPhi Δ q μ = y} α_tem ∧
        α_tem < alphaCrit Δ q 1 := by
  refine ⟨temmelPhi_23_isGreatest, ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    exact temmelPhi_q2_strict_lt hΔ
  · exact temmelPhi_q_ge3_strict_lt hΔ (by omega : 3 ≤ q)

/-- **Theorem 3(2c) (Shifted-Species Strict Dominance at `F = 1` for All `Δ ≥ 1, q ≥ 2`):**
The neutral shifted-species scalar objective `μ ↦ μ / ((1 + (q - 1) μ)(1 + μ)^Δ)` attains its global
maximum `α_c(Δ + 1, q - 1, 1)` on `(0, ∞)` and satisfies `α_c(Δ + 1, q - 1, 1) < α_c(Δ, q, 1)` for
every `Δ ≥ 1` and `q ≥ 2` (with `Δ = 1` proved explicitly and separately from `Δ ≥ 2`). -/
theorem shifted_species_strict_lt {Δ q : ℕ}
    (hΔ : 1 ≤ Δ) (hq : 2 ≤ q) :
    IsGreatest
        {y : ℝ | ∃ μ : ℝ, 0 < μ ∧ μ / ((1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ) = y}
        (alphaCrit (Δ + 1) (q - 1) 1) ∧
      alphaCrit (Δ + 1) (q - 1) 1 < alphaCrit Δ q 1 := by
  have hqm1 : 1 ≤ q - 1 := by omega
  have hqm1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hobj_eq : ∀ μ : ℝ,
      μ / ((1 + ((q : ℝ) - 1) * μ) * (1 + μ) ^ Δ) = treeGaugePhi (Δ + 1) (q - 1) 1 μ := by
    intro μ
    unfold treeGaugePhi
    rw [hqm1_cast, one_mul, show Δ + 1 - 1 = Δ from rfl]
  obtain ⟨hμ_pos, hval_shift, hgreat_shift⟩ :=
    alphaCrit_isGreatest_treeGaugePhi (by omega : 2 ≤ Δ + 1) hqm1 zero_lt_one
  refine ⟨by simpa [hobj_eq] using hgreat_shift, ?_⟩
  by_cases hΔ1 : Δ = 1
  · -- Case `Δ = 1`: `1 / (√(q - 1) + 1)^2 < 1 / (q + √q)` since `2 √(q - 1) > √q` for `q ≥ 2`.
    subst hΔ1
    unfold alphaCrit
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [hqm1_cast, Real.sqrt_one]
    simp only [mul_one]
    set sq : ℝ := Real.sqrt (q : ℝ)
    set sqm1 : ℝ := Real.sqrt ((q : ℝ) - 1)
    have hsq_pos : 0 < sq := Real.sqrt_pos.mpr (by linarith)
    have hsqm1_pos : 0 < sqm1 := Real.sqrt_pos.mpr (by linarith)
    have hsq_sq : sq ^ 2 = (q : ℝ) := Real.sq_sqrt (by linarith)
    have hsqm1_sq : sqm1 ^ 2 = (q : ℝ) - 1 := Real.sq_sqrt (by linarith)
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    have hlt_sq : sq < 2 * sqm1 := by
      by_contra! hle
      have hprod : 0 ≤ (sq - 2 * sqm1) * (sq + 2 * sqm1) :=
        mul_nonneg (sub_nonneg.mpr hle) (by positivity)
      nlinarith
    nlinarith
  · -- Case `Δ ≥ 2`: compare `(1 + μ)(1 + (q - 1) μ) - (1 + q μ) = (q - 1) μ^2 > 0` at the maximizer `μ`.
    have hΔ2 : 2 ≤ Δ := by omega
    obtain ⟨_, _, hgreat_Δ⟩ :=
      alphaCrit_isGreatest_treeGaugePhi hΔ2 (by omega : 1 ≤ q) zero_lt_one
    set μ := rStar (Δ + 1) (q - 1) 1
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hstrict : treeGaugePhi (Δ + 1) (q - 1) 1 μ < treeGaugePhi Δ q 1 μ := by
      unfold treeGaugePhi
      rw [hqm1_cast, one_mul]
      have hsub : Δ + 1 - 1 = (Δ - 1) + 1 := by omega
      rw [hsub, pow_succ]
      have hpow_pos : 0 < (1 + μ) ^ (Δ - 1) := by positivity
      have hden_shift : 0 < (1 + ((q : ℝ) - 1) * μ) * ((1 + μ) ^ (Δ - 1) * (1 + μ)) := by
        have : 0 ≤ ((q : ℝ) - 1) * μ := by nlinarith
        positivity
      have hden_our : 0 < (1 + (q : ℝ) * μ) * (1 + μ) ^ (Δ - 1) := by positivity
      rw [div_lt_div_iff₀ hden_shift hden_our]
      have hgap : (1 + μ) * (1 + ((q : ℝ) - 1) * μ) - (1 + (q : ℝ) * μ) =
          ((q : ℝ) - 1) * μ ^ 2 := by ring
      have hgap_pos : 0 < ((q : ℝ) - 1) * μ ^ 2 := by
        have : 0 < (q : ℝ) - 1 := by linarith
        positivity
      nlinarith [mul_pos hμ_pos hpow_pos, hgap, hgap_pos]
    have hle_max : treeGaugePhi Δ q 1 μ ≤ alphaCrit Δ q 1 :=
      hgreat_Δ.2 ⟨μ, hμ_pos, rfl⟩
    linarith [hval_shift, hstrict, hle_max]

end MultiSpeciesLatticeGas
