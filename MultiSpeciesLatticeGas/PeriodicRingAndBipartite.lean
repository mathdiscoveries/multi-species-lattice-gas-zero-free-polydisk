/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MultiSpeciesLatticeGas.PriorBoundDominance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorems 5 & 6: Periodic-Ring Transfer-Matrix Pinching & Bipartite Sublattice Bidisks

Formalizes:
- **Theorem 5(a)** (`ring_grandPartition_transfer_trace`): `(q + 1) × (q + 1)` transfer-matrix
  trace identity `Ξ_{C_n}(z; w_0, w_1) = tr(M^n) = μ_+^n + μ_-^n + (q - 1)(w_0 - w_1)^n z^n`
  on `SimpleGraph.cycleGraph n` (`n ≥ 3`);
- **Theorem 5(b)** (`ring_disorder_variety_exact_zero`): exact real negative zeros on the disorder
  variety `w_0 = w_1 = w ∈ [0, 1)`;
- **Theorem 5(c) & 5(c')** (`ring_real_zero_sandwich` and `ring_real_zero_sandwich_unconditional`):
  spin-anisotropy subdominance `|w_0 - w_1| ≤ F` for `q ≥ 2` (at `q = 1` the `(q - 1)`-fold spin
  sector `(q - 1)(w_0 - w_1)^n z^n` vanishes identically, so no `|w_0 - w_1| ≤ F` bound is needed
  or asserted) and conditional/unconditional non-asymptotic `O(1 / n^2)` Lee–Yang–Fisher real-zero
  pinching on even rings `C_n` (`n ≥ 4`);
- **Theorem 6(a)** (`bipartite_bidisk_zero_free`): sublattice-asymmetric bipartite closed bidisk;
- **Theorem 6(b)** (`bipartite_asymmetric_strict_enhancement`,
  `bipartite_lieb_dice_heavyhex_certificates`, and `bipartite_lieb_dice_heavyhex_zero_free`):
  general strict enhancement whenever `Δ_A > Δ_B ≥ 1`, concrete rational enhancement certificates,
  and the quantified finite-graph zero-free bidisk corollary for `CuO_2` Lieb `(4, 2)` (`q = 3`
  and `q = 2`), Dice `(6, 3)`, and Heavy-Hex `(3, 2)` at `F = 1`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MultiSpeciesLatticeGas

/-! ## Section 1: Theorem 5 — Periodic Ring `C_n` Transfer Matrix & `O(1/n^2)` Zero Pinching -/

/-- Matrix power trace expansion over cyclic state configurations `σ : Fin (d + 1) → α`. -/
theorem matrix_pow_trace_eq_sum_cyclic {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (d : ℕ) :
    (M ^ (d + 1)).trace =
      ∑ σ : Fin (d + 1) → α, ∏ i : Fin (d + 1), M (σ i) (σ (i + 1)) := by
  let m : α → α → ℂ := fun a b => M a b
  have hM_m : ∀ a b : α, M a b = m a b := fun _ _ => rfl
  -- Prove for general off-diagonal endpoint `(M ^ (d + 1)) s t` by induction on `d`.
  have hpow : ∀ (k : ℕ) (s t : α),
      (M ^ (k + 1)) s t =
        ∑ f : Fin k → α,
          (∏ j : Fin k, m (if h0 : j.val = 0 then s else f ⟨j.val - 1, by omega⟩) (f j)) *
            m (if hk : k = 0 then s else f ⟨k - 1, by omega⟩) t := by
    intro k
    induction k with
    | zero =>
      intro s t
      simp [pow_one, m]
    | succ k ih =>
      intro s t
      rw [pow_succ, Matrix.mul_apply]
      simp_rw [ih s, hM_m]
      -- Swap sum: `∑ u, (∑ f, ...) * m u t = ∑ f, ∑ u, ... * m u t`.
      have hmul_in :
          (∑ u : α,
            (∑ x : Fin k → α,
              (∏ j : Fin k, m (if h0 : j.val = 0 then s else x ⟨j.val - 1, by omega⟩) (x j)) *
                m (if hk : k = 0 then s else x ⟨k - 1, by omega⟩) u) * m u t) =
          ∑ x : Fin k → α, ∑ u : α,
            (∏ j : Fin k, m (if h0 : j.val = 0 then s else x ⟨j.val - 1, by omega⟩) (x j)) *
              m (if hk : k = 0 then s else x ⟨k - 1, by omega⟩) u * m u t := by
        calc (∑ u : α,
              (∑ x : Fin k → α,
                (∏ j : Fin k, m (if h0 : j.val = 0 then s else x ⟨j.val - 1, by omega⟩) (x j)) *
                  m (if hk : k = 0 then s else x ⟨k - 1, by omega⟩) u) * m u t)
          _ = ∑ u : α, ∑ x : Fin k → α,
                (∏ j : Fin k, m (if h0 : j.val = 0 then s else x ⟨j.val - 1, by omega⟩) (x j)) *
                  m (if hk : k = 0 then s else x ⟨k - 1, by omega⟩) u * m u t :=
              Finset.sum_congr rfl (fun u _ => Finset.sum_mul _ _ _)
          _ = ∑ x : Fin k → α, ∑ u : α,
                (∏ j : Fin k, m (if h0 : j.val = 0 then s else x ⟨j.val - 1, by omega⟩) (x j)) *
                  m (if hk : k = 0 then s else x ⟨k - 1, by omega⟩) u * m u t :=
              Finset.sum_comm
      rw [hmul_in]
      let snocEquiv : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) :=
        { toFun := fun p j => if hj : j.val < k then p.1 ⟨j.val, hj⟩ else p.2
          invFun := fun g => (fun j => g ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, g ⟨k, Nat.lt_succ_self k⟩)
          left_inv := by
            rintro ⟨f, u⟩
            ext j
            · simp [j.isLt]
            · simp
          right_inv := by
            intro g
            funext j
            by_cases hj : j.val < k
            · simp [hj]
            · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.isLt; omega)
              subst hjeq
              simp }
      have hsum_snoc :
          (∑ f : Fin k → α, ∑ u : α,
            (∏ j : Fin k, m (if h0 : j.val = 0 then s else f ⟨j.val - 1, by omega⟩) (f j)) *
              m (if hk : k = 0 then s else f ⟨k - 1, by omega⟩) u * m u t) =
          ∑ p : (Fin k → α) × α,
            (∏ j : Fin k, m (if h0 : j.val = 0 then s else p.1 ⟨j.val - 1, by omega⟩) (p.1 j)) *
              m (if hk : k = 0 then s else p.1 ⟨k - 1, by omega⟩) p.2 * m p.2 t :=
        (Fintype.sum_prod_type' _).symm
      rw [hsum_snoc, ← Equiv.sum_comp snocEquiv]
      refine Finset.sum_congr rfl (fun ⟨f, u⟩ _ => ?_)
      rw [Fin.prod_univ_castSucc]
      dsimp [snocEquiv]
      have hk_nlt : ¬ k < k := Nat.lt_irrefl k
      have hk1_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hk_nlt, ↓reduceDIte]
      congr 1
      congr 1
      · refine Finset.prod_congr rfl (fun j _ => ?_)
        have hj_lt : j.val < k := j.isLt
        have hj1_lt : j.val - 1 < k := by omega
        have hk_pos : 0 < k := by omega
        by_cases hj0 : j.val = 0
        · have hj_eq0 : j = ⟨0, hk_pos⟩ := Fin.ext hj0
          subst hj_eq0
          simp [hk_pos]
        · simp [hj0, hj_lt, hj1_lt]
      · by_cases hk0 : k = 0
        · simp [hk0]
        · have hk1_lt : k - 1 < k := by omega
          simp [hk0, hk1_lt]
  -- Sum the diagonal `(s, s)` over `s : α` and biject `(s, f) : α × (Fin d → α)` with `σ : Fin (d + 1) → α`.
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [hpow d, hM_m]
  let consEquiv : (α × (Fin d → α)) ≃ (Fin (d + 1) → α) :=
    { toFun := fun p i => if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      invFun := fun σ => (σ 0, fun j => σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      left_inv := by
        rintro ⟨s, f⟩
        ext
        · simp
        · simp
      right_inv := by
        intro σ
        funext i
        by_cases hi : i.val = 0
        · have hi0 : i = 0 := Fin.ext hi
          subst hi0
          simp
        · have hieq : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (d + 1)) = i :=
            Fin.ext (by dsimp; have := i.isLt; omega)
          simp [hi, hieq] }
  have hsum_cons :
      (∑ x : α, ∑ f : Fin d → α,
        (∏ j : Fin d, m (if h0 : j.val = 0 then x else f ⟨j.val - 1, by omega⟩) (f j)) *
          m (if hk : d = 0 then x else f ⟨d - 1, by omega⟩) x) =
      ∑ p : α × (Fin d → α),
        (∏ j : Fin d, m (if h0 : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩) (p.2 j)) *
          m (if hk : d = 0 then p.1 else p.2 ⟨d - 1, by omega⟩) p.1 :=
    (Fintype.sum_prod_type' _).symm
  rw [hsum_cons, ← Equiv.sum_comp consEquiv]
  refine Finset.sum_congr rfl (fun ⟨s, f⟩ _ => ?_)
  rw [Fin.prod_univ_castSucc]
  dsimp [consEquiv]
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => ?_)
    have hj_succ_lt : j.val + 1 < d + 1 := Nat.succ_lt_succ j.isLt
    have hj1 : (j.castSucc + 1 : Fin (d + 1)).val = j.val + 1 := by
      by_cases hd0 : d = 0
      · subst hd0
        exact j.elim0
      · rw [Fin.val_add_eq_ite, Fin.val_castSucc]
        have hone : (1 : Fin (d + 1)).val = 1 :=
          (rfl : (1 : Fin (d + 1)).val = 1 % (d + 1)).trans
            (Nat.mod_eq_of_lt (by omega : 1 < d + 1))
        rw [hone]
        split_ifs with hge
        · omega
        · rfl
    simp only [hj1]
    have hfin_eq : (⟨j.val + 1 - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp)
    have hd_pos : 0 < d := (Nat.zero_le j.val).trans_lt j.isLt
    by_cases hj0 : j.val = 0
    · have hj_eq0 : j = ⟨0, hd_pos⟩ := Fin.ext hj0
      subst hj_eq0
      simp
    · simp [hj0, hfin_eq]
  · -- Last factor `i = Fin.last d`: `Fin.last d + 1 = 0`!
    have hlast_add : (Fin.last d + 1 : Fin (d + 1)) = 0 := by
      ext
      by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [Fin.val_add_eq_ite, Fin.val_last]
        have hone : (1 : Fin (d + 1)).val = 1 :=
          (rfl : (1 : Fin (d + 1)).val = 1 % (d + 1)).trans
            (Nat.mod_eq_of_lt (by omega : 1 < d + 1))
        rw [hone]
        simp
    rw [hlast_add]
    by_cases hd0 : d = 0 <;> simp [hd0]

private lemma rtm_none_none (q : ℕ) (z w0 w1 : ℂ) :
    ringTransferMatrix q z w0 w1 none none = 1 := by
  unfold ringTransferMatrix; simp

private lemma rtm_none_some (q : ℕ) (z w0 w1 : ℂ) (c : Fin q) :
    ringTransferMatrix q z w0 w1 none (some c) = 1 := by
  unfold ringTransferMatrix; simp

private lemma rtm_some_none (q : ℕ) (z w0 w1 : ℂ) (c : Fin q) :
    ringTransferMatrix q z w0 w1 (some c) none = z := by
  unfold ringTransferMatrix; simp

private lemma rtm_some_some (q : ℕ) (z w0 w1 : ℂ) (c c' : Fin q) :
    ringTransferMatrix q z w0 w1 (some c) (some c') = z * if c = c' then w0 else w1 := rfl

/-- Algebraic trace of `(ringTransferMatrix q z w0 w1)^n` for any `n ≥ 1` and roots `μ_+ + μ_- = 1 + (q - F) z`,
`μ_+ μ_- = -F z`. -/
theorem ringTransferMatrix_pow_trace (q : ℕ) (z w0 w1 μp μm : ℂ) {n : ℕ} (hn : 1 ≤ n)
    (hsum : μp + μm = 1 + (w0 + ((q : ℂ) - 1) * w1) * z)
    (hprod : μp * μm = -((1 - w0) + ((q : ℂ) - 1) * (1 - w1)) * z) :
    (ringTransferMatrix q z w0 w1 ^ n).trace =
      μp ^ n + μm ^ n + ((q : ℂ) - 1) * ((w0 - w1) * z) ^ n := by
  set M := ringTransferMatrix q z w0 w1
  set lam_s : ℂ := (w0 - w1) * z
  set w_tot : ℂ := w0 + ((q : ℂ) - 1) * w1
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, (q : ℂ); z, w_tot * z]
  let step4 : (ℂ × ℂ × ℂ × ℂ × ℂ) → (ℂ × ℂ × ℂ × ℂ × ℂ) :=
    fun ⟨a, b, c, d, e⟩ =>
      (a + (q : ℂ) * b * z,
       a + b * w_tot * z,
       c + ((q : ℂ) * d + e) * z,
       c + d * w_tot * z + e * w1 * z,
       e * lam_s)
  let tup : ℕ → (ℂ × ℂ × ℂ × ℂ × ℂ) := fun k => Nat.iterate step4 k (1, 1, z, w1 * z, lam_s)
  have hMk : ∀ (m : ℕ),
      let ⟨a, b, c, d, e⟩ := tup m
      (M ^ (m + 1)) none none = a ∧
      (∀ i : Fin q, (M ^ (m + 1)) none (some i) = b) ∧
      (∀ i : Fin q, (M ^ (m + 1)) (some i) none = c) ∧
      (∀ i j : Fin q, (M ^ (m + 1)) (some i) (some j) = d + (if i = j then e else 0)) := by
    intro m
    induction m with
    | zero =>
      simp only [tup, Function.iterate_zero, id_eq, zero_add, pow_one]
      refine ⟨rtm_none_none q z w0 w1, fun i => rtm_none_some q z w0 w1 i,
        fun i => rtm_some_none q z w0 w1 i, fun i j => ?_⟩
      change ringTransferMatrix q z w0 w1 (some i) (some j) = w1 * z + if i = j then lam_s else 0
      rw [rtm_some_some]
      dsimp [lam_s]
      by_cases hij : i = j <;> simp [hij] <;> ring
    | succ m ih =>
      have hiter : tup (m + 1) = step4 (tup m) := Function.iterate_succ_apply' step4 m _
      rcases htm : tup m with ⟨a, b, c, d, e⟩
      rw [htm] at ih hiter
      obtain ⟨ha, hb, hc, hd⟩ := ih
      rw [hiter]
      dsimp only [step4]
      have hpow_succ : M ^ (m + 2) = M ^ (m + 1) * M := pow_succ (M) (m + 1)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hpow_succ, Matrix.mul_apply, Fintype.sum_option, ha]
        simp only [hb, M, rtm_none_none, rtm_some_none, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      · intro j
        rw [hpow_succ, Matrix.mul_apply, Fintype.sum_option, ha]
        simp only [hb, M, rtm_none_some, rtm_some_some, mul_one]
        have hsum_j :
            (∑ i : Fin q, b * (z * (if i = j then w0 else w1))) = b * w_tot * z := by
          by_cases hq0 : q = 0
          · subst hq0; exact j.elim0
          · have hsplit : (∑ i : Fin q, (if i = j then w0 else w1)) = w0 + ((q : ℂ) - 1) * w1 := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
              simp only [↓reduceIte]
              have her : (∑ i ∈ (Finset.univ : Finset (Fin q)).erase j, (if i = j then w0 else w1)) =
                  ((q - 1 : ℕ) : ℂ) * w1 := by
                calc (∑ i ∈ (Finset.univ : Finset (Fin q)).erase j, (if i = j then w0 else w1))
                  _ = ∑ _i ∈ (Finset.univ : Finset (Fin q)).erase j, w1 := by
                      refine Finset.sum_congr rfl (fun i hi => ?_)
                      simp [(Finset.mem_erase.mp hi).1]
                  _ = ((q - 1 : ℕ) : ℂ) * w1 := by
                      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
              rw [her, Nat.cast_sub (by omega), Nat.cast_one]
            calc (∑ i : Fin q, b * (z * (if i = j then w0 else w1)))
              _ = b * z * (∑ i : Fin q, (if i = j then w0 else w1)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun i _ => by ring)
              _ = b * w_tot * z := by rw [hsplit]; dsimp [w_tot]; ring
        rw [hsum_j]
      · intro i
        rw [hpow_succ, Matrix.mul_apply, Fintype.sum_option, hc i]
        simp only [hd i, M, rtm_none_none, rtm_some_none, mul_one]
        have hsum_i :
            (∑ k : Fin q, (d + if i = k then e else 0) * z) = ((q : ℂ) * d + e) * z := by
          simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hsum_i]
      · intro i j
        rw [hpow_succ, Matrix.mul_apply, Fintype.sum_option, hc i]
        simp only [hd i, M, rtm_none_some, rtm_some_some, mul_one]
        -- Split `d * z * W_{k,j}` and `(if i = k then e else 0) * z * W_{k,j}`.
        have hsum_ij :
            (∑ k : Fin q, (d + if i = k then e else 0) * (z * if k = j then w0 else w1)) =
              d * w_tot * z + e * (if i = j then w0 else w1) * z := by
          have h1 :
              (∑ k : Fin q, (d + if i = k then e else 0) * (z * if k = j then w0 else w1)) =
              (∑ k : Fin q, d * (z * if k = j then w0 else w1)) +
              (∑ k : Fin q, (if i = k then e * (z * if k = j then w0 else w1) else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            by_cases hik : i = k <;> by_cases hkj : k = j <;> subst_vars <;> simp_all <;> ring
          rw [h1]
          have h2 : (∑ k : Fin q, (if i = k then e * (z * if k = j then w0 else w1) else 0)) =
              e * (if i = j then w0 else w1) * z := by
            rw [Finset.sum_ite_eq Finset.univ i]
            simp only [Finset.mem_univ, ↓reduceIte]
            ring
          have h3 : (∑ k : Fin q, d * (z * if k = j then w0 else w1)) = d * w_tot * z := by
            have hq1 : 1 ≤ q := by have := j.isLt; omega
            have hsplit : (∑ k : Fin q, (if k = j then w0 else w1)) = w_tot := by
              dsimp [w_tot]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
              simp only [↓reduceIte]
              have her : (∑ k ∈ (Finset.univ : Finset (Fin q)).erase j, (if k = j then w0 else w1)) =
                  ((q - 1 : ℕ) : ℂ) * w1 := by
                calc (∑ k ∈ (Finset.univ : Finset (Fin q)).erase j, (if k = j then w0 else w1))
                  _ = ∑ _k ∈ (Finset.univ : Finset (Fin q)).erase j, w1 :=
                      Finset.sum_congr rfl (fun k hk => by simp [(Finset.mem_erase.mp hk).1])
                  _ = ((q - 1 : ℕ) : ℂ) * w1 := by
                      simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
              rw [her, Nat.cast_sub hq1, Nat.cast_one]
            calc (∑ k : Fin q, d * (z * if k = j then w0 else w1))
              _ = d * z * (∑ k : Fin q, (if k = j then w0 else w1)) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun _ _ => by ring)
              _ = d * w_tot * z := by rw [hsplit]; ring
          rw [h2, h3]
        rw [hsum_ij]
        dsimp [lam_s]
        by_cases hij : i = j <;> simp [hij] <;> ring
  -- Relate `(a, q * b, c, q * d + e)` to `(μp, μm)` via `B ^ (m + 1)` and Cayley-Hamilton.
  have he_pow : ∀ m : ℕ, (tup m).2.2.2.2 = lam_s ^ (m + 1) ∧
      (tup m).1 + (q : ℂ) * (tup m).2.2.2.1 + (tup m).2.2.2.2 = μp ^ (m + 1) + μm ^ (m + 1) ∧
      (tup (m + 1)).1 + (q : ℂ) * (tup (m + 1)).2.2.2.1 + (tup (m + 1)).2.2.2.2 =
        μp ^ (m + 2) + μm ^ (m + 2) := by
    have hB_eq : ∀ m : ℕ,
        let ⟨a, b, c, d, e⟩ := tup m
        e = lam_s ^ (m + 1) ∧
        a = (B ^ (m + 1)) 0 0 ∧
        (q : ℂ) * b = (B ^ (m + 1)) 0 1 ∧
        c = (B ^ (m + 1)) 1 0 ∧
        (q : ℂ) * d + e = (B ^ (m + 1)) 1 1 := by
      intro m
      induction m with
      | zero =>
        simp only [tup, Function.iterate_zero, id_eq, zero_add, pow_one, B, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, lam_s, w_tot]
        refine ⟨trivial, trivial, by ring, trivial, by ring⟩
      | succ m ihm =>
        have hiter : tup (m + 1) = step4 (tup m) := Function.iterate_succ_apply' step4 m _
        rcases htm : tup m with ⟨a, b, c, d, e⟩
        rw [htm] at ihm hiter
        obtain ⟨he, ha, hqb, hc, hS⟩ := ihm
        rw [hiter]
        dsimp only [step4]
        have hBp : B ^ (m + 2) = B ^ (m + 1) * B := pow_succ B (m + 1)
        refine ⟨by rw [he, ← pow_succ], ?_, ?_, ?_, ?_⟩
        · rw [hBp, Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hqb]
          simp [B]
        · rw [hBp, Matrix.mul_apply, Fin.sum_univ_two, ← ha, ← hqb]
          simp [B]; ring
        · rw [hBp, Matrix.mul_apply, Fin.sum_univ_two, ← hc, ← hS]
          simp [B]
        · rw [hBp, Matrix.mul_apply, Fin.sum_univ_two, ← hc, ← hS]
          simp [B, w_tot, lam_s]; ring
    have hB_ch : B ^ 2 = (μp + μm) • B - (μp * μm) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        { simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, B, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsum, hprod, w_tot]
          norm_num
          ring }
    have hB_tr : ∀ k : ℕ,
        ((B ^ (k + 1)).trace = μp ^ (k + 1) + μm ^ (k + 1)) ∧
        ((B ^ (k + 2)).trace = μp ^ (k + 2) + μm ^ (k + 2)) := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_⟩
        · simp [Matrix.trace, Fin.sum_univ_two, pow_one, B, hsum]
        · have htr_b1 : B.trace = μp + μm := by
            simp [Matrix.trace, Fin.sum_univ_two, B, hsum]
          have htr_one : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
            simp [Matrix.trace]
          rw [hB_ch, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, htr_b1, htr_one]
          ring
      | succ k ihk =>
        refine ⟨ihk.2, ?_⟩
        have hrec_mat : B ^ (k + 3) = (μp + μm) • (B ^ (k + 2)) - (μp * μm) • (B ^ (k + 1)) := by
          calc B ^ (k + 3)
            _ = B ^ (k + 1) * B ^ 2 := by rw [← pow_add]
            _ = B ^ (k + 1) * ((μp + μm) • B - (μp * μm) • 1) := by rw [hB_ch]
            _ = (μp + μm) • (B ^ (k + 1) * B) - (μp * μm) • (B ^ (k + 1) * 1) := by
                rw [mul_sub, mul_smul_comm, mul_smul_comm]
            _ = (μp + μm) • (B ^ (k + 2)) - (μp * μm) • (B ^ (k + 1)) := by
                rw [← pow_succ, mul_one]
        have htr_rec : (B ^ (k + 3)).trace =
            (μp + μm) * (B ^ (k + 2)).trace - (μp * μm) * (B ^ (k + 1)).trace := by
          rw [hrec_mat, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul]
        rw [htr_rec, ihk.2, ihk.1]
        ring
    intro m
    have hm0 := hB_eq m
    have hm1 := hB_eq (m + 1)
    rcases htm0 : tup m with ⟨a0, b0, c0, d0, e0⟩
    rcases htm1 : tup (m + 1) with ⟨a1, b1, c1, d1, e1⟩
    rw [htm0] at hm0
    rw [htm1] at hm1
    dsimp only at hm0 hm1 ⊢
    have htr0 := (hB_tr m).1
    have htr1 := (hB_tr m).2
    rw [Matrix.trace, Fin.sum_univ_two] at htr0 htr1
    simp only [Matrix.diag_apply] at htr0 htr1
    have hm2_eq : m + 1 + 1 = m + 2 := rfl
    rw [hm2_eq] at hm1
    exact ⟨hm0.1, by linear_combination hm0.2.1 + hm0.2.2.2.2 + htr0,
      by linear_combination hm1.2.1 + hm1.2.2.2.2 + htr1⟩
  -- Combine `hMk` and `he_pow` at `m + 1 = n`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm := hMk m
  have hep := he_pow m
  rcases htm : tup m with ⟨a, b, c, d, e⟩
  rw [htm] at hm hep
  rw [Matrix.trace, Fintype.sum_option]
  simp only [Matrix.diag_apply, hm.1, hm.2.2.2, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linear_combination hep.2.1 + ((q : ℂ) - 1) * hep.1

private theorem begCoupling_isSymm (m q : ℕ) (w0 w1 : ℂ) :
    IsSymmetricCoupling (fun (_ _ : Fin m) => begCoupling q w0 w1) := by
  intro _ _ c c'
  unfold begCoupling
  by_cases h : c = c'
  · subst h; simp
  · have h' : c' ≠ c := Ne.symm h; simp [h, h']

private lemma grandPartition_cycle_eq_trace {n q : ℕ} (hn : 3 ≤ n)
    (z w0 w1 : ℂ) (hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q w0 w1)) :
    grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => z)
        (fun _ _ => begCoupling q w0 w1) hW =
      (ringTransferMatrix q z w0 w1 ^ n).trace := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  haveI : NeZero (d + 3) := ⟨by omega⟩
  refine Eq.trans ?_ (matrix_pow_trace_eq_sum_cyclic (ringTransferMatrix q z w0 w1) (d + 2)).symm
  unfold grandPartition
  -- Biject `(cycleGraph (d + 3)).edgeFinset` with `Finset.univ : Finset (Fin (d + 3))` via `i ↦ s(i, i + 1)`.
  have hedges : (Finset.univ : Finset (Fin (d + 3))).image (fun i => s(i, i + 1)) =
      (SimpleGraph.cycleGraph (d + 3)).edgeFinset := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.cycleGraph_adj]
      constructor
      · rintro ⟨i, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; exact add_sub_cancel_left i 1
        · left; exact add_sub_cancel_left i 1
      · rintro (hxy | hyx)
        · refine ⟨y, ?_⟩
          have hx : x = y + 1 := (sub_eq_iff_eq_add.mp hxy).trans (add_comm 1 y)
          subst hx
          exact Sym2.eq_swap
        · refine ⟨x, ?_⟩
          have hy : y = x + 1 := (sub_eq_iff_eq_add.mp hyx).trans (add_comm 1 x)
          subst hy
          rfl
  have hinj : Function.Injective (fun i : Fin (d + 3) => s(i, i + 1)) := by
    intro i j heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hone : (1 : Fin (d + 3)).val = 1 :=
        (rfl : (1 : Fin (d + 3)).val = 1 % (d + 3)).trans
          (Nat.mod_eq_of_lt (by omega : 1 < d + 3))
      have hv1 : i.val = if d + 3 ≤ j.val + 1 then j.val + 1 - (d + 3) else j.val + 1 := by
        rw [h1, Fin.val_add_eq_ite, hone]
      have hv2 : (if d + 3 ≤ i.val + 1 then i.val + 1 - (d + 3) else i.val + 1) = j.val := by
        rw [← h2, Fin.val_add_eq_ite, hone]
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      split_ifs at hv1 hv2 <;> omega
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs with hcond
  · rw [← hedges, Finset.prod_image (fun i _ j _ h => hinj h), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    unfold ringTransferMatrix
    simp only [Sym2.lift_mk, siteBondWeight, begCoupling]
  · exfalso
    exact hcond (fun v hv => absurd (Finset.mem_univ v) hv)

/-- **Theorem 5(a) (Periodic Ring `C_n` Transfer-Matrix Trace and Power-Sum Formula):**
For every `n ≥ 3`, `q : ℕ`, `z, w0, w1 : ℂ`, and quadratic roots `μ_+, μ_- ∈ ℂ` satisfying
`μ_+ + μ_- = 1 + (q - F) z` and `μ_+ μ_- = -F z` where `F = (1 - w0) + (q - 1)(1 - w1)`:
`Ξ_{C_n}(z; w0, w1) = tr(M^n) = μ_+^n + μ_-^n + (q - 1)(w0 - w1)^n z^n` (proved directly via a
matrix-power recurrence for all `q : ℕ`, including the `1 × 1` case `q = 0`). -/
theorem ring_grandPartition_transfer_trace {n q : ℕ} (hn : 3 ≤ n)
    (z w0 w1 μp μm : ℂ)
    (hsum : μp + μm = 1 + ((q : ℂ) - ((1 - w0) + ((q : ℂ) - 1) * (1 - w1))) * z)
    (hprod : μp * μm = -((1 - w0) + ((q : ℂ) - 1) * (1 - w1)) * z) :
    ∃ hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q w0 w1),
      grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => z)
          (fun _ _ => begCoupling q w0 w1) hW =
        (ringTransferMatrix q z w0 w1 ^ n).trace ∧
      grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => z)
          (fun _ _ => begCoupling q w0 w1) hW =
        μp ^ n + μm ^ n + ((q : ℂ) - 1) * ((w0 - w1) * z) ^ n := by
  have hW := begCoupling_isSymm n q w0 w1
  have hgp_eq_trace := grandPartition_cycle_eq_trace hn z w0 w1 hW
  have hsum' : μp + μm = 1 + (w0 + ((q : ℂ) - 1) * w1) * z := by
    linear_combination hsum
  have htr_val := ringTransferMatrix_pow_trace q z w0 w1 μp μm (by omega : 1 ≤ n) hsum' hprod
  exact ⟨hW, hgp_eq_trace, hgp_eq_trace.trans htr_val⟩

/-- Fundamental trigonometric quadratic identity for periodic-ring modes `θ ∈ ℝ`:
if `q ≥ 1`, `0 < F ≤ q`, and `cos θ > 0`, then `D = ringModeDenomPlus q F θ > 0` and at `λ = -1 / D^2`,
`μ_± = (√F / D) * exp(± i θ)` satisfy `μ_+ + μ_- = 1 + (q - F) λ` and `μ_+ μ_- = -F λ`. -/
theorem ringMode_roots_spec {q : ℕ} (hq : 1 ≤ q) {F θ : ℝ}
    (hF_pos : 0 < F) (hF_le : F ≤ (q : ℝ)) (hcos : 0 < Real.cos θ) :
    let D := ringModeDenomPlus q F θ
    let lam : ℝ := -1 / D ^ 2
    let r : ℝ := Real.sqrt F / D
    let μp : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let μm : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
    0 < D ∧
      μp + μm = 1 + ((q : ℂ) - (F : ℂ)) * (lam : ℂ) ∧
      μp * μm = -(F : ℂ) * (lam : ℂ) ∧
      ∀ n : ℕ, μp ^ n + μm ^ n = ((2 * r ^ n * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) := by
  dsimp only
  set D := ringModeDenomPlus q F θ
  have hrad_pos : 0 < (q : ℝ) - F * Real.sin θ ^ 2 := by
    have hsin_le : Real.sin θ ^ 2 < 1 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hc2 : 0 < Real.cos θ ^ 2 := sq_pos_of_pos hcos
      linarith
    have h1 : F * Real.sin θ ^ 2 ≤ (q : ℝ) * Real.sin θ ^ 2 :=
      mul_le_mul_of_nonneg_right hF_le (sq_nonneg _)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hsF_pos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF_pos
  have hsrad_pos : 0 < Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hD_pos : 0 < D := by unfold D ringModeDenomPlus; positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  -- Key identity: `D^2 - (q - F) = 2 * √F * cos θ * D`.
  have hD_sq : D ^ 2 - ((q : ℝ) - F) = 2 * Real.sqrt F * Real.cos θ * D := by
    have hsq1 : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF_pos)
    have hsq2 : Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2) ^ 2 = (q : ℝ) - F * Real.sin θ ^ 2 :=
      Real.sq_sqrt (le_of_lt hrad_pos)
    have hsc := Real.sin_sq_add_cos_sq θ
    calc D ^ 2 - ((q : ℝ) - F)
      _ = (Real.sqrt F * Real.cos θ + Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2)) ^ 2 -
            ((q : ℝ) - F) := rfl
      _ = Real.sqrt F ^ 2 * Real.cos θ ^ 2 +
            2 * Real.sqrt F * Real.cos θ * Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2) +
            Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2) ^ 2 - ((q : ℝ) - F) := by ring
      _ = F * Real.cos θ ^ 2 +
            2 * Real.sqrt F * Real.cos θ * Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2) +
            ((q : ℝ) - F * Real.sin θ ^ 2) - ((q : ℝ) - F) := by rw [hsq1, hsq2]
      _ = 2 * Real.sqrt F * Real.cos θ * D := by
            unfold D ringModeDenomPlus
            linear_combination -F * hsc - 2 * Real.cos θ ^ 2 * hsq1
  set lam : ℝ := -1 / D ^ 2
  set r : ℝ := Real.sqrt F / D
  have hsum_real : 2 * r * Real.cos θ = 1 + ((q : ℝ) - F) * lam := by
    dsimp [r, lam]
    field_simp
    linarith [hD_sq]
  have hprod_real : r ^ 2 = -F * lam := by
    dsimp [r, lam]
    have hsq1 : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF_pos)
    field_simp
    linarith [hsq1]
  -- Exp identities: `exp(i θ) + exp(-i θ) = 2 cos θ`.
  have hexp_sum : ∀ φ : ℝ,
      Complex.exp ((φ : ℂ) * Complex.I) + Complex.exp (-((φ : ℂ) * Complex.I)) =
        2 * (Real.cos φ : ℂ) := by
    intro φ
    rw [Complex.ofReal_cos, Complex.cos]
    ring
  refine ⟨hD_pos, ?_, ?_, ?_⟩
  · have hnegθ : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
    rw [hnegθ, ← mul_add, hexp_sum θ]
    have hc : ((2 * r * Real.cos θ : ℝ) : ℂ) = ((1 + ((q : ℝ) - F) * lam : ℝ) : ℂ) :=
      congrArg Complex.ofReal hsum_real
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hc
    linear_combination hc
  · have hexp_mul :
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))
      _ = (r : ℂ) ^ 2 * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I)) := by
          ring
      _ = (r : ℂ) ^ 2 := by rw [hexp_mul, mul_one]
      _ = -(F : ℂ) * (lam : ℂ) := by
          have hc := congrArg Complex.ofReal hprod_real
          push_cast at hc
          exact hc
  · intro n
    rw [mul_pow, mul_pow, ← mul_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hn1 : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hn2 : (n : ℂ) * (-(θ : ℂ) * Complex.I) = -((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hn1, hn2, hexp_sum ((n : ℝ) * θ)]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring

/-- **Theorem 5(b) (Disorder Variety `w0 = w1` Exact Real Negative Roots):**
When `q ≥ 1` and `w0 = w1 = w ∈ [0, 1)` (`F = q(1 - w) > 0`), for every `n ≥ 3` and mode `k` with
`2k + 1 < n`, `λ_{n, k}^+ = -1 / (ringModeDenomPlus q F ((2k + 1) π / (2n)))^2 < 0` is an exact
real negative root of `Ξ_{C_n}(λ; w, w) = 0`. -/
theorem ring_disorder_variety_exact_zero {n q k : ℕ} (hn : 3 ≤ n) (hq : 1 ≤ q)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) (hk : 2 * k + 1 < n) :
    let F : ℝ := (q : ℝ) * (1 - w)
    let θ : ℝ := ((2 * k + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))
    let lam : ℝ := -1 / ringModeDenomPlus q F θ ^ 2
    lam < 0 ∧
      ∃ hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q (w : ℂ) (w : ℂ)),
        grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => (lam : ℂ))
          (fun _ _ => begCoupling q (w : ℂ) (w : ℂ)) hW = 0 := by
  dsimp only
  set F : ℝ := (q : ℝ) * (1 - w)
  set θ : ℝ := ((2 * k + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hF_pos : 0 < F := mul_pos hq_pos (by linarith)
  have hF_le : F ≤ (q : ℝ) := by dsimp [F]; nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi / 2 := by
    dsimp [θ]
    have hk_lt : (2 * (k : ℝ) + 1) < (n : ℝ) := by exact_mod_cast hk
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
  obtain ⟨hD_pos, hsum, hprod, hpow⟩ := ringMode_roots_spec hq hF_pos hF_le hcos_pos
  set D := ringModeDenomPlus q F θ
  set lam : ℝ := -1 / D ^ 2
  have hlam_neg : lam < 0 := by
    dsimp [lam]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hD_pos)
  have hF_eq : ((1 - (w : ℂ)) + ((q : ℂ) - 1) * (1 - (w : ℂ))) = (F : ℂ) := by
    dsimp [F]; push_cast; ring
  have hsum' :
      ((Real.sqrt F / D : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        ((Real.sqrt F / D : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) =
      1 + ((q : ℂ) - ((1 - (w : ℂ)) + ((q : ℂ) - 1) * (1 - (w : ℂ)))) * (lam : ℂ) := by
    rw [hF_eq]; exact hsum
  have hprod' :
      (((Real.sqrt F / D : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((Real.sqrt F / D : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) =
      -((1 - (w : ℂ)) + ((q : ℂ) - 1) * (1 - (w : ℂ))) * (lam : ℂ) := by
    rw [hF_eq]; exact hprod
  obtain ⟨hW, _, htr⟩ :=
    ring_grandPartition_transfer_trace hn (lam : ℂ) (w : ℂ) (w : ℂ) _ _ hsum' hprod'
  refine ⟨hlam_neg, hW, ?_⟩
  rw [htr, hpow n]
  have hnθ : (n : ℝ) * θ = (k : ℝ) * Real.pi + Real.pi / 2 := by
    dsimp [θ]
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp
  have hcos_zero : Real.cos ((n : ℝ) * θ) = 0 := by
    rw [hnθ, Real.cos_add_pi_div_two]
    have hsin_kpi : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
    simp [hsin_kpi]
  have hspin_zero : ((q : ℂ) - 1) * (((w : ℂ) - (w : ℂ)) * (lam : ℂ)) ^ n = 0 := by
    have hn0 : n ≠ 0 := by omega
    rw [sub_self, zero_mul, zero_pow hn0, mul_zero]
  rw [hcos_zero, mul_zero, Complex.ofReal_zero, hspin_zero, add_zero]

private def ringRealPoly (n q : ℕ) [NeZero n] (w0 w1 x : ℝ) : ℝ :=
  ∑ σ : Fin n → Option (Fin q),
    ∏ i : Fin n,
      (match σ i with | none => (1 : ℝ) | some _ => x) *
      (match σ i, σ (i + 1) with | some c, some c' => if c = c' then w0 else w1 | _, _ => 1)

private lemma ringRealPoly_continuous (n q : ℕ) [NeZero n] (w0 w1 : ℝ) :
    Continuous (ringRealPoly n q w0 w1) := by
  unfold ringRealPoly
  refine continuous_finsetSum _ (fun σ _ => continuous_finsetProd _ (fun i _ => ?_))
  refine Continuous.mul ?_ continuous_const
  cases σ i with
  | none => exact continuous_const
  | some _ => exact continuous_id

private lemma grandPartition_cycle_eq_ringRealPoly {n q : ℕ} (hn : 3 ≤ n) [NeZero n]
    (w0 w1 x : ℝ) (hWx : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q (w0 : ℂ) (w1 : ℂ))) :
    grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => (x : ℂ))
        (fun _ _ => begCoupling q (w0 : ℂ) (w1 : ℂ)) hWx =
      (ringRealPoly n q w0 w1 x : ℂ) := by
  rw [grandPartition_cycle_eq_trace hn (x : ℂ) (w0 : ℂ) (w1 : ℂ) hWx]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [matrix_pow_trace_eq_sum_cyclic (ringTransferMatrix q (x : ℂ) (w0 : ℂ) (w1 : ℂ)) (d + 2)]
  unfold ringRealPoly
  push_cast
  refine Finset.sum_congr rfl (fun σ _ => Finset.prod_congr rfl (fun i _ => ?_))
  unfold ringTransferMatrix
  rcases σ i with _ | c <;> rcases σ (i + 1) with _ | c'
  · norm_num
  · norm_num
  · push_cast; ring
  · by_cases hcc : c = c' <;> simp [hcc]

private lemma ringModeDenomPlus_pinch_bounds {n q : ℕ} (hq : 1 ≤ q) (hn4 : 4 ≤ n)
    {F : ℝ} (hF_pos : 0 < F) (hF_le_q : F ≤ (q : ℝ)) :
    let Dn := ringModeDenomPlus q F (Real.pi / (n : ℝ))
    0 < Dn ∧
      alphaCrit 2 q F < 1 / Dn ^ 2 ∧
      1 / Dn ^ 2 ≤ alphaCrit 2 q F + 2 * Real.pi ^ 2 * alphaCrit 2 q F / (n : ℝ) ^ 2 := by
  dsimp only
  set θ : ℝ := Real.pi / (n : ℝ)
  set Dn : ℝ := ringModeDenomPlus q F θ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsF_pos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hn_pos
  have hθ_le_pi4 : θ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hn_ge4
  have hθ_lt_pi2 : θ < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt_pi2⟩
  obtain ⟨hDn_pos, _, _, _⟩ := ringMode_roots_spec hq hF_pos hF_le_q hcos_pos
  have hDn_ge : (Real.sqrt (q : ℝ) + Real.sqrt F) * Real.cos θ ≤ Dn := by
    unfold Dn ringModeDenomPlus
    have hrad_ge : (q : ℝ) * Real.cos θ ^ 2 ≤ (q : ℝ) - F * Real.sin θ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hq_sc : (q : ℝ) * Real.sin θ ^ 2 + (q : ℝ) * Real.cos θ ^ 2 = (q : ℝ) := by
        linear_combination (q : ℝ) * hsc
      have hsin_le : F * Real.sin θ ^ 2 ≤ (q : ℝ) * Real.sin θ ^ 2 :=
        mul_le_mul_of_nonneg_right hF_le_q (sq_nonneg _)
      linarith
    have hsqrt_ge : Real.sqrt (q : ℝ) * Real.cos θ ≤ Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2) := by
      have hlhs : Real.sqrt ((q : ℝ) * Real.cos θ ^ 2) = Real.sqrt (q : ℝ) * Real.cos θ := by
        rw [Real.sqrt_mul (le_of_lt hq_pos), Real.sqrt_sq (le_of_lt hcos_pos)]
      rw [← hlhs]
      exact Real.sqrt_le_sqrt hrad_ge
    linarith
  have hcos_ge_pi4 : Real.sqrt 2 / 2 ≤ Real.cos θ := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθ_pos) (by linarith [Real.pi_pos]) hθ_le_pi4
  have hcos2_ge_half : (1 / 2 : ℝ) ≤ Real.cos θ ^ 2 := by
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      linear_combination h2 / 4
    rw [← hsq2]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hcos_ge_pi4
  have hsin2_le_θ2 : Real.sin θ ^ 2 ≤ θ ^ 2 := by
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (by linarith [Real.pi_pos])
    have hsin_le : |Real.sin θ| ≤ |θ| := by
      rw [abs_of_nonneg hsin_nn, abs_of_pos hθ_pos]
      exact Real.sin_le (le_of_lt hθ_pos)
    exact sq_le_sq.mpr hsin_le
  have hDn_ub : 1 / Dn ^ 2 ≤ alphaCrit 2 q F + 2 * Real.pi ^ 2 * alphaCrit 2 q F / (n : ℝ) ^ 2 := by
    have hac_eq : alphaCrit 2 q F = 1 / (Real.sqrt (q : ℝ) + Real.sqrt F) ^ 2 := rfl
    have hac_pos : 0 < alphaCrit 2 q F := by rw [hac_eq]; positivity
    have h1 : 1 / Dn ^ 2 ≤ alphaCrit 2 q F / Real.cos θ ^ 2 := by
      rw [hac_eq, div_div, one_div_le_one_div (sq_pos_of_pos hDn_pos) (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hDn_ge 2
    have h2 : 1 / Real.cos θ ^ 2 ≤ 1 + 2 * θ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [div_le_iff₀ (sq_pos_of_pos hcos_pos)]
      have hmul : θ ^ 2 ≤ 2 * θ ^ 2 * Real.cos θ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcos2_ge_half (by positivity : 0 ≤ 2 * θ ^ 2)
        linarith
      linarith [hsc, hsin2_le_θ2, hmul]
    calc 1 / Dn ^ 2
      _ ≤ alphaCrit 2 q F * (1 / Real.cos θ ^ 2) := by simpa [div_eq_mul_inv] using h1
      _ ≤ alphaCrit 2 q F * (1 + 2 * θ ^ 2) := mul_le_mul_of_nonneg_left h2 (le_of_lt hac_pos)
      _ = alphaCrit 2 q F + 2 * Real.pi ^ 2 * alphaCrit 2 q F / (n : ℝ) ^ 2 := by
          dsimp [θ]; field_simp
  have hDn_lt : Dn < Real.sqrt (q : ℝ) + Real.sqrt F := by
    unfold Dn ringModeDenomPlus
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hs2 : 0 < Real.sin θ ^ 2 := sq_pos_of_pos hsin_pos
    have hcos_lt1 : Real.cos θ < 1 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      by_contra hge
      simp only [not_lt] at hge
      have hc2 : 1 ≤ Real.cos θ ^ 2 := one_le_pow₀ hge
      linarith
    have hrad_lt : Real.sqrt ((q : ℝ) - F * Real.sin θ ^ 2) < Real.sqrt (q : ℝ) := by
      apply Real.sqrt_lt_sqrt
      · have hsc := Real.sin_sq_add_cos_sq θ
        have hsin_le : F * Real.sin θ ^ 2 ≤ (q : ℝ) * Real.sin θ ^ 2 :=
          mul_le_mul_of_nonneg_right hF_le_q (sq_nonneg _)
        have hq_sc : (q : ℝ) * Real.sin θ ^ 2 + (q : ℝ) * Real.cos θ ^ 2 = (q : ℝ) := by
          linear_combination (q : ℝ) * hsc
        have hc2_nn : 0 ≤ (q : ℝ) * Real.cos θ ^ 2 := by positivity
        linarith
      · have hFs_pos : 0 < F * Real.sin θ ^ 2 := mul_pos hF_pos hs2
        linarith
    have hmul_lt : Real.sqrt F * Real.cos θ < Real.sqrt F :=
      (mul_lt_iff_lt_one_right hsF_pos).mpr hcos_lt1
    linarith
  have hac_lt_Dn : alphaCrit 2 q F < 1 / Dn ^ 2 := by
    unfold alphaCrit
    rw [one_div_lt_one_div (by positivity) (sq_pos_of_pos hDn_pos)]
    exact pow_lt_pow_left₀ hDn_lt (le_of_lt hDn_pos) two_ne_zero
  exact ⟨hDn_pos, hac_lt_Dn, hDn_ub⟩

private lemma ringRealPoly_pos_at_alphaCrit {m q : ℕ} (hm2 : 2 ≤ m) (hq : 1 ≤ q)
    [NeZero (2 * m)] {w0 w1 : ℝ}
    (hF_pos : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1)) :
    let F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
    0 < ringRealPoly (2 * m) q w0 w1 (-alphaCrit 2 q F) := by
  dsimp only
  set F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
  set lam_hi : ℝ := -alphaCrit 2 q F
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_nn : 0 ≤ (q : ℝ) - 1 := by linarith
  have hFc_eq : ((1 - (w0 : ℂ)) + ((q : ℂ) - 1) * (1 - (w1 : ℂ))) = (F : ℂ) := by
    dsimp [F]; push_cast; ring
  set μ0 : ℝ := Real.sqrt F / (Real.sqrt (q : ℝ) + Real.sqrt F)
  have hμ0_pos : 0 < μ0 := by dsimp [μ0]; positivity
  have hsum_hi_r : μ0 + μ0 = 1 + ((q : ℝ) - F) * lam_hi := by
    dsimp [μ0, lam_hi, alphaCrit]
    have hsq1 : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (le_of_lt hq_pos)
    have hsq2 : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF_pos)
    field_simp
    linear_combination hsq2 - hsq1
  have hprod_hi_r : μ0 * μ0 = -F * lam_hi := by
    dsimp [μ0, lam_hi, alphaCrit]
    have hsq2 : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF_pos)
    field_simp
    linarith [hsq2]
  have hsum_hi : (μ0 : ℂ) + (μ0 : ℂ) =
      1 + ((q : ℂ) - ((1 - (w0 : ℂ)) + ((q : ℂ) - 1) * (1 - (w1 : ℂ)))) * (lam_hi : ℂ) := by
    rw [hFc_eq]
    have hc := congrArg Complex.ofReal hsum_hi_r
    push_cast at hc
    exact hc
  have hprod_hi : (μ0 : ℂ) * (μ0 : ℂ) =
      -((1 - (w0 : ℂ)) + ((q : ℂ) - 1) * (1 - (w1 : ℂ))) * (lam_hi : ℂ) := by
    rw [hFc_eq]
    have hc := congrArg Complex.ofReal hprod_hi_r
    push_cast at hc
    exact hc
  obtain ⟨hWhi, _, hval⟩ := ring_grandPartition_transfer_trace (by omega : 3 ≤ 2 * m)
    (lam_hi : ℂ) (w0 : ℂ) (w1 : ℂ) (μ0 : ℂ) (μ0 : ℂ) hsum_hi hprod_hi
  rw [grandPartition_cycle_eq_ringRealPoly (by omega : 3 ≤ 2 * m) w0 w1 lam_hi hWhi] at hval
  have hval_r : ringRealPoly (2 * m) q w0 w1 lam_hi =
      2 * μ0 ^ (2 * m) + ((q : ℝ) - 1) * ((w0 - w1) * lam_hi) ^ (2 * m) := by
    have hc : (ringRealPoly (2 * m) q w0 w1 lam_hi : ℂ) =
        (((2 * μ0 ^ (2 * m) + ((q : ℝ) - 1) * ((w0 - w1) * lam_hi) ^ (2 * m) : ℝ)) : ℂ) := by
      rw [hval]
      push_cast
      ring
    exact Complex.ofReal_inj.mp hc
  rw [hval_r]
  have hspin_nn : 0 ≤ ((q : ℝ) - 1) * ((w0 - w1) * lam_hi) ^ (2 * m) := by
    have heven_pow : 0 ≤ ((w0 - w1) * lam_hi) ^ (2 * m) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) m
    exact mul_nonneg hq1_nn heven_pow
  have hmain_pos : 0 < 2 * μ0 ^ (2 * m) := by positivity
  linarith

private lemma ringRealPoly_neg_at_mode {m q : ℕ} (hm2 : 2 ≤ m) (hq : 1 ≤ q)
    [NeZero (2 * m)] {w0 w1 : ℝ}
    (hF_pos : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1))
    (hF_le_q : (1 - w0) + ((q : ℝ) - 1) * (1 - w1) ≤ (q : ℝ))
    (hdom : ((q : ℝ) - 1) *
        (|w0 - w1| /
          (Real.sqrt ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) *
            ringModeDenomPlus q ((1 - w0) + ((q : ℝ) - 1) * (1 - w1))
              (Real.pi / ((2 * m : ℕ) : ℝ)))) ^ (2 * m) < 2) :
    let F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
    let Dn : ℝ := ringModeDenomPlus q F (Real.pi / ((2 * m : ℕ) : ℝ))
    ringRealPoly (2 * m) q w0 w1 (-1 / Dn ^ 2) < 0 := by
  dsimp only
  set F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
  set θ : ℝ := Real.pi / ((2 * m : ℕ) : ℝ)
  set Dn : ℝ := ringModeDenomPlus q F θ
  set lam_lo : ℝ := -1 / Dn ^ 2
  have hsF_pos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF_pos
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hn_ge4 : (4 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * m)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hn_pos
  have hθ_le_pi4 : θ ≤ Real.pi / 4 :=
    div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hn_ge4
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨hDn_pos, hsum_lo, hprod_lo, hpow_lo⟩ := ringMode_roots_spec hq hF_pos hF_le_q hcos_pos
  have hFc_eq : ((1 - (w0 : ℂ)) + ((q : ℂ) - 1) * (1 - (w1 : ℂ))) = (F : ℂ) := by
    dsimp [F]; push_cast; ring
  have hsum_lo' :
      ((Real.sqrt F / Dn : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        ((Real.sqrt F / Dn : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) =
      1 + ((q : ℂ) - ((1 - (w0 : ℂ)) + ((q : ℂ) - 1) * (1 - (w1 : ℂ)))) * (lam_lo : ℂ) := by
    rw [hFc_eq]; exact hsum_lo
  have hprod_lo' :
      (((Real.sqrt F / Dn : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (((Real.sqrt F / Dn : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) =
      -((1 - (w0 : ℂ)) + ((q : ℂ) - 1) * (1 - (w1 : ℂ))) * (lam_lo : ℂ) := by
    rw [hFc_eq]; exact hprod_lo
  obtain ⟨hWlo, _, hval⟩ := ring_grandPartition_transfer_trace (by omega : 3 ≤ 2 * m)
    (lam_lo : ℂ) (w0 : ℂ) (w1 : ℂ) _ _ hsum_lo' hprod_lo'
  rw [grandPartition_cycle_eq_ringRealPoly (by omega : 3 ≤ 2 * m) w0 w1 lam_lo hWlo,
      hpow_lo (2 * m)] at hval
  have hnθ : ((2 * m : ℕ) : ℝ) * θ = Real.pi :=
    mul_div_cancel₀ Real.pi (ne_of_gt hn_pos)
  rw [hnθ, Real.cos_pi] at hval
  have hval_r : ringRealPoly (2 * m) q w0 w1 lam_lo =
      -2 * (Real.sqrt F / Dn) ^ (2 * m) + ((q : ℝ) - 1) * ((w0 - w1) * lam_lo) ^ (2 * m) := by
    have hc : (ringRealPoly (2 * m) q w0 w1 lam_lo : ℂ) =
        (((-2 * (Real.sqrt F / Dn) ^ (2 * m) +
          ((q : ℝ) - 1) * ((w0 - w1) * lam_lo) ^ (2 * m) : ℝ)) : ℂ) := by
      rw [hval]
      push_cast
      ring
    exact Complex.ofReal_inj.mp hc
  rw [hval_r]
  have hr_pos : 0 < (Real.sqrt F / Dn) ^ (2 * m) := pow_pos (div_pos hsF_pos hDn_pos) _
  have hspin_eq :
      ((w0 - w1) * lam_lo) ^ (2 * m) =
        (|w0 - w1| / (Real.sqrt F * Dn)) ^ (2 * m) * (Real.sqrt F / Dn) ^ (2 * m) := by
    rw [← mul_pow]
    have hbase_sq : ((w0 - w1) * lam_lo) ^ 2 =
        (|w0 - w1| / (Real.sqrt F * Dn) * (Real.sqrt F / Dn)) ^ 2 := by
      have h1 : |w0 - w1| / (Real.sqrt F * Dn) * (Real.sqrt F / Dn) = |w0 - w1| / Dn ^ 2 := by
        field_simp
      rw [h1]
      dsimp [lam_lo]
      rw [mul_pow, div_pow, div_pow, sq_abs]
      ring
    rw [pow_mul, pow_mul, hbase_sq]
  rw [hspin_eq, ← mul_assoc]
  have hdom_folded : ((q : ℝ) - 1) * (|w0 - w1| / (Real.sqrt F * Dn)) ^ (2 * m) < 2 := hdom
  have hmul_dom :
      ((q : ℝ) - 1) * (|w0 - w1| / (Real.sqrt F * Dn)) ^ (2 * m) *
          (Real.sqrt F / Dn) ^ (2 * m) <
        2 * (Real.sqrt F / Dn) ^ (2 * m) :=
    mul_lt_mul_of_pos_right hdom_folded hr_pos
  linarith [hmul_dom]

/-- **Theorem 5(c) (Spin-Sector Subdominance & Non-Asymptotic `O(1 / n^2)` Real-Zero Pinching on Even `C_n`):**
For `q ≥ 1` and `w0, w1 ∈ [0, 1]` with `F = (1 - w0) + (q - 1)(1 - w1) > 0`:
1. When `q ≥ 2`, `|w0 - w1| ≤ F`, and for all `q ≥ 1`, `F < √F (√q + √F)`. At the critical edge
   `z = -α_c(2, q, F) = -1 / (√q + √F)^2`, where the double density-mode eigenvalue is
   `μ_0 = √F / (√q + √F)`, these inequalities give strict spin-sector subdominance for `q ≥ 2`:
   `|(w0 - w1) z| = |w0 - w1| / (√q + √F)^2 ≤ F / (√q + √F)^2 < μ_0` (while at `q = 1` the
   `(q - 1)`-fold spin sector vanishes identically; subdominance holds at this critical edge rather
   than for arbitrary fugacities `z`).
2. For every even `n ≥ 4` satisfying the separate finite-size power-sum bound
   `(q - 1) (|w0 - w1| / (√F · D_n))^n < 2` at the opposite endpoint `z = -1 / D_n^2`
   (where `D_n = ringModeDenomPlus q F (π / n)` and the density-mode eigenvalues have modulus
   `√F / D_n` with `μ_+^n + μ_-^n = -2 (√F / D_n)^n`, so the bound ensures
   `(q - 1) ((w0 - w1) z)^n < 2 (√F / D_n)^n` and `Ξ_{C_n}(-1 / D_n^2; w0, w1) < 0`), there exists
   a real negative root `λ_0 < 0` of `Ξ_{C_n}(λ_0; w0, w1) = 0` strictly sandwiched via
   `α_c(2, q, F) < |λ_0| < 1 / D_n^2 ≤ α_c(2, q, F) + 2 π^2 α_c(2, q, F) / n^2`. -/
theorem ring_real_zero_sandwich {n q : ℕ} (hq : 1 ≤ q) {w0 w1 : ℝ}
    (hw0_0 : 0 ≤ w0) (hw0_1 : w0 ≤ 1) (hw1_0 : 0 ≤ w1) (hw1_1 : w1 ≤ 1)
    (hF_pos : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1))
    (hn4 : 4 ≤ n) (heven : Even n)
    (hdom : ((q : ℝ) - 1) *
        (|w0 - w1| /
          (Real.sqrt ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) *
            ringModeDenomPlus q ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) (Real.pi / (n : ℝ)))) ^ n < 2) :
    let F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
    let Dn : ℝ := ringModeDenomPlus q F (Real.pi / (n : ℝ))
    (2 ≤ q → |w0 - w1| ≤ F) ∧
      F < Real.sqrt F * (Real.sqrt (q : ℝ) + Real.sqrt F) ∧
      ∃ (lam0 : ℝ) (hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q (w0 : ℂ) (w1 : ℂ))),
        lam0 < 0 ∧
        alphaCrit 2 q F < |lam0| ∧
        |lam0| < 1 / Dn ^ 2 ∧
        1 / Dn ^ 2 ≤ alphaCrit 2 q F + 2 * Real.pi ^ 2 * alphaCrit 2 q F / (n : ℝ) ^ 2 ∧
        grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => (lam0 : ℂ))
          (fun _ _ => begCoupling q (w0 : ℂ) (w1 : ℂ)) hW = 0 := by
  dsimp only
  set F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsF_pos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF_pos
  have hsq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have habs_le_F : 2 ≤ q → |w0 - w1| ≤ F := by
    intro hq2
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hmul : 1 - w1 ≤ ((q : ℝ) - 1) * (1 - w1) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
    rw [abs_le]
    dsimp [F]
    constructor <;> linarith
  have hF_lt_prod : F < Real.sqrt F * (Real.sqrt (q : ℝ) + Real.sqrt F) := by
    have hsF_sq : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF_pos)
    have hprod_pos : 0 < Real.sqrt F * Real.sqrt (q : ℝ) := mul_pos hsF_pos hsq_pos
    calc F = Real.sqrt F * Real.sqrt F := by rw [← sq, hsF_sq]
      _ < Real.sqrt F * (Real.sqrt (q : ℝ) + Real.sqrt F) := by linarith
  have hF_le_q : F ≤ (q : ℝ) := by
    dsimp [F]
    have hmul : ((q : ℝ) - 1) * (1 - w1) ≤ (q : ℝ) - 1 :=
      mul_le_of_le_one_right (by linarith) (by linarith)
    linarith
  obtain ⟨m, hm_even⟩ := heven
  have hnm : n = 2 * m := by omega
  subst hnm
  have hm2 : 2 ≤ m := by omega
  obtain ⟨_, hac_lt_Dn, hDn_ub⟩ := ringModeDenomPlus_pinch_bounds hq hn4 hF_pos hF_le_q
  set Dn : ℝ := ringModeDenomPlus q F (Real.pi / ((2 * m : ℕ) : ℝ))
  haveI : NeZero (2 * m) := ⟨by omega⟩
  have hP_cont : Continuous (ringRealPoly (2 * m) q w0 w1) :=
    ringRealPoly_continuous (2 * m) q w0 w1
  have hW := begCoupling_isSymm (2 * m) q (w0 : ℂ) (w1 : ℂ)
  set lam_hi : ℝ := -alphaCrit 2 q F
  set lam_lo : ℝ := -1 / Dn ^ 2
  have hlo_eq : lam_lo = -(1 / Dn ^ 2) := by dsimp [lam_lo]; ring
  have hlo_lt_hi : lam_lo < lam_hi := by
    linarith [hac_lt_Dn, hlo_eq]
  have hPhi_pos : 0 < ringRealPoly (2 * m) q w0 w1 lam_hi :=
    ringRealPoly_pos_at_alphaCrit hm2 hq hF_pos
  have hPlo_neg : ringRealPoly (2 * m) q w0 w1 lam_lo < 0 :=
    ringRealPoly_neg_at_mode hm2 hq hF_pos hF_le_q hdom
  have h0_mem : (0 : ℝ) ∈ Set.Icc (ringRealPoly (2 * m) q w0 w1 lam_lo)
      (ringRealPoly (2 * m) q w0 w1 lam_hi) :=
    ⟨le_of_lt hPlo_neg, le_of_lt hPhi_pos⟩
  obtain ⟨lam0, ⟨hge_lo, hle_hi⟩, hP0⟩ :=
    intermediate_value_Icc (le_of_lt hlo_lt_hi) hP_cont.continuousOn h0_mem
  have hgt_lo : lam_lo < lam0 := lt_of_le_of_ne hge_lo (fun h => by rw [← h] at hP0; linarith)
  have hlt_hi : lam0 < lam_hi := lt_of_le_of_ne hle_hi (fun h => by rw [h] at hP0; linarith)
  have hac_pos : 0 < alphaCrit 2 q F := by unfold alphaCrit; positivity
  have hlam0_neg : lam0 < 0 := by dsimp [lam_hi] at hlt_hi; linarith
  have habs_lam0 : |lam0| = -lam0 := abs_of_neg hlam0_neg
  refine ⟨habs_le_F, hF_lt_prod, lam0, hW, hlam0_neg, ?_, ?_, hDn_ub, ?_⟩
  · rw [habs_lam0]; dsimp [lam_hi] at hlt_hi; linarith
  · rw [habs_lam0]; linarith [hgt_lo, hlo_eq]
  · rw [grandPartition_cycle_eq_ringRealPoly (by omega : 3 ≤ 2 * m) w0 w1 lam0 hW,
        hP0, Complex.ofReal_zero]

/-- **Theorem 5(c') (Unconditional Non-Asymptotic `O(1 / n^2)` Real-Zero Pinching on Even `C_n`):**
Eliminates the explicit spin-sector subdominance test `hdom` from `ring_real_zero_sandwich` across
the entire physical parameter range `q ≥ 1`, `w0, w1 ∈ [0, 1]`, `F = (1 - w0) + (q - 1)(1 - w1) > 0`,
and even `n ≥ 4`: for `q = 1` the spin term vanishes identically, while for `q ≥ 2`, `|w0 - w1| ≤ min(1, F)`
gives `|w0 - w1|^2 ≤ F` and `D_n ≥ √(q / 2)` gives `(q - 1)(|w0 - w1| / (√F D_n))^n ≤ 4(q - 1)/q^2 ≤ 1 < 2`. -/
theorem ring_real_zero_sandwich_unconditional {n q : ℕ} (hq : 1 ≤ q) {w0 w1 : ℝ}
    (hw0_0 : 0 ≤ w0) (hw0_1 : w0 ≤ 1) (hw1_0 : 0 ≤ w1) (hw1_1 : w1 ≤ 1)
    (hF_pos : 0 < (1 - w0) + ((q : ℝ) - 1) * (1 - w1))
    (hn4 : 4 ≤ n) (heven : Even n) :
    let F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
    let Dn : ℝ := ringModeDenomPlus q F (Real.pi / (n : ℝ))
    (2 ≤ q → |w0 - w1| ≤ F) ∧
      F < Real.sqrt F * (Real.sqrt (q : ℝ) + Real.sqrt F) ∧
      ∃ (lam0 : ℝ) (hW : IsSymmetricCoupling (fun (_ _ : Fin n) => begCoupling q (w0 : ℂ) (w1 : ℂ))),
        lam0 < 0 ∧
        alphaCrit 2 q F < |lam0| ∧
        |lam0| < 1 / Dn ^ 2 ∧
        1 / Dn ^ 2 ≤ alphaCrit 2 q F + 2 * Real.pi ^ 2 * alphaCrit 2 q F / (n : ℝ) ^ 2 ∧
        grandPartition (SimpleGraph.cycleGraph n) Finset.univ (fun _ _ => (lam0 : ℂ))
          (fun _ _ => begCoupling q (w0 : ℂ) (w1 : ℂ)) hW = 0 := by
  have hdom :
      ((q : ℝ) - 1) *
        (|w0 - w1| /
          (Real.sqrt ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) *
            ringModeDenomPlus q ((1 - w0) + ((q : ℝ) - 1) * (1 - w1)) (Real.pi / (n : ℝ)))) ^ n < 2 := by
    set F : ℝ := (1 - w0) + ((q : ℝ) - 1) * (1 - w1)
    set θ : ℝ := Real.pi / (n : ℝ)
    set Dn : ℝ := ringModeDenomPlus q F θ
    by_cases hq1 : q = 1
    · subst hq1
      norm_num
    · have hq2 : 2 ≤ q := by omega
      have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hsF_pos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF_pos
      have hF_le_q : F ≤ (q : ℝ) := by
        dsimp [F]
        have hmul : ((q : ℝ) - 1) * (1 - w1) ≤ (q : ℝ) - 1 :=
          mul_le_of_le_one_right (by linarith) (by linarith)
        linarith
      have hd_le_1 : |w0 - w1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hd_le_F : |w0 - w1| ≤ F := by
        have hmul : 1 - w1 ≤ ((q : ℝ) - 1) * (1 - w1) :=
          le_mul_of_one_le_left (by linarith) (by linarith)
        rw [abs_le]
        dsimp [F]
        constructor <;> linarith
      have hd_sq_le_F : |w0 - w1| ^ 2 ≤ F := by
        nlinarith [abs_nonneg (w0 - w1)]
      have hd_le_sF : |w0 - w1| ≤ Real.sqrt F := Real.le_sqrt_of_sq_le hd_sq_le_F
      have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hθ_pos : 0 < θ := div_pos Real.pi_pos hn_pos
      have hθ_le_pi4 : θ ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hn_ge4
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (le_of_lt hθ_pos) (by linarith [Real.pi_pos]) hθ_le_pi4
      have hcos_pi4_pos : 0 < Real.cos (Real.pi / 4) := by
        rw [Real.cos_pi_div_four]
        positivity
      have hcos_pos : 0 < Real.cos θ := lt_of_lt_of_le hcos_pi4_pos hcos_ge
      have hcos_pi4_sq : Real.cos (Real.pi / 4) ^ 2 = (1 / 2 : ℝ) := by
        rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos θ ^ 2 := by
        rw [← hcos_pi4_sq]
        exact pow_le_pow_left₀ (le_of_lt hcos_pi4_pos) hcos_ge 2
      have hsin_sq : Real.sin θ ^ 2 ≤ (1 / 2 : ℝ) := by
        linarith [Real.sin_sq_add_cos_sq θ]
      have hrad_ge : (q : ℝ) / 2 ≤ (q : ℝ) - F * Real.sin θ ^ 2 := by
        nlinarith [sq_nonneg (Real.sin θ)]
      have hDn_ge : Real.sqrt ((q : ℝ) / 2) ≤ Dn := by
        dsimp [Dn, ringModeDenomPlus]
        have hterm_nn : 0 ≤ Real.sqrt F * Real.cos θ :=
          mul_nonneg (le_of_lt hsF_pos) (le_of_lt hcos_pos)
        linarith [Real.sqrt_le_sqrt hrad_ge]
      have hsq2_pos : 0 < Real.sqrt ((q : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
      have hDn_pos : 0 < Dn := lt_of_lt_of_le hsq2_pos hDn_ge
      have hratio_nn : 0 ≤ |w0 - w1| / (Real.sqrt F * Dn) :=
        div_nonneg (abs_nonneg _) (mul_nonneg (le_of_lt hsF_pos) (le_of_lt hDn_pos))
      have hratio_le : |w0 - w1| / (Real.sqrt F * Dn) ≤ 1 / Real.sqrt ((q : ℝ) / 2) := by
        rw [div_le_div_iff₀ (mul_pos hsF_pos hDn_pos) hsq2_pos, one_mul]
        exact mul_le_mul hd_le_sF hDn_ge (le_of_lt hsq2_pos) (le_of_lt hsF_pos)
      have hsq_le : (|w0 - w1| / (Real.sqrt F * Dn)) ^ 2 ≤ 2 / (q : ℝ) := by
        calc (|w0 - w1| / (Real.sqrt F * Dn)) ^ 2
          _ ≤ (1 / Real.sqrt ((q : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ hratio_nn hratio_le 2
          _ = 2 / (q : ℝ) := by
              rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
              field_simp
      obtain ⟨m, hm⟩ := heven
      have hnm : n = 2 * m := by omega
      have hm2 : 2 ≤ m := by omega
      rw [hnm, pow_mul]
      have h2q_le1 : 2 / (q : ℝ) ≤ 1 := by
        rw [div_le_one hq_pos]
        exact hq2r
      have hpow_le : ((|w0 - w1| / (Real.sqrt F * Dn)) ^ 2) ^ m ≤ (2 / (q : ℝ)) ^ 2 := by
        calc ((|w0 - w1| / (Real.sqrt F * Dn)) ^ 2) ^ m
          _ ≤ (2 / (q : ℝ)) ^ m := pow_le_pow_left₀ (sq_nonneg _) hsq_le m
          _ ≤ (2 / (q : ℝ)) ^ 2 := pow_le_pow_of_le_one (by positivity) h2q_le1 hm2
      have hfinal : ((q : ℝ) - 1) * (2 / (q : ℝ)) ^ 2 ≤ 1 := by
        rw [div_pow, mul_div_assoc', div_le_one (pow_pos hq_pos 2)]
        nlinarith [sq_nonneg ((q : ℝ) - 2)]
      have hqm1_nn : 0 ≤ (q : ℝ) - 1 := by linarith
      have hstep := mul_le_mul_of_nonneg_left hpow_le hqm1_nn
      linarith
  exact ring_real_zero_sandwich hq hw0_0 hw0_1 hw1_0 hw1_1 hF_pos hn4 heven hdom

/-! ## Section 2: Theorem 6 — Sublattice-Asymmetric Bipartite Closed Bidisk & Lattice Certificates -/

/-- **Theorem 6(a) (Sublattice-Asymmetric Bipartite Closed Bidisk):**
Let `G` be a finite bipartite graph partitioned by `sideA : V → Bool` (`true` = sublattice `A`,
`false` = sublattice `B`, with `G.Adj u v → sideA u ≠ sideA v`), with sublattice maximum degrees
`Δ_A, Δ_B ≥ 1`, active species sets `Q_A, Q_B ⊆ Fin q` (empty active sets allowed), symmetric
dissipative couplings (`‖W u v c c'‖ ≤ 1` on edges of `G`), and directional Mayer bounds
`F_AB, F_BA > 0`. For any `(r_A, r_B) ∈ (0, ∞)^2` satisfying `|Q_A| F_AB r_A r_B < 1` and
`|Q_B| F_BA r_A r_B < 1`, on the **closed** active-species-supported bidisk where
`|λ_{a, c}| ≤ α_A(r_A, r_B)` for `c ∈ Q_A` and `λ_{a, c} = 0` for `c ∉ Q_A` (`a ∈ A`), and
`|λ_{b, c}| ≤ α_B(r_A, r_B)` for `c ∈ Q_B` and `λ_{b, c} = 0` for `c ∉ Q_B` (`b ∈ B`),
`Ξ_G(V; λ, W)` satisfies
`‖Ξ_G(V; λ, W)‖ ≥ min((1 - |Q_A| F_AB r_A r_B)/(1 + |Q_A| r_A), (1 - |Q_B| F_BA r_A r_B)/(1 + |Q_B| r_B))^{|V|} > 0`
and `Ξ_G(V; λ, W) ≠ 0`. -/
theorem bipartite_bidisk_zero_free {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (sideA : V → Bool) (hbip : ∀ u v, G.Adj u v → sideA u ≠ sideA v)
    {Δ_A Δ_B : ℕ} (hΔA : 1 ≤ Δ_A) (hΔB : 1 ≤ Δ_B)
    (hdegA : ∀ a, sideA a = true → G.degree a ≤ Δ_A)
    (hdegB : ∀ b, sideA b = false → G.degree b ≤ Δ_B)
    (Q_A Q_B : Finset (Fin q))
    {F_AB F_BA r_A r_B : ℝ}
    (hFAB : 0 < F_AB) (hFBA : 0 < F_BA) (hrA : 0 < r_A) (hrB : 0 < r_B)
    (hprodA : (Q_A.card : ℝ) * F_AB * r_A * r_B < 1)
    (hprodB : (Q_B.card : ℝ) * F_BA * r_A * r_B < 1)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayerAB : ∀ a b, G.Adj a b → sideA a = true → ∀ c ∈ Q_A, ∑ c' ∈ Q_B, ‖1 - W a b c c'‖ ≤ F_AB)
    (hMayerBA : ∀ b a, G.Adj b a → sideA b = false → ∀ c ∈ Q_B, ∑ c' ∈ Q_A, ‖1 - W b a c c'‖ ≤ F_BA)
    (hlamA_in : ∀ a c, sideA a = true → c ∈ Q_A → ‖lam a c‖ ≤ bipartiteAlpha Δ_A Q_A.card F_AB r_A r_B)
    (hlamA_out : ∀ a c, sideA a = true → c ∉ Q_A → lam a c = 0)
    (hlamB_in : ∀ b c, sideA b = false → c ∈ Q_B → ‖lam b c‖ ≤ bipartiteAlpha Δ_B Q_B.card F_BA r_B r_A)
    (hlamB_out : ∀ b c, sideA b = false → c ∉ Q_B → lam b c = 0) :
    let η := min ((1 - (Q_A.card : ℝ) * F_AB * r_A * r_B) / (1 + (Q_A.card : ℝ) * r_A))
                 ((1 - (Q_B.card : ℝ) * F_BA * r_A * r_B) / (1 + (Q_B.card : ℝ) * r_B))
    0 < η ∧
      η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ ∧
      grandPartition G Finset.univ lam W hW ≠ 0 := by
  dsimp only
  set ηA : ℝ := (1 - (Q_A.card : ℝ) * F_AB * r_A * r_B) / (1 + (Q_A.card : ℝ) * r_A)
  set ηB : ℝ := (1 - (Q_B.card : ℝ) * F_BA * r_A * r_B) / (1 + (Q_B.card : ℝ) * r_B)
  set η : ℝ := min ηA ηB
  have hηA_pos : 0 < ηA := div_pos (by linarith) (by positivity)
  have hηB_pos : 0 < ηB := div_pos (by linarith) (by positivity)
  have hη_pos : 0 < η := lt_min hηA_pos hηB_pos
  have hη_le : η ≤ 1 := by
    refine le_trans (min_le_left _ _) ?_
    dsimp [ηA]
    rw [div_le_one (by positivity)]
    have h1 : 0 ≤ (Q_A.card : ℝ) * F_AB * r_A * r_B := by positivity
    have h2 : 0 ≤ (Q_A.card : ℝ) * r_A := by positivity
    linarith
  let Qv (v : V) : Finset (Fin q) := if sideA v then Q_A else Q_B
  let αv (v : V) : ℝ :=
    if sideA v then bipartiteAlpha Δ_A Q_A.card F_AB r_A r_B
    else bipartiteAlpha Δ_B Q_B.card F_BA r_B r_A
  let rv (v : V) : ℝ := if sideA v then r_A else r_B
  let Fuv (u _v : V) : ℝ := if sideA u then F_AB else F_BA
  have hres := grandPartition_norm_ge_pow G lam W hW hDiss Qv αv rv Fuv η hη_pos hη_le
    (fun v => by dsimp [αv, bipartiteAlpha]; split_ifs <;> positivity)
    (fun v => by dsimp [rv]; split_ifs <;> assumption)
    (fun u _ _ => by dsimp [Fuv]; split_ifs <;> linarith)
    ?_ ?_ ?_ ?_ ?_
  · exact ⟨hη_pos, hres.1, hres.2⟩
  · intro u v huv c hc
    have hne := hbip u v huv
    cases hsu : sideA u
    · have hsv : sideA v = true := by cases hsv' : sideA v <;> simp_all
      simpa [Qv, Fuv, hsu, hsv] using hMayerBA u v huv hsu c (by simpa [Qv, hsu] using hc)
    · have hsv : sideA v = false := by cases hsv' : sideA v <;> simp_all
      simpa [Qv, Fuv, hsu, hsv] using hMayerAB u v huv hsu c (by simpa [Qv, hsu] using hc)
  · intro v c hc
    cases hsv : sideA v
    · simpa [αv, hsv] using hlamB_in v c hsv (by simpa [Qv, hsv] using hc)
    · simpa [αv, hsv] using hlamA_in v c hsv (by simpa [Qv, hsv] using hc)
  · intro v c hc
    cases hsv : sideA v
    · exact hlamB_out v c hsv (by simpa [Qv, hsv] using hc)
    · exact hlamA_out v c hsv (by simpa [Qv, hsv] using hc)
  · intro u U hU hcard
    cases hsu : sideA u
    · -- `u ∈ B`: every neighbor `v ∈ U` has `sideA v = true` (`rv v = r_A`).
      have hprod_eq : (∏ v ∈ U, (1 + Fuv u v * rv v)) = (1 + F_BA * r_A) ^ U.card := by
        calc (∏ v ∈ U, (1 + Fuv u v * rv v))
          _ = ∏ _v ∈ U, (1 + F_BA * r_A) := by
              refine Finset.prod_congr rfl (fun v hv => ?_)
              have huv := (G.mem_neighborFinset u v).mp (hU hv)
              have hsv : sideA v = true := by
                have hne := hbip u v huv
                cases hsv' : sideA v <;> simp_all
              simp [Fuv, rv, hsu, hsv]
          _ = (1 + F_BA * r_A) ^ U.card := Finset.prod_const _
      have hU_le : U.card ≤ Δ_B - 1 := by
        have hdu := hdegB u hsu
        rcases hcard with hlt | rfl
        · omega
        · simp
      simp only [αv, Qv, rv, hsu, Bool.false_eq_true, ↓reduceIte, hprod_eq]
      unfold bipartiteAlpha
      have h1Fr : 1 ≤ 1 + F_BA * r_A := by have := mul_pos hFBA hrA; linarith
      calc r_B / ((1 + (Q_B.card : ℝ) * r_B) * (1 + F_BA * r_A) ^ (Δ_B - 1)) *
            (1 + F_BA * r_A) ^ U.card
        _ ≤ r_B / ((1 + (Q_B.card : ℝ) * r_B) * (1 + F_BA * r_A) ^ (Δ_B - 1)) *
            (1 + F_BA * r_A) ^ (Δ_B - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1Fr hU_le) (by positivity)
        _ = r_B / (1 + (Q_B.card : ℝ) * r_B) := by field_simp
    · -- `u ∈ A`: every neighbor `v ∈ U` has `sideA v = false` (`rv v = r_B`).
      have hprod_eq : (∏ v ∈ U, (1 + Fuv u v * rv v)) = (1 + F_AB * r_B) ^ U.card := by
        calc (∏ v ∈ U, (1 + Fuv u v * rv v))
          _ = ∏ _v ∈ U, (1 + F_AB * r_B) := by
              refine Finset.prod_congr rfl (fun v hv => ?_)
              have huv := (G.mem_neighborFinset u v).mp (hU hv)
              have hsv : sideA v = false := by
                have hne := hbip u v huv
                cases hsv' : sideA v <;> simp_all
              simp [Fuv, rv, hsu, hsv]
          _ = (1 + F_AB * r_B) ^ U.card := Finset.prod_const _
      have hU_le : U.card ≤ Δ_A - 1 := by
        have hdu := hdegA u hsu
        rcases hcard with hlt | rfl
        · omega
        · simp
      simp only [αv, Qv, rv, hsu, ↓reduceIte, hprod_eq]
      unfold bipartiteAlpha
      have h1Fr : 1 ≤ 1 + F_AB * r_B := by have := mul_pos hFAB hrB; linarith
      calc r_A / ((1 + (Q_A.card : ℝ) * r_A) * (1 + F_AB * r_B) ^ (Δ_A - 1)) *
            (1 + F_AB * r_B) ^ U.card
        _ ≤ r_A / ((1 + (Q_A.card : ℝ) * r_A) * (1 + F_AB * r_B) ^ (Δ_A - 1)) *
            (1 + F_AB * r_B) ^ (Δ_A - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1Fr hU_le) (by positivity)
        _ = r_A / (1 + (Q_A.card : ℝ) * r_A) := by field_simp
  · intro u
    cases hsu : sideA u
    · have hprod_eq :
          (∏ v ∈ G.neighborFinset u, (1 + Fuv u v * rv v)) =
            (1 + F_BA * r_A) ^ (G.neighborFinset u).card := by
        calc (∏ v ∈ G.neighborFinset u, (1 + Fuv u v * rv v))
          _ = ∏ _v ∈ G.neighborFinset u, (1 + F_BA * r_A) := by
              refine Finset.prod_congr rfl (fun v hv => ?_)
              have huv := (G.mem_neighborFinset u v).mp hv
              have hsv : sideA v = true := by
                have hne := hbip u v huv
                cases hsv' : sideA v <;> simp_all
              simp [Fuv, rv, hsu, hsv]
          _ = (1 + F_BA * r_A) ^ (G.neighborFinset u).card := Finset.prod_const _
      simp only [Qv, αv, hsu, Bool.false_eq_true, ↓reduceIte, hprod_eq]
      have h1Fr : 1 ≤ 1 + F_BA * r_A := by have := mul_pos hFBA hrA; linarith
      have hpow_le : (1 + F_BA * r_A) ^ (G.neighborFinset u).card ≤ (1 + F_BA * r_A) ^ Δ_B :=
        pow_le_pow_right₀ h1Fr (hdegB u hsu)
      have hpow_sp : (1 + F_BA * r_A) ^ Δ_B = (1 + F_BA * r_A) ^ (Δ_B - 1) * (1 + F_BA * r_A) := by
        rw [← pow_succ]; congr 1; omega
      have hη_le_B : η ≤ ηB := min_le_right _ _
      calc (Q_B.card : ℝ) * bipartiteAlpha Δ_B Q_B.card F_BA r_B r_A *
            (1 + F_BA * r_A) ^ (G.neighborFinset u).card
        _ ≤ (Q_B.card : ℝ) * bipartiteAlpha Δ_B Q_B.card F_BA r_B r_A * (1 + F_BA * r_A) ^ Δ_B :=
            mul_le_mul_of_nonneg_left hpow_le (by unfold bipartiteAlpha; positivity)
        _ = 1 - ηB := by
            unfold bipartiteAlpha
            rw [hpow_sp]
            dsimp [ηB]
            field_simp
            ring
        _ ≤ 1 - η := by linarith
    · have hprod_eq :
          (∏ v ∈ G.neighborFinset u, (1 + Fuv u v * rv v)) =
            (1 + F_AB * r_B) ^ (G.neighborFinset u).card := by
        calc (∏ v ∈ G.neighborFinset u, (1 + Fuv u v * rv v))
          _ = ∏ _v ∈ G.neighborFinset u, (1 + F_AB * r_B) := by
              refine Finset.prod_congr rfl (fun v hv => ?_)
              have huv := (G.mem_neighborFinset u v).mp hv
              have hsv : sideA v = false := by
                have hne := hbip u v huv
                cases hsv' : sideA v <;> simp_all
              simp [Fuv, rv, hsu, hsv]
          _ = (1 + F_AB * r_B) ^ (G.neighborFinset u).card := Finset.prod_const _
      simp only [Qv, αv, hsu, ↓reduceIte, hprod_eq]
      have h1Fr : 1 ≤ 1 + F_AB * r_B := by have := mul_pos hFAB hrB; linarith
      have hpow_le : (1 + F_AB * r_B) ^ (G.neighborFinset u).card ≤ (1 + F_AB * r_B) ^ Δ_A :=
        pow_le_pow_right₀ h1Fr (hdegA u hsu)
      have hpow_sp : (1 + F_AB * r_B) ^ Δ_A = (1 + F_AB * r_B) ^ (Δ_A - 1) * (1 + F_AB * r_B) := by
        rw [← pow_succ]; congr 1; omega
      have hη_le_A : η ≤ ηA := min_le_left _ _
      calc (Q_A.card : ℝ) * bipartiteAlpha Δ_A Q_A.card F_AB r_A r_B *
            (1 + F_AB * r_B) ^ (G.neighborFinset u).card
        _ ≤ (Q_A.card : ℝ) * bipartiteAlpha Δ_A Q_A.card F_AB r_A r_B * (1 + F_AB * r_B) ^ Δ_A :=
            mul_le_mul_of_nonneg_left hpow_le (by unfold bipartiteAlpha; positivity)
        _ = 1 - ηA := by
            unfold bipartiteAlpha
            rw [hpow_sp]
            dsimp [ηA]
            field_simp
            ring
        _ ≤ 1 - η := by linarith

/-- **Theorem 6(b1) (General Strict Enhancement for All Degree-Asymmetric Bipartite Lattices `Δ_A > Δ_B ≥ 1`):**
Whenever `Δ_A > Δ_B ≥ 1`, `q ≥ 1`, and `F > 0`, there exist positive rational gauge parameters
`(r_A, r_B) ∈ ℚ_{>0}^2` with `q F r_A r_B < 1` such that
`min(α_A(r_A, r_B), α_B(r_A, r_B)) > α_c(Δ_A, q, F)`. -/
theorem bipartite_asymmetric_strict_enhancement {Δ_A Δ_B q : ℕ}
    (hΔB : 1 ≤ Δ_B) (hgt : Δ_B < Δ_A) (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F) :
    ∃ rA rB : ℚ,
      0 < rA ∧ 0 < rB ∧
      (q : ℝ) * F * (rA : ℝ) * (rB : ℝ) < 1 ∧
      alphaCrit Δ_A q F <
        min (bipartiteAlpha Δ_A q F (rA : ℝ) (rB : ℝ))
            (bipartiteAlpha Δ_B q F (rB : ℝ) (rA : ℝ)) := by
  have hΔA2 : 2 ≤ Δ_A := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hrs_pos, hval_ac, _⟩ := alphaCrit_isGreatest_treeGaugePhi hΔA2 hq hF
  set rs := rStar Δ_A q F
  have hac_pos : 0 < alphaCrit Δ_A q F := by rw [← hval_ac]; unfold treeGaugePhi; positivity
  -- Note `q * F * rs^2 ≤ 1` (`= 1` at `Δ_A = 2`, `< 1` at `Δ_A ≥ 3`).
  have hqFrs2_le1 : (q : ℝ) * F * rs ^ 2 ≤ 1 := by
    by_cases h2 : Δ_A = 2
    · subst h2
      unfold rs rStar
      have hsq : Real.sqrt ((q : ℝ) * F) ^ 2 = (q : ℝ) * F :=
        Real.sq_sqrt (le_of_lt (mul_pos hq_pos hF))
      field_simp
      linarith
    · exact le_of_lt (rStar_pos_and_quad (by omega) hq hF).2.2
  -- First exhibit the closed-form real pair `(rA_0, rB_0) = (rs, θ * rs)` with `θ = (2 + F * rs) / (2 + 2 * F * rs) ∈ (0, 1)`.
  set θ : ℝ := (2 + F * rs) / (2 + 2 * F * rs)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by positivity)]
    linarith [mul_pos hF hrs_pos]
  set rB0 : ℝ := θ * rs
  have hrB0_pos : 0 < rB0 := mul_pos hθ_pos hrs_pos
  have hrB0_lt_rs : rB0 < rs := by dsimp [rB0]; nlinarith
  have hprod0_lt1 : (q : ℝ) * F * rs * rB0 < 1 := by
    calc (q : ℝ) * F * rs * rB0
      _ = θ * ((q : ℝ) * F * rs ^ 2) := by dsimp [rB0]; ring
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left hqFrs2_le1 (le_of_lt hθ_pos)
      _ < 1 := by linarith
  have hαA0_gt : alphaCrit Δ_A q F < bipartiteAlpha Δ_A q F rs rB0 := by
    rw [← hval_ac]
    unfold treeGaugePhi bipartiteAlpha
    have hpow_lt : (1 + F * rB0) ^ (Δ_A - 1) < (1 + F * rs) ^ (Δ_A - 1) :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) (by omega)
    have hden_pos1 : 0 < (1 + (q : ℝ) * rs) * (1 + F * rB0) ^ (Δ_A - 1) := by positivity
    have hden_pos2 : 0 < (1 + (q : ℝ) * rs) * (1 + F * rs) ^ (Δ_A - 1) := by positivity
    rw [div_lt_div_iff₀ hden_pos2 hden_pos1]
    nlinarith [mul_pos hrs_pos (by positivity : 0 < 1 + (q : ℝ) * rs)]
  have hαB0_gt : alphaCrit Δ_A q F < bipartiteAlpha Δ_B q F rB0 rs := by
    rw [← hval_ac]
    unfold treeGaugePhi bipartiteAlpha
    -- Since `Δ_B ≤ Δ_A - 1`, `(1 + F rs)^{Δ_B - 1} * (1 + F rs) ≤ (1 + F rs)^{Δ_A - 1}`.
    have h1Frs : 1 ≤ 1 + F * rs := by linarith [mul_pos hF hrs_pos]
    have hexp_le : (Δ_B - 1) + 1 ≤ Δ_A - 1 := by omega
    have hpow_le : (1 + F * rs) ^ (Δ_B - 1) * (1 + F * rs) ≤ (1 + F * rs) ^ (Δ_A - 1) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h1Frs hexp_le
    -- Also `θ * (1 + F * rs) = 1 + F * rs / 2 > 1` and `1 + q * rB0 < 1 + q * rs`.
    have hθ_prod : θ * (1 + F * rs) = 1 + F * rs / 2 := by
      dsimp [θ]; field_simp
    have hdenA : 0 < (1 + (q : ℝ) * rs) * (1 + F * rs) ^ (Δ_A - 1) := by positivity
    have hdenB : 0 < (1 + (q : ℝ) * rB0) * (1 + F * rs) ^ (Δ_B - 1) := by positivity
    rw [div_lt_div_iff₀ hdenA hdenB]
    have hq_rB : 1 + (q : ℝ) * rB0 < 1 + (q : ℝ) * rs := by nlinarith
    -- Multiply out: `rs * (1 + q rB0) (1 + F rs)^{Δ_B - 1} < rs * (1 + q rs) (1 + F rs)^{Δ_B - 1}`
    -- while `rB0 * (1 + q rs) (1 + F rs)^{Δ_A - 1} ≥ θ * rs * (1 + q rs) (1 + F rs)^{Δ_B - 1} * (1 + F rs) = (1 + F rs / 2) * rs * (1 + q rs) (1 + F rs)^{Δ_B - 1}`!
    set P : ℝ := rs * (1 + (q : ℝ) * rs) * (1 + F * rs) ^ (Δ_B - 1)
    have hP_pos : 0 < P := by dsimp [P]; positivity
    have hlhs_lt : rs * ((1 + (q : ℝ) * rB0) * (1 + F * rs) ^ (Δ_B - 1)) < P := by
      dsimp [P]
      have hp : 0 < rs * (1 + F * rs) ^ (Δ_B - 1) := by positivity
      nlinarith
    have hrhs_ge : (1 + F * rs / 2) * P ≤
        rB0 * ((1 + (q : ℝ) * rs) * (1 + F * rs) ^ (Δ_A - 1)) := by
      calc (1 + F * rs / 2) * P
        _ = θ * (1 + F * rs) * (rs * (1 + (q : ℝ) * rs) * (1 + F * rs) ^ (Δ_B - 1)) := by
            rw [← hθ_prod]
        _ = rB0 * (1 + (q : ℝ) * rs) * ((1 + F * rs) ^ (Δ_B - 1) * (1 + F * rs)) := by
            dsimp [rB0]; ring
        _ ≤ rB0 * (1 + (q : ℝ) * rs) * (1 + F * rs) ^ (Δ_A - 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = rB0 * ((1 + (q : ℝ) * rs) * (1 + F * rs) ^ (Δ_A - 1)) := by ring
    nlinarith [mul_pos hF hrs_pos, hP_pos]
  -- Perturb `(rs, rB0)` into `ℚ × ℚ` using continuity of the four real conditions at `(rs, rB0)`!
  let Valid (p : ℝ × ℝ) : Prop :=
    0 < p.1 ∧ 0 < p.2 ∧
    (q : ℝ) * F * p.1 * p.2 < 1 ∧
    alphaCrit Δ_A q F < bipartiteAlpha Δ_A q F p.1 p.2 ∧
    alphaCrit Δ_A q F < bipartiteAlpha Δ_B q F p.2 p.1
  have hvalid0 : Valid (rs, rB0) := ⟨hrs_pos, hrB0_pos, hprod0_lt1, hαA0_gt, hαB0_gt⟩
  -- Open neighborhood around `(rs, rB0)` inside `(0, ∞) × (0, ∞)`:
  let U_pos : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2}
  have hU_open : IsOpen U_pos :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hcont_prod : Continuous (fun p : ℝ × ℝ => (q : ℝ) * F * p.1 * p.2) := by fun_prop
  have hcont_A : ContinuousOn (fun p : ℝ × ℝ => bipartiteAlpha Δ_A q F p.1 p.2) U_pos := by
    unfold bipartiteAlpha
    refine ContinuousOn.div continuousOn_fst ?_ ?_
    · exact ((continuousOn_const.add (continuousOn_const.mul continuousOn_fst)).mul
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_snd)).pow (Δ_A - 1)))
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      positivity
  have hcont_B : ContinuousOn (fun p : ℝ × ℝ => bipartiteAlpha Δ_B q F p.2 p.1) U_pos := by
    unfold bipartiteAlpha
    refine ContinuousOn.div continuousOn_snd ?_ ?_
    · exact ((continuousOn_const.add (continuousOn_const.mul continuousOn_snd)).mul
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_fst)).pow (Δ_B - 1)))
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      positivity
  let W_set : Set (ℝ × ℝ) :=
    U_pos ∩ {p | (q : ℝ) * F * p.1 * p.2 < 1} ∩
      {p | alphaCrit Δ_A q F < bipartiteAlpha Δ_A q F p.1 p.2} ∩
      {p | alphaCrit Δ_A q F < bipartiteAlpha Δ_B q F p.2 p.1}
  have hW_open : IsOpen W_set := by
    have ho1 : IsOpen (U_pos ∩ {p | (q : ℝ) * F * p.1 * p.2 < 1}) :=
      hU_open.inter (isOpen_lt hcont_prod continuous_const)
    have ho2 : IsOpen (U_pos ∩ {p | alphaCrit Δ_A q F < bipartiteAlpha Δ_A q F p.1 p.2}) :=
      hcont_A.isOpen_inter_preimage hU_open isOpen_Ioi
    have ho3 : IsOpen (U_pos ∩ {p | alphaCrit Δ_A q F < bipartiteAlpha Δ_B q F p.2 p.1}) :=
      hcont_B.isOpen_inter_preimage hU_open isOpen_Ioi
    have heq : W_set =
        (U_pos ∩ {p | (q : ℝ) * F * p.1 * p.2 < 1}) ∩
        (U_pos ∩ {p | alphaCrit Δ_A q F < bipartiteAlpha Δ_A q F p.1 p.2}) ∩
        (U_pos ∩ {p | alphaCrit Δ_A q F < bipartiteAlpha Δ_B q F p.2 p.1}) := by
      ext p; simp [W_set]; tauto
    rw [heq]
    exact (ho1.inter ho2).inter ho3
  have hmem0 : (rs, rB0) ∈ W_set := by
    simp [W_set, U_pos, hrs_pos, hrB0_pos, hprod0_lt1, hαA0_gt, hαB0_gt]
  -- Pick a product box `(Ioo a1 b1) ×ˢ (Ioo a2 b2) ⊆ W_set` around `(rs, rB0)` and apply `exists_rat_btwn`!
  rw [Metric.isOpen_iff] at hW_open
  obtain ⟨ε, hε, hball⟩ := hW_open (rs, rB0) hmem0
  obtain ⟨rA, hrA1, hrA2⟩ := exists_rat_btwn (by linarith : rs - ε / 2 < rs + ε / 2)
  obtain ⟨rB, hrB1, hrB2⟩ := exists_rat_btwn (by linarith : rB0 - ε / 2 < rB0 + ε / 2)
  have hin_ball : ((rA : ℝ), (rB : ℝ)) ∈ Metric.ball (rs, rB0) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hmemQ := hball hin_ball
  simp only [W_set, U_pos, Set.mem_inter_iff, Set.mem_ofPred_eq] at hmemQ
  obtain ⟨⟨⟨⟨hrA_pos, hrB_pos⟩, hprodQ⟩, hAQ⟩, hBQ⟩ := hmemQ
  exact ⟨rA, rB, by exact_mod_cast hrA_pos, by exact_mod_cast hrB_pos, hprodQ, lt_min hAQ hBQ⟩

/-- **Theorem 6(b2) (Concrete Rational Enhancement Certificates for `CuO_2` Lieb, Dice, and Heavy-Hex):**
Explicit rational gauge pairs `(r_A, r_B)` with `q r_A r_B < 1` certifying strict uniform bidisk
enhancements over `α_c(Δ_A, q, 1)`:
1. **`CuO_2` Lieb `(4, 2)` at `q = 3, F = 1`:** `(r_A, r_B) = (1873/3641, 125/462)` yields
   `min(α_A, α_B) > (13474 / 10000) * α_c(4, 3, 1)` (`> +34.74%`);
2. **`CuO_2` Lieb `(4, 2)` at `q = 2, F = 1`:** `(r_A, r_B) = (2497/4073, 826/2601)` yields
   `min(α_A, α_B) > (14065 / 10000) * α_c(4, 2, 1)` (`> +40.65%`);
3. **Dice `(6, 3)` at `q = 3, F = 1`:** `(r_A, r_B) = (1030/3481, 709/3983)` yields
   `min(α_A, α_B) > (13422 / 10000) * α_c(6, 3, 1)` (`> +34.22%`);
4. **Heavy-Hex `(3, 2)` at `q = 3, F = 1`:** `α_c(3, 3, 1) = 3 / 32` and
   `(r_A, r_B) = (61/113, 995/2788)` yields `min(α_A, α_B) > (11939 / 10000) * α_c(3, 3, 1)` (`> +19.39%`). -/
theorem bipartite_lieb_dice_heavyhex_certificates :
    -- 1. CuO2 Lieb (4, 2), q = 3, F = 1 (> +34.74%)
    ((3 : ℝ) * (1873 / 3641 : ℝ) * (125 / 462 : ℝ) < 1 ∧
      (13474 / 10000 : ℝ) * alphaCrit 4 3 1 <
        min (bipartiteAlpha 4 3 1 (1873 / 3641 : ℝ) (125 / 462 : ℝ))
            (bipartiteAlpha 2 3 1 (125 / 462 : ℝ) (1873 / 3641 : ℝ))) ∧
    -- 2. CuO2 Lieb (4, 2), q = 2, F = 1 (> +40.65%)
    ((2 : ℝ) * (2497 / 4073 : ℝ) * (826 / 2601 : ℝ) < 1 ∧
      (14065 / 10000 : ℝ) * alphaCrit 4 2 1 <
        min (bipartiteAlpha 4 2 1 (2497 / 4073 : ℝ) (826 / 2601 : ℝ))
            (bipartiteAlpha 2 2 1 (826 / 2601 : ℝ) (2497 / 4073 : ℝ))) ∧
    -- 3. Dice (6, 3), q = 3, F = 1 (> +34.22%)
    ((3 : ℝ) * (1030 / 3481 : ℝ) * (709 / 3983 : ℝ) < 1 ∧
      (13422 / 10000 : ℝ) * alphaCrit 6 3 1 <
        min (bipartiteAlpha 6 3 1 (1030 / 3481 : ℝ) (709 / 3983 : ℝ))
            (bipartiteAlpha 3 3 1 (709 / 3983 : ℝ) (1030 / 3481 : ℝ))) ∧
    -- 4. Heavy-Hex (3, 2), q = 3, F = 1 (exact alphaCrit = 3/32, > +19.39%)
    (alphaCrit 3 3 1 = 3 / 32 ∧
      (3 : ℝ) * (61 / 113 : ℝ) * (995 / 2788 : ℝ) < 1 ∧
      (11939 / 10000 : ℝ) * alphaCrit 3 3 1 <
        min (bipartiteAlpha 3 3 1 (61 / 113 : ℝ) (995 / 2788 : ℝ))
            (bipartiteAlpha 2 3 1 (995 / 2788 : ℝ) (61 / 113 : ℝ))) := by
  -- Helper clean bracket lemma with explicit `0 ≤ r_hi`!
  have hbr : ∀ (Δ q : ℕ), 3 ≤ Δ → 1 ≤ q → ∀ (r_lo r_hi ub : ℝ),
      0 < r_lo → 0 < r_hi →
      (q : ℝ) * ((Δ : ℝ) - 1) * r_lo ^ 2 + ((Δ : ℝ) - 2) * r_lo < 1 →
      1 < (q : ℝ) * ((Δ : ℝ) - 1) * r_hi ^ 2 + ((Δ : ℝ) - 2) * r_hi →
      r_hi / ((1 + (q : ℝ) * r_lo) * (1 + r_lo) ^ (Δ - 1)) ≤ ub →
      alphaCrit Δ q 1 < ub := by
    intro Δ q hΔ hq r_lo r_hi ub hr_lo hr_hi hlo hhi hub
    obtain ⟨hrs_pos, hquad, _⟩ := rStar_pos_and_quad hΔ hq zero_lt_one
    set rs := rStar Δ q 1
    have hquad1 : (q : ℝ) * ((Δ : ℝ) - 1) * rs ^ 2 + ((Δ : ℝ) - 2) * rs = 1 := by
      simpa using hquad
    have hA_pos : 0 < (q : ℝ) * ((Δ : ℝ) - 1) := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      nlinarith
    have hB_pos : 0 < (Δ : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have hrs_gt : r_lo < rs := by
      by_contra hle
      simp only [not_lt] at hle
      have hsq : rs ^ 2 ≤ r_lo ^ 2 := pow_le_pow_left₀ (le_of_lt hrs_pos) hle 2
      nlinarith
    have hrs_lt : rs < r_hi := by
      by_contra hge
      simp only [not_lt] at hge
      have hsq : r_hi ^ 2 ≤ rs ^ 2 := pow_le_pow_left₀ (le_of_lt hr_hi) hge 2
      nlinarith
    have hac_eq : alphaCrit Δ q 1 = rs / ((1 + (q : ℝ) * rs) * (1 + 1 * rs) ^ (Δ - 1)) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hΔ; rfl
    rw [hac_eq, one_mul]
    have hden_lt : (1 + (q : ℝ) * r_lo) * (1 + r_lo) ^ (Δ - 1) <
        (1 + (q : ℝ) * rs) * (1 + rs) ^ (Δ - 1) := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have h1 : 1 + (q : ℝ) * r_lo < 1 + (q : ℝ) * rs := by nlinarith
      have h2 : (1 + r_lo) ^ (Δ - 1) < (1 + rs) ^ (Δ - 1) :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
      exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
    exact lt_of_lt_of_le
      (lt_trans (div_lt_div_of_pos_right hrs_lt (by positivity))
        (div_lt_div_of_pos_left hr_hi (by positivity) hden_lt)) hub
  -- Exact evaluation `alphaCrit 3 3 1 = 3 / 32` (`rStar 3 3 1 = 1 / 3`).
  have hac33 : alphaCrit 3 3 1 = 3 / 32 := by
    have hr33 : rStar 3 3 1 = 1 / 3 := by
      unfold rStar
      dsimp only
      have hb2 : ((((0 : ℕ) : ℝ) + 1) * 1) ^ 2 + 4 * ((3 : ℕ) * (((0 : ℕ) : ℝ) + 2) * 1) = (5 : ℝ) ^ 2 := by
        norm_num
      rw [hb2, Real.sqrt_sq (by norm_num)]
      norm_num
    change rStar 3 3 1 / ((1 + (3 : ℝ) * rStar 3 3 1) * (1 + 1 * rStar 3 3 1) ^ 2) = 3 / 32
    rw [hr33]
    norm_num
  -- Upper bounds on `alphaCrit 4 3 1`, `alphaCrit 4 2 1`, `alphaCrit 6 3 1`:
  have hac43 : alphaCrit 4 3 1 < (120127 / 500000 : ℝ) /
      ((1 + 3 * (240253 / 1000000 : ℝ)) * (1 + (240253 / 1000000 : ℝ)) ^ 3) :=
    hbr 4 3 (by decide) (by decide) (240253 / 1000000) (120127 / 500000) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hac42 : alphaCrit 4 2 1 < (68573 / 250000 : ℝ) /
      ((1 + 2 * (274291 / 1000000 : ℝ)) * (1 + (274291 / 1000000 : ℝ)) ^ 3) :=
    hbr 4 2 (by decide) (by decide) (274291 / 1000000) (68573 / 250000) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hac63 : alphaCrit 6 3 1 < (7863 / 50000 : ℝ) /
      ((1 + 3 * (157259 / 1000000 : ℝ)) * (1 + (157259 / 1000000 : ℝ)) ^ 5) :=
    hbr 6 3 (by decide) (by decide) (157259 / 1000000) (7863 / 50000) _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  unfold bipartiteAlpha
  refine ⟨⟨by norm_num, lt_min (by linarith [hac43, show (13474 / 10000 : ℝ) *
      ((120127 / 500000 : ℝ) / ((1 + 3 * (240253 / 1000000 : ℝ)) * (1 + (240253 / 1000000 : ℝ)) ^ 3)) <
      (1873 / 3641 : ℝ) / ((1 + (3 : ℕ) * (1873 / 3641 : ℝ)) * (1 + 1 * (125 / 462 : ℝ)) ^ (4 - 1)) by norm_num])
    (by linarith [hac43, show (13474 / 10000 : ℝ) *
      ((120127 / 500000 : ℝ) / ((1 + 3 * (240253 / 1000000 : ℝ)) * (1 + (240253 / 1000000 : ℝ)) ^ 3)) <
      (125 / 462 : ℝ) / ((1 + (3 : ℕ) * (125 / 462 : ℝ)) * (1 + 1 * (1873 / 3641 : ℝ)) ^ (2 - 1)) by norm_num])⟩,
    ⟨by norm_num, lt_min (by linarith [hac42, show (14065 / 10000 : ℝ) *
      ((68573 / 250000 : ℝ) / ((1 + 2 * (274291 / 1000000 : ℝ)) * (1 + (274291 / 1000000 : ℝ)) ^ 3)) <
      (2497 / 4073 : ℝ) / ((1 + (2 : ℕ) * (2497 / 4073 : ℝ)) * (1 + 1 * (826 / 2601 : ℝ)) ^ (4 - 1)) by norm_num])
    (by linarith [hac42, show (14065 / 10000 : ℝ) *
      ((68573 / 250000 : ℝ) / ((1 + 2 * (274291 / 1000000 : ℝ)) * (1 + (274291 / 1000000 : ℝ)) ^ 3)) <
      (826 / 2601 : ℝ) / ((1 + (2 : ℕ) * (826 / 2601 : ℝ)) * (1 + 1 * (2497 / 4073 : ℝ)) ^ (2 - 1)) by norm_num])⟩,
    ⟨by norm_num, lt_min (by linarith [hac63, show (13422 / 10000 : ℝ) *
      ((7863 / 50000 : ℝ) / ((1 + 3 * (157259 / 1000000 : ℝ)) * (1 + (157259 / 1000000 : ℝ)) ^ 5)) <
      (1030 / 3481 : ℝ) / ((1 + (3 : ℕ) * (1030 / 3481 : ℝ)) * (1 + 1 * (709 / 3983 : ℝ)) ^ (6 - 1)) by norm_num])
    (by linarith [hac63, show (13422 / 10000 : ℝ) *
      ((7863 / 50000 : ℝ) / ((1 + 3 * (157259 / 1000000 : ℝ)) * (1 + (157259 / 1000000 : ℝ)) ^ 5)) <
      (709 / 3983 : ℝ) / ((1 + (3 : ℕ) * (709 / 3983 : ℝ)) * (1 + 1 * (1030 / 3481 : ℝ)) ^ (3 - 1)) by norm_num])⟩,
    ⟨hac33, by norm_num, by rw [hac33]; norm_num⟩⟩

/-- **Theorem 6(b3) (Quantified Finite-Graph Zero-Free Bidisk Corollary for Degree Classes
`(4, 2)`, `(6, 3)`, and `(3, 2)`):**
Applies `bipartite_bidisk_zero_free` with each of the four certified rational gauge pairs `(r_A, r_B)`
from `bipartite_lieb_dice_heavyhex_certificates` (`CuO_2` Lieb `(4, 2)` at `q = 3, 2`; Dice `(6, 3)`
at `q = 3`; Heavy-Hex `(3, 2)` at `q = 3`, all at `F = 1`) to every finite bipartite graph `G`
satisfying the corresponding sublattice degree bounds together with symmetric couplings
(`IsSymmetricCoupling W`), dissipativity (`IsDissipativeCoupling G W`, i.e., `‖W u v c c'‖ ≤ 1`
on edges of `G`), and unit Mayer row-sum cap (`∑_{c'} ‖1 - W u v c c'‖ ≤ 1` on edges of `G`),
proving simultaneously that the certified closed bidisk strictly beats `gain * α_c(Δ_A, q, 1)` on
both sublattices and that `‖Ξ_G(V; λ, W)‖ ≥ η^{|V|} > 0` (`Ξ_G ≠ 0`) across the entire closed
bidisk. -/
theorem bipartite_lieb_dice_heavyhex_zero_free {V : Type} [Fintype V] [DecidableEq V]
    {Δ_A Δ_B q : ℕ} {gain r_A r_B : ℝ}
    (hcase :
      (Δ_A = 4 ∧ Δ_B = 2 ∧ q = 3 ∧ gain = 13474 / 10000 ∧ r_A = 1873 / 3641 ∧ r_B = 125 / 462) ∨
      (Δ_A = 4 ∧ Δ_B = 2 ∧ q = 2 ∧ gain = 14065 / 10000 ∧ r_A = 2497 / 4073 ∧ r_B = 826 / 2601) ∨
      (Δ_A = 6 ∧ Δ_B = 3 ∧ q = 3 ∧ gain = 13422 / 10000 ∧ r_A = 1030 / 3481 ∧ r_B = 709 / 3983) ∨
      (Δ_A = 3 ∧ Δ_B = 2 ∧ q = 3 ∧ gain = 11939 / 10000 ∧ r_A = 61 / 113 ∧ r_B = 995 / 2788))
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (sideA : V → Bool) (hbip : ∀ u v, G.Adj u v → sideA u ≠ sideA v)
    (hdegA : ∀ a, sideA a = true → G.degree a ≤ Δ_A)
    (hdegB : ∀ b, sideA b = false → G.degree b ≤ Δ_B)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (hDiss : IsDissipativeCoupling G W)
    (hMayer : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, ‖1 - W u v c c'‖ ≤ 1)
    (hlamA : ∀ a c, sideA a = true → ‖lam a c‖ ≤ bipartiteAlpha Δ_A q 1 r_A r_B)
    (hlamB : ∀ b c, sideA b = false → ‖lam b c‖ ≤ bipartiteAlpha Δ_B q 1 r_B r_A) :
    gain * alphaCrit Δ_A q 1 <
        min (bipartiteAlpha Δ_A q 1 r_A r_B) (bipartiteAlpha Δ_B q 1 r_B r_A) ∧
      let η := min ((1 - (q : ℝ) * r_A * r_B) / (1 + (q : ℝ) * r_A))
                   ((1 - (q : ℝ) * r_A * r_B) / (1 + (q : ℝ) * r_B))
      0 < η ∧
        η ^ Fintype.card V ≤ ‖grandPartition G Finset.univ lam W hW‖ ∧
        grandPartition G Finset.univ lam W hW ≠ 0 := by
  obtain ⟨⟨hprod1, hgain1⟩, ⟨hprod2, hgain2⟩, ⟨hprod3, hgain3⟩, ⟨_, hprod4, hgain4⟩⟩ :=
    bipartite_lieb_dice_heavyhex_certificates
  rcases hcase with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨hgain1, ?_⟩
    simpa [Finset.card_univ, Fintype.card_fin] using
      bipartite_bidisk_zero_free G sideA hbip (by decide : 1 ≤ 4) (by decide : 1 ≤ 2)
        hdegA hdegB (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        zero_lt_one zero_lt_one (by norm_num) (by norm_num)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod1)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod1)
        lam W hW hDiss
        (fun a b hab _ c _ => by simpa using hMayer a b hab c)
        (fun b a hba _ c _ => by simpa using hMayer b a hba c)
        (fun a c ha _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamA a c ha)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)
        (fun b c hb _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamB b c hb)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)
  · refine ⟨hgain2, ?_⟩
    simpa [Finset.card_univ, Fintype.card_fin] using
      bipartite_bidisk_zero_free G sideA hbip (by decide : 1 ≤ 4) (by decide : 1 ≤ 2)
        hdegA hdegB (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2))
        zero_lt_one zero_lt_one (by norm_num) (by norm_num)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod2)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod2)
        lam W hW hDiss
        (fun a b hab _ c _ => by simpa using hMayer a b hab c)
        (fun b a hba _ c _ => by simpa using hMayer b a hba c)
        (fun a c ha _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamA a c ha)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)
        (fun b c hb _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamB b c hb)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)
  · refine ⟨hgain3, ?_⟩
    simpa [Finset.card_univ, Fintype.card_fin] using
      bipartite_bidisk_zero_free G sideA hbip (by decide : 1 ≤ 6) (by decide : 1 ≤ 3)
        hdegA hdegB (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        zero_lt_one zero_lt_one (by norm_num) (by norm_num)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod3)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod3)
        lam W hW hDiss
        (fun a b hab _ c _ => by simpa using hMayer a b hab c)
        (fun b a hba _ c _ => by simpa using hMayer b a hba c)
        (fun a c ha _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamA a c ha)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)
        (fun b c hb _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamB b c hb)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)
  · refine ⟨hgain4, ?_⟩
    simpa [Finset.card_univ, Fintype.card_fin] using
      bipartite_bidisk_zero_free G sideA hbip (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
        hdegA hdegB (Finset.univ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3))
        zero_lt_one zero_lt_one (by norm_num) (by norm_num)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod4)
        (by simpa [Finset.card_univ, Fintype.card_fin] using hprod4)
        lam W hW hDiss
        (fun a b hab _ c _ => by simpa using hMayer a b hab c)
        (fun b a hba _ c _ => by simpa using hMayer b a hba c)
        (fun a c ha _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamA a c ha)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)
        (fun b c hb _ => by simpa [Finset.card_univ, Fintype.card_fin] using hlamB b c hb)
        (fun _ c _ hc => absurd (Finset.mem_univ c) hc)

end MultiSpeciesLatticeGas

