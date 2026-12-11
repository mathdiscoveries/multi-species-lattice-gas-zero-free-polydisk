/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MultiSpeciesLatticeGas.Defs

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 1: Site-Multiaffine Deletion–Damping Recursion & Single-Site Rescaling Ratio

Proves Theorem 1(1) (`grandPartition_erase_add_damped`) and Theorem 1(2)
(`pinnedOccupationRatio_one_add_sum` and `grandPartition_update_site_ratio`) directly from the
configuration-sum definition of `grandPartition` on any finite simple graph `G`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace MultiSpeciesLatticeGas

/-- Helper edge weight lifted to `Sym2 V` under `IsSymmetricCoupling W`. -/
noncomputable def edgeLiftWeight {V : Type} {q : ℕ}
    (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W)
    (σ : V → Option (Fin q)) (e : Sym2 V) : ℂ :=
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
        (σ v) rfl (fun c' => hW u v c c'))⟩ e

/-- `grandPartition` depends on `lam` only at vertices in `S`. -/
theorem grandPartition_congr_lam {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {lam₁ lam₂ : V → Fin q → ℂ} (hlam : ∀ v ∈ S, ∀ c, lam₁ v c = lam₂ v c)
    (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) :
    grandPartition G S lam₁ W hW = grandPartition G S lam₂ W hW := by
  unfold grandPartition
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs with hsupp
  · congr 1
    refine Finset.prod_congr rfl (fun v hv => ?_)
    cases σ v with
    | none => rfl
    | some c => exact hlam v hv c
  · rfl

/-- On the empty active site set `∅`, `grandPartition` equals `1`. -/
theorem grandPartition_empty {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) :
    grandPartition G ∅ lam W hW = 1 := by
  unfold grandPartition
  let σ₀ : V → Option (Fin q) := fun _ => none
  have h1 := Finset.sum_eq_single (s := Finset.univ) (a := σ₀)
    (f := fun σ : V → Option (Fin q) =>
      if (∀ v, v ∉ (∅ : Finset V) → σ v = none) then
        (∏ v ∈ (∅ : Finset V), match σ v with | none => 1 | some c => lam v c) *
        (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW σ e)
      else 0)
    (fun σ _ hne => by
      have hnot : ¬ (∀ v, v ∉ (∅ : Finset V) → σ v = none) := by
        intro hall
        apply hne
        funext v
        exact hall v (Finset.notMem_empty v)
      exact if_neg hnot)
    (fun hmem => absurd (Finset.mem_univ σ₀) hmem)
  refine Eq.trans h1 ?_
  rw [if_pos (fun _ _ => rfl)]
  simp only [Finset.prod_empty, one_mul]
  refine Finset.prod_eq_one (fun e _ => ?_)
  induction e using Sym2.ind with
  | _ x y => rfl

/-- At zero site fugacities on `S`, `grandPartition` equals `1`. -/
theorem grandPartition_zero_lam {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) :
    grandPartition G S (fun _ _ => 0) W hW = 1 := by
  unfold grandPartition
  let σ₀ : V → Option (Fin q) := fun _ => none
  have h1 := Finset.sum_eq_single (s := Finset.univ) (a := σ₀)
    (f := fun σ : V → Option (Fin q) =>
      if (∀ v, v ∉ S → σ v = none) then
        (∏ v ∈ S, match σ v with | none => (1 : ℂ) | some _ => 0) *
        (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW σ e)
      else 0)
    (fun σ _ hne => by
      split_ifs with hsupp
      · have hex : ∃ v ∈ S, ∃ c, σ v = some c := by
          by_contra hall
          push_neg at hall
          apply hne
          funext v
          by_cases hv : v ∈ S
          · cases hσ : σ v with
            | none => rfl
            | some c => exact absurd hσ (hall v hv c)
          · exact hsupp v hv
        obtain ⟨v, hv, c, hσv⟩ := hex
        have hzero : (∏ x ∈ S, match σ x with | none => (1 : ℂ) | some _ => 0) = 0 := by
          refine Finset.prod_eq_zero hv ?_
          simp [hσv]
        exact mul_eq_zero_of_left hzero _
      · rfl)
    (fun hmem => absurd (Finset.mem_univ σ₀) hmem)
  refine Eq.trans h1 ?_
  rw [if_pos (fun _ _ => rfl)]
  simp only [σ₀, Finset.prod_const_one, one_mul]
  refine Finset.prod_eq_one (fun e _ => ?_)
  induction e using Sym2.ind with
  | _ x y => rfl

private lemma prod_edgeFinset_update_some {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W)
    {u : V} (c : Fin q) {τ : V → Option (Fin q)}
    (hτ : ∀ v, v ∉ S.erase u → τ v = none) :
    (∏ v ∈ S.erase u, match τ v with | none => (1 : ℂ) | some c' => lam v c') *
      (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW (Function.update τ u (some c)) e) =
    (∏ v ∈ S.erase u,
        match τ v with | none => (1 : ℂ) | some c' => dampedFugacity G u c lam W v c') *
      (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW τ e) := by
  classical
  have hτu : τ u = none := hτ u (Finset.notMem_erase u S)
  -- Split `G.edgeFinset` into edges incident to `u` (`u ∈ e`) and non-incident edges (`u ∉ e`).
  have hsplit_upd := (Finset.prod_filter_mul_prod_filter_not G.edgeFinset (fun e => u ∈ e)
    (fun e => edgeLiftWeight W hW (Function.update τ u (some c)) e)).symm
  have hsplit_tau := (Finset.prod_filter_mul_prod_filter_not G.edgeFinset (fun e => u ∈ e)
    (fun e => edgeLiftWeight W hW τ e)).symm
  -- Non-incident edges agree identically between `Function.update τ u (some c)` and `τ`.
  have hnoninc :
      (∏ e ∈ G.edgeFinset.filter (fun e => u ∉ e),
        edgeLiftWeight W hW (Function.update τ u (some c)) e) =
      (∏ e ∈ G.edgeFinset.filter (fun e => u ∉ e), edgeLiftWeight W hW τ e) := by
    refine Finset.prod_congr rfl (fun e he => ?_)
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxu : x ≠ u := fun h => he.2 (h ▸ Sym2.mem_mk_left x y)
      have hyu : y ≠ u := fun h => he.2 (h ▸ Sym2.mem_mk_right x y)
      simp [edgeLiftWeight, siteBondWeight, Function.update_of_ne hxu, Function.update_of_ne hyu]
  -- Incident edges under `τ` all evaluate to `1` because `τ u = none`.
  have hinc_tau :
      (∏ e ∈ G.edgeFinset.filter (fun e => u ∈ e), edgeLiftWeight W hW τ e) = 1 := by
    refine Finset.prod_eq_one (fun e he => ?_)
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · simp [edgeLiftWeight, siteBondWeight, hτu]
      · simp [edgeLiftWeight, siteBondWeight, hτu]
  -- Biject `{e ∈ G.edgeFinset | u ∈ e}` with `G.neighborFinset u` via `v ↦ s(u, v)`.
  have hinc_bij :
      (∏ e ∈ G.edgeFinset.filter (fun e => u ∈ e),
        edgeLiftWeight W hW (Function.update τ u (some c)) e) =
      (∏ v ∈ G.neighborFinset u,
        match τ v with | none => (1 : ℂ) | some c' => W u v c c') := by
    symm
    refine Finset.prod_bij (fun v _ => s(u, v)) ?_ ?_ ?_ ?_
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨hv, Sym2.mem_mk_left u v⟩
    · intro v₁ _ v₂ _ hseq
      rcases Sym2.eq_iff.mp hseq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rfl
    · intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rcases Sym2.mem_iff.mp he.2 with rfl | rfl
        · exact ⟨y, (G.mem_neighborFinset u y).mpr he.1, rfl⟩
        · exact ⟨x, (G.mem_neighborFinset u x).mpr he.1.symm, Sym2.eq_swap⟩
    · intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      have hvu : v ≠ u := G.ne_of_adj hv.symm
      simp only [edgeLiftWeight, Sym2.lift_mk, siteBondWeight, Function.update_self,
        Function.update_of_ne hvu]
      cases τ v <;> rfl
  -- Restrict `G.neighborFinset u` to `S.erase u` since `τ v = none` outside `S.erase u`.
  have hnbr_restrict :
      (∏ v ∈ G.neighborFinset u,
        match τ v with | none => (1 : ℂ) | some c' => W u v c c') =
      (∏ v ∈ S.erase u,
        if G.Adj u v then (match τ v with | none => (1 : ℂ) | some c' => W u v c c') else 1) := by
    rw [← Finset.prod_filter]
    symm
    refine Finset.prod_subset ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv
      exact (G.mem_neighborFinset u v).mpr hv.2
    · intro v hv_nb hvnot
      rw [Finset.mem_filter] at hvnot
      by_cases hmem : v ∈ S.erase u
      · exact absurd ⟨hmem, (G.mem_neighborFinset u v).mp hv_nb⟩ hvnot
      · simp [hτ v hmem]
  -- Combine site factors on `S.erase u` with the neighbor damping factors.
  have hsite_merge :
      (∏ v ∈ S.erase u, match τ v with | none => (1 : ℂ) | some c' => lam v c') *
      (∏ v ∈ S.erase u,
        if G.Adj u v then (match τ v with | none => (1 : ℂ) | some c' => W u v c c') else 1) =
      (∏ v ∈ S.erase u,
        match τ v with | none => (1 : ℂ) | some c' => dampedFugacity G u c lam W v c') := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    unfold dampedFugacity
    cases τ v with
    | none => simp
    | some c' =>
      by_cases hadj : G.Adj u v <;> simp [hadj, mul_comm]
  rw [hsplit_upd, hsplit_tau, hinc_tau, one_mul, hnoninc, hinc_bij, hnbr_restrict]
  rw [← mul_assoc, hsite_merge]

/-- **Theorem 1(1) (Site-Multiaffine Deletion–Damping Recursion):**
For every active site `u ∈ S`, conditioning on `σ(u) ∈ {none} ∪ {some c | c : Fin q}` decomposes
`Ξ_G(S; λ, W)` into the deleted-site sum `Ξ_G(S \ {u}; λ, W)` plus the species-weighted sum of
neighbor-damped partition functions `∑_c λ_{u, c} Ξ_G(S \ {u}; λ^{(u, c, W)}, W)`. -/
theorem grandPartition_erase_add_damped {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {u : V} (hu : u ∈ S)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) :
    grandPartition G S lam W hW =
      grandPartition G (S.erase u) lam W hW +
        ∑ c : Fin q, lam u c * grandPartition G (S.erase u) (dampedFugacity G u c lam W) W hW := by
  classical
  have hdef : ∀ (T : Finset V) (μ : V → Fin q → ℂ),
      grandPartition G T μ W hW =
        ∑ σ : V → Option (Fin q),
          if (∀ v, v ∉ T → σ v = none) then
            (∏ v ∈ T, match σ v with | none => (1 : ℂ) | some c => μ v c) *
            (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW σ e)
          else 0 := fun _ _ => rfl
  rw [hdef S lam, hdef (S.erase u) lam]
  let wtS (σ : V → Option (Fin q)) : ℂ :=
    (∏ v ∈ S, match σ v with | none => (1 : ℂ) | some c => lam v c) *
    (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW σ e)
  have hpart :
      (∑ σ : V → Option (Fin q), if (∀ v, v ∉ S → σ v = none) then wtS σ else 0) =
      ∑ o : Option (Fin q), ∑ σ : V → Option (Fin q),
        if σ u = o ∧ (∀ v, v ∉ S → σ v = none) then wtS σ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have h1 : (∑ o : Option (Fin q),
        if σ u = o ∧ (∀ v, v ∉ S → σ v = none) then wtS σ else 0) =
      (∑ o : Option (Fin q),
        if o = σ u then (if ∀ v, v ∉ S → σ v = none then wtS σ else 0) else 0) := by
      refine Finset.sum_congr rfl (fun o _ => ?_)
      by_cases ho : o = σ u
      · subst ho; simp
      · have hne : σ u ≠ o := Ne.symm ho; simp [ho, hne]
    rw [h1]
    simp
  change (∑ σ : V → Option (Fin q), if (∀ v, v ∉ S → σ v = none) then wtS σ else 0) = _
  rw [hpart, Fintype.sum_option]
  congr 1
  · -- Vacancy slice `o = none` matches `S.erase u`.
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hiff : (σ u = none ∧ ∀ v, v ∉ S → σ v = none) ↔ (∀ v, v ∉ S.erase u → σ v = none) := by
      constructor
      · rintro ⟨hσu, hsupp⟩ v hv
        rw [Finset.mem_erase] at hv
        by_cases hvu : v = u
        · exact hvu ▸ hσu
        · exact hsupp v (fun hvs => hv ⟨hvu, hvs⟩)
      · intro hsupp
        refine ⟨hsupp u (Finset.notMem_erase u S), fun v hvs => ?_⟩
        exact hsupp v (fun hmem => hvs (Finset.mem_of_mem_erase hmem))
    by_cases hcond : ∀ v, v ∉ S.erase u → σ v = none
    · rw [if_pos (hiff.mpr hcond), if_pos hcond]
      dsimp [wtS]
      rw [← Finset.mul_prod_erase S _ hu, (hiff.mpr hcond).1, one_mul]
    · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
  · -- Occupied slices `o = some c` match `lam u c * grandPartition G (S.erase u) dampedFugacity`.
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hdef (S.erase u) (dampedFugacity G u c lam W), Finset.mul_sum]
    simp_rw [mul_ite, mul_zero]
    let φ : (V → Option (Fin q)) → (V → Option (Fin q)) := fun τ => Function.update τ u (some c)
    let ψ : (V → Option (Fin q)) → (V → Option (Fin q)) := fun σ => Function.update σ u none
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun τ _ => φ τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter] at hτ ⊢
      refine ⟨Finset.mem_univ _, Function.update_self u (some c) τ, fun v hvs => ?_⟩
      have hvu : v ≠ u := fun h => hvs (h ▸ hu)
      dsimp [φ]
      rw [Function.update_of_ne hvu]
      exact hτ.2 v (fun hmem => hvs (Finset.mem_of_mem_erase hmem))
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [Finset.mem_filter] at hτ₁ hτ₂
      funext v
      by_cases hvu : v = u
      · subst hvu
        rw [hτ₁.2 v (Finset.notMem_erase v S), hτ₂.2 v (Finset.notMem_erase v S)]
      · have h := congrFun heq v
        simpa [φ, Function.update_of_ne hvu] using h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨ψ σ, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
        by_cases hvu : v = u
        · subst hvu; simp [ψ]
        · rw [Finset.mem_erase] at hv
          simp only [ψ, Function.update_of_ne hvu]
          exact hσ.2.2 v (fun hvs => hv ⟨hvu, hvs⟩)
      · funext v
        by_cases hvu : v = u
        · subst hvu; simp [φ, ψ, hσ.2.1]
        · simp [φ, ψ, Function.update_of_ne hvu]
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      dsimp [wtS]
      have hsite :
          (∏ v ∈ S, match φ τ v with | none => (1 : ℂ) | some c' => lam v c') =
          lam u c * (∏ v ∈ S.erase u, match τ v with | none => (1 : ℂ) | some c' => lam v c') := by
        rw [← Finset.mul_prod_erase S _ hu]
        congr 1
        · simp [φ]
        · refine Finset.prod_congr rfl (fun v hv => ?_)
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          simp [φ, Function.update_of_ne hvu]
      rw [hsite, mul_assoc]
      congr 1
      exact (prod_edgeFinset_update_some G S lam W hW c hτ.2).symm

/-- **Theorem 1(2a) (Pinned Occupation Sum Identity):**
For an active site `v ∈ S`, if `Ξ_G(S \ {v}; λ, W) ≠ 0` and `Ξ_G(S; λ, W) ≠ 0`, then the pinned
occupation ratios `z_c(v) = pinnedOccupationRatio G S lam W hW v c` satisfy
`1 + ∑_c z_c(v) = Ξ_G(S; λ, W) / Ξ_G(S \ {v}; λ, W) ≠ 0`. -/
theorem pinnedOccupationRatio_one_add_sum {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W)
    (hErase : grandPartition G (S.erase v) lam W hW ≠ 0)
    (hFull : grandPartition G S lam W hW ≠ 0) :
    1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c =
        grandPartition G S lam W hW / grandPartition G (S.erase v) lam W hW ∧
      1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c ≠ 0 := by
  have hrec := grandPartition_erase_add_damped G S hv lam W hW
  have heq :
      1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c =
        grandPartition G S lam W hW / grandPartition G (S.erase v) lam W hW := by
    unfold pinnedOccupationRatio
    rw [← Finset.sum_div, hrec, add_div, div_self hErase]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_ne_zero hFull hErase

/-- **Theorem 1(2b) (Single-Site Rescaling Ratio Formula):**
Rescaling site `v ∈ S` alone via `λ̃_{v, c} = m_c λ_{v, c}` (`rescaledSiteFugacity lam v m`)
satisfies `Ξ_G(S; λ̃, W) / Ξ_G(S; λ, W) = 1 - (∑_c (1 - m_c) z_c(v)) / (1 + ∑_c z_c(v))`
whenever `Ξ_G(S \ {v}; λ, W) ≠ 0` and `Ξ_G(S; λ, W) ≠ 0`. -/
theorem grandPartition_update_site_ratio {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S)
    (lam : V → Fin q → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) (m : Fin q → ℂ)
    (hErase : grandPartition G (S.erase v) lam W hW ≠ 0)
    (hFull : grandPartition G S lam W hW ≠ 0) :
    grandPartition G S (rescaledSiteFugacity lam v m) W hW / grandPartition G S lam W hW =
      1 - (∑ c : Fin q, (1 - m c) * pinnedOccupationRatio G S lam W hW v c) /
            (1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c) := by
  have hErase_eq :
      grandPartition G (S.erase v) (rescaledSiteFugacity lam v m) W hW =
        grandPartition G (S.erase v) lam W hW := by
    refine grandPartition_congr_lam G (S.erase v) (fun x hx c => ?_) W hW
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    simp [rescaledSiteFugacity, hxv]
  have hDamp_eq : ∀ c : Fin q,
      grandPartition G (S.erase v) (dampedFugacity G v c (rescaledSiteFugacity lam v m) W) W hW =
        grandPartition G (S.erase v) (dampedFugacity G v c lam W) W hW := by
    intro c
    refine grandPartition_congr_lam G (S.erase v) (fun x hx c' => ?_) W hW
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    simp [dampedFugacity, rescaledSiteFugacity, hxv]
  have hrec_upd := grandPartition_erase_add_damped G S hv (rescaledSiteFugacity lam v m) W hW
  obtain ⟨hden_eq, hden_ne⟩ := pinnedOccupationRatio_one_add_sum G S hv lam W hW hErase hFull
  have hnum_div :
      grandPartition G S (rescaledSiteFugacity lam v m) W hW /
          grandPartition G (S.erase v) lam W hW =
        1 + ∑ c : Fin q, m c * pinnedOccupationRatio G S lam W hW v c := by
    rw [hrec_upd, hErase_eq, add_div, div_self hErase]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hDamp_eq c]
    simp only [rescaledSiteFugacity, ↓reduceIte, pinnedOccupationRatio]
    ring
  have hquot :
      grandPartition G S (rescaledSiteFugacity lam v m) W hW / grandPartition G S lam W hW =
        (1 + ∑ c : Fin q, m c * pinnedOccupationRatio G S lam W hW v c) /
          (1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c) := by
    rw [← hnum_div, hden_eq, div_div_div_cancel_right₀ hErase]
  rw [hquot]
  have halg :
      (1 : ℂ) + ∑ c : Fin q, m c * pinnedOccupationRatio G S lam W hW v c =
        (1 + ∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c) -
          ∑ c : Fin q, (1 - m c) * pinnedOccupationRatio G S lam W hW v c := by
    have hsum :
        (∑ c : Fin q, pinnedOccupationRatio G S lam W hW v c) -
          (∑ c : Fin q, (1 - m c) * pinnedOccupationRatio G S lam W hW v c) =
        ∑ c : Fin q, m c * pinnedOccupationRatio G S lam W hW v c := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      ring
    linear_combination -hsum
  rw [halg, sub_div, div_self hden_ne]

end MultiSpeciesLatticeGas
