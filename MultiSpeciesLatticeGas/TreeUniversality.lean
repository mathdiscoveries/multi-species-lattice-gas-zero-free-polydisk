/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MultiSpeciesLatticeGas.PriorBoundDominance

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 4: Tree Mayer-Sum Universality, `K_3` Separation, & Finite Bethe-Tree Sharpness

Formalizes:
1. `grandPartition_forest_mayer_universal`: Theorem 4(a1) exact Mayer-sum universality on any
   finite forest (`G.IsAcyclic`) for species-symmetric site fugacities `λ_{v, c} = λ_v`;
2. `K3_potts_sub_widomRowlinson`: Theorem 4(a2) `K_3` separation `-9/4 z^3` between 3-state Potts
   and 3-species soft-core Widom–Rowlinson (`w_0 = 1, w_1 = 1/2`) at identical `(q, F) = (3, 1)`;
3. `K2_boundary_zero`: Theorem 4(b, `Δ = 1`) exact zero on `K_2` at `z = -α_c(1, q, F)`;
4. `bethe_tree_zero_above_alphaCrit`: Theorem 4(b, `Δ ≥ 2`) existence of a finite `(Δ - 1)`-ary
   Bethe tree `betheTree (Δ - 1) L` of maximum degree `≤ Δ` with an exact real negative zero in
   `[-α, -α_c(Δ, q, F))` for every `α > α_c(Δ, q, F)`;
5. `uniformDissipativeMatrix_polydisk_sharp`: admissible dissipative finite-graph sharpness witness
   `W_{c, c'} = 1 - F / q` across the full range `0 < F ≤ 2q` for `Δ = 1` (`K_2`) and `Δ ≥ 2`
   (`betheTree (Δ - 1) L`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace MultiSpeciesLatticeGas

/-- Auxiliary two-parameter site-weighted sum `∑_σ (∏_{v ∈ S} (none ↦ a v | some _ ↦ b v)) ∏_e W_e`
that closes under leaf elimination on forests without dividing by `1 + q λ_u`. -/
noncomputable def speciesSymWeightedSum {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (a b : V → ℂ) (W : V → V → Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling W) : ℂ :=
  ∑ σ : V → Option (Fin q),
    if (∀ v, v ∉ S → σ v = none) then
      (∏ v ∈ S, match σ v with | none => a v | some _ => b v) *
      (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW σ e)
    else 0

private lemma grandPartition_eq_speciesSymWeightedSum {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (lamSite : V → ℂ)
    (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) :
    grandPartition G S (fun v _ => lamSite v) W hW =
      speciesSymWeightedSum G S (fun _ => 1) lamSite W hW := by
  unfold grandPartition speciesSymWeightedSum edgeLiftWeight
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs with hsupp
  · exact congrArg₂ (· * ·) (Finset.prod_congr rfl (fun v _ => by cases σ v <;> rfl)) rfl
  · rfl

private lemma speciesSymWeightedSum_empty {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) :
    speciesSymWeightedSum G ∅ a b W hW = 1 := by
  unfold speciesSymWeightedSum
  let σ₀ : V → Option (Fin q) := fun _ => none
  have h1 := Finset.sum_eq_single (s := Finset.univ) (a := σ₀)
    (f := fun σ : V → Option (Fin q) =>
      if (∀ v, v ∉ (∅ : Finset V) → σ v = none) then
        (∏ v ∈ (∅ : Finset V), match σ v with | none => a v | some _ => b v) *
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

/-- Integrating out an isolated vertex `u ∈ S` (no neighbors in `S \ {u}`) multiplies
`speciesSymWeightedSum` by `a u + q * b u`. -/
private lemma speciesSymWeightedSum_erase_isolated {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∈ S)
    (hiso : (S.erase u).filter (G.Adj u) = ∅)
    (a b : V → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W) :
    speciesSymWeightedSum G S a b W hW =
      (a u + (q : ℂ) * b u) * speciesSymWeightedSum G (S.erase u) a b W hW := by
  classical
  -- Partition over `o = σ u : Option (Fin q)`.
  unfold speciesSymWeightedSum
  let wtS (σ : V → Option (Fin q)) : ℂ :=
    (∏ v ∈ S, match σ v with | none => a v | some _ => b v) *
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
  -- Each `o : Option (Fin q)` contributes `(match o | none => a u | some _ => b u) * sum_erase`.
  have hslice : ∀ o : Option (Fin q),
      (∑ σ : V → Option (Fin q),
        if σ u = o ∧ (∀ v, v ∉ S → σ v = none) then wtS σ else 0) =
      (match o with | none => a u | some _ => b u) *
        (∑ τ : V → Option (Fin q),
          if (∀ v, v ∉ S.erase u → τ v = none) then
            (∏ v ∈ S.erase u, match τ v with | none => a v | some _ => b v) *
            (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW τ e)
          else 0) := by
    intro o
    rw [Finset.mul_sum]
    simp_rw [mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun τ _ => Function.update τ u o) ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter] at hτ ⊢
      refine ⟨Finset.mem_univ _, Function.update_self u o τ, fun v hvs => ?_⟩
      have hvu : v ≠ u := fun h => hvs (h ▸ hu)
      rw [Function.update_of_ne hvu]
      exact hτ.2 v (fun hmem => hvs (Finset.mem_of_mem_erase hmem))
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [Finset.mem_filter] at hτ₁ hτ₂
      funext v
      by_cases hvu : v = u
      · subst hvu
        rw [hτ₁.2 v (Finset.notMem_erase v S), hτ₂.2 v (Finset.notMem_erase v S)]
      · simpa [Function.update_of_ne hvu] using congrFun heq v
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨Function.update σ u none, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
        by_cases hvu : v = u
        · subst hvu; simp
        · rw [Finset.mem_erase] at hv
          simp only [Function.update_of_ne hvu]
          exact hσ.2.2 v (fun hvs => hv ⟨hvu, hvs⟩)
      · funext v
        by_cases hvu : v = u
        · subst hvu; simp [hσ.2.1]
        · simp [Function.update_of_ne hvu]
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      have hsite :
          (∏ v ∈ S, match Function.update τ u o v with | none => a v | some _ => b v) =
            (match o with | none => a u | some _ => b u) *
              (∏ v ∈ S.erase u, match τ v with | none => a v | some _ => b v) := by
        rw [← Finset.mul_prod_erase S _ hu]
        congr 1
        · simp
        · refine Finset.prod_congr rfl (fun v hv => ?_)
          simp [Function.update_of_ne (Finset.mem_erase.mp hv).1]
      -- Since `u` has no neighbors in `S.erase u`, every edge incident to `u` has its other endpoint vacant!
      have hedge :
          (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW (Function.update τ u o) e) =
            ∏ e ∈ G.edgeFinset, edgeLiftWeight W hW τ e := by
        refine Finset.prod_congr rfl (fun e he => ?_)
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          by_cases hxu : x = u
          · subst hxu
            have hy_not : y ∉ S.erase x := by
              intro hyS
              have hmem : y ∈ (S.erase x).filter (G.Adj x) := Finset.mem_filter.mpr ⟨hyS, he⟩
              rw [hiso] at hmem
              exact Finset.notMem_empty y hmem
            have hτy : τ y = none := hτ.2 y hy_not
            have hyx : y ≠ x := G.ne_of_adj he.symm
            simp [edgeLiftWeight, siteBondWeight, Function.update_of_ne hyx, hτy]
          · by_cases hyu : y = u
            · subst hyu
              have hx_not : x ∉ S.erase y := by
                intro hxS
                have hmem : x ∈ (S.erase y).filter (G.Adj y) :=
                  Finset.mem_filter.mpr ⟨hxS, he.symm⟩
                rw [hiso] at hmem
                exact Finset.notMem_empty x hmem
              have hτx : τ x = none := hτ.2 x hx_not
              simp [edgeLiftWeight, siteBondWeight, Function.update_of_ne hxu, hτx]
            · simp [edgeLiftWeight, siteBondWeight, Function.update_of_ne hxu,
                Function.update_of_ne hyu]
      dsimp [wtS]
      rw [hsite, hedge, mul_assoc]
  rw [hslice none, Finset.sum_congr rfl (fun c _ => hslice (some c))]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Integrating out a leaf `u ∈ S` with unique active neighbor `p ∈ S \ {u}` updates `(a p, b p)`
to `(a p * (a u + q * b u), b p * (a u + rowSum * b u))` whenever `∑_{c'} W p u c c' = rowSum`. -/
private lemma speciesSymWeightedSum_erase_leaf {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u p : V}
    (hu : u ∈ S) (hleaf : (S.erase u).filter (G.Adj u) = {p})
    (a b : V → ℂ) (W : V → V → Fin q → Fin q → ℂ) (hW : IsSymmetricCoupling W)
    {rowSum : ℂ} (hrow : ∀ c : Fin q, ∑ c' : Fin q, W p u c c' = rowSum) :
    speciesSymWeightedSum G S a b W hW =
      speciesSymWeightedSum G (S.erase u)
        (Function.update a p (a p * (a u + (q : ℂ) * b u)))
        (Function.update b p (b p * (a u + rowSum * b u))) W hW := by
  let S' : Finset V := S.erase u
  classical
  have hp_mem_filter : p ∈ (S.erase u).filter (G.Adj u) := by rw [hleaf]; simp
  obtain ⟨hp_erase, hup_adj⟩ := Finset.mem_filter.mp hp_mem_filter
  unfold speciesSymWeightedSum
  let wtS (σ : V → Option (Fin q)) : ℂ :=
    (∏ v ∈ S, match σ v with | none => a v | some _ => b v) *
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
  rw [hpart]
  -- Biject each `o`-slice onto `τ` supported on `S.erase u`.
  let bondFactor (o₁ o₂ : Option (Fin q)) : ℂ :=
    match o₁, o₂ with
    | some c, some cp => W u p c cp
    | _, _ => 1
  have hslice : ∀ o : Option (Fin q),
      (∑ σ : V → Option (Fin q),
        if σ u = o ∧ (∀ v, v ∉ S → σ v = none) then wtS σ else 0) =
      ∑ τ : V → Option (Fin q),
        if (∀ v, v ∉ S.erase u → τ v = none) then
          (match o with | none => a u | some _ => b u) *
          bondFactor o (τ p) *
          (∏ v ∈ S.erase u, match τ v with | none => a v | some _ => b v) *
          (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW τ e)
        else 0 := by
    intro o
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun τ _ => Function.update τ u o) ?_ ?_ ?_ ?_
    · intro τ hτ
      rw [Finset.mem_filter] at hτ ⊢
      refine ⟨Finset.mem_univ _, Function.update_self u o τ, fun v hvs => ?_⟩
      have hvu : v ≠ u := fun h => hvs (h ▸ hu)
      rw [Function.update_of_ne hvu]
      exact hτ.2 v (fun hmem => hvs (Finset.mem_of_mem_erase hmem))
    · intro τ₁ hτ₁ τ₂ hτ₂ heq
      rw [Finset.mem_filter] at hτ₁ hτ₂
      funext v
      by_cases hvu : v = u
      · subst hvu
        rw [hτ₁.2 v (Finset.notMem_erase v S), hτ₂.2 v (Finset.notMem_erase v S)]
      · simpa [Function.update_of_ne hvu] using congrFun heq v
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      refine ⟨Function.update σ u none, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun v hv => ?_⟩
        by_cases hvu : v = u
        · subst hvu; simp
        · rw [Finset.mem_erase] at hv
          simp only [Function.update_of_ne hvu]
          exact hσ.2.2 v (fun hvs => hv ⟨hvu, hvs⟩)
      · funext v
        by_cases hvu : v = u
        · subst hvu; simp [hσ.2.1]
        · simp [Function.update_of_ne hvu]
    · intro τ hτ
      rw [Finset.mem_filter] at hτ
      have hτu : τ u = none := hτ.2 u (Finset.notMem_erase u S)
      have hpu : p ≠ u := (Finset.mem_erase.mp hp_erase).1
      have hsite :
          (∏ v ∈ S, match Function.update τ u o v with | none => a v | some _ => b v) =
            (match o with | none => a u | some _ => b u) *
              (∏ v ∈ S.erase u, match τ v with | none => a v | some _ => b v) := by
        rw [← Finset.mul_prod_erase S _ hu]
        congr 1
        · simp
        · refine Finset.prod_congr rfl (fun v hv => ?_)
          simp [Function.update_of_ne (Finset.mem_erase.mp hv).1]
      -- Among edges in `G.edgeFinset`, only `s(u, p)` can change weight, multiplying by `W u p c cp`.
      have hmem_up : s(u, p) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hup_adj
      have hedge :
          (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW (Function.update τ u o) e) =
            bondFactor o (τ p) *
              (∏ e ∈ G.edgeFinset, edgeLiftWeight W hW τ e) := by
        rw [← Finset.mul_prod_erase G.edgeFinset _ hmem_up]
        rw [← Finset.mul_prod_erase G.edgeFinset
          (fun e => edgeLiftWeight W hW τ e) hmem_up]
        have hup_tau : edgeLiftWeight W hW τ s(u, p) = 1 := by
          simp [edgeLiftWeight, siteBondWeight, hτu]
        have hup_upd : edgeLiftWeight W hW (Function.update τ u o) s(u, p) =
            bondFactor o (τ p) := by
          simp only [edgeLiftWeight, Sym2.lift_mk, siteBondWeight,
            Function.update_self, Function.update_of_ne hpu, bondFactor]
          cases o <;> cases τ p <;> rfl
        have hrest :
            (∏ e ∈ G.edgeFinset.erase s(u, p),
              edgeLiftWeight W hW (Function.update τ u o) e) =
            (∏ e ∈ G.edgeFinset.erase s(u, p), edgeLiftWeight W hW τ e) := by
          refine Finset.prod_congr rfl (fun e he => ?_)
          obtain ⟨hne_up, hedge_mem⟩ := Finset.mem_erase.mp he
          rw [SimpleGraph.mem_edgeFinset] at hedge_mem
          induction e using Sym2.ind with
          | _ x y =>
            by_cases hxu : x = u
            · subst hxu
              have hyp : y ≠ p := fun h => hne_up (h ▸ rfl)
              have hy_not : y ∉ S.erase x := by
                intro hyS
                have hm : y ∈ (S.erase x).filter (G.Adj x) := Finset.mem_filter.mpr ⟨hyS, hedge_mem⟩
                rw [hleaf, Finset.mem_singleton] at hm
                exact hyp hm
              have hτy : τ y = none := hτ.2 y hy_not
              have hyx : y ≠ x := G.ne_of_adj hedge_mem.symm
              simp [edgeLiftWeight, siteBondWeight, Function.update_of_ne hyx, hτy]
            · by_cases hyu : y = u
              · subst hyu
                have hxp : x ≠ p := fun h => hne_up (by rw [h, Sym2.eq_swap])
                have hx_not : x ∉ S.erase y := by
                  intro hxS
                  have hm : x ∈ (S.erase y).filter (G.Adj y) :=
                    Finset.mem_filter.mpr ⟨hxS, hedge_mem.symm⟩
                  rw [hleaf, Finset.mem_singleton] at hm
                  exact hxp hm
                have hτx : τ x = none := hτ.2 x hx_not
                simp [edgeLiftWeight, siteBondWeight, Function.update_of_ne hxu, hτx]
              · simp [edgeLiftWeight, siteBondWeight, Function.update_of_ne hxu,
                  Function.update_of_ne hyu]
        rw [hup_upd, hup_tau, one_mul, hrest]
      dsimp [wtS]
      rw [hsite, hedge]
      ring
  rw [Finset.sum_congr rfl (fun o _ => hslice o), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  split_ifs with hτ
  · rw [← Finset.sum_mul, ← Finset.sum_mul, Fintype.sum_option]
    congr 1
    have hS'_eq : S.erase u = S' := by ext x; simp [S']
    have hp_S' : p ∈ S' := hp_erase
    change ((match (none : Option (Fin q)) with | none => a u | some _ => b u) * bondFactor none (τ p) +
        ∑ i : Fin q, (match (some i : Option (Fin q)) with | none => a u | some _ => b u) *
          bondFactor (some i) (τ p)) *
      (∏ v ∈ S.erase u, match τ v with | none => a v | some _ => b v) =
      ∏ v ∈ S', match τ v with
        | none => Function.update a p (a p * (a u + (q : ℂ) * b u)) v
        | some _ => Function.update b p (b p * (a u + rowSum * b u)) v
    rw [hS'_eq, ← Finset.mul_prod_erase S' _ hp_S', ← Finset.mul_prod_erase S' _ hp_S', ← mul_assoc]
    congr 1
    · cases hτp : τ p with
      | none =>
        simp only [bondFactor, Function.update_self, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      | some cp =>
        simp only [bondFactor, Function.update_self, mul_one]
        have hsum_w : (∑ c : Fin q, b u * W u p c cp) = b u * rowSum := by
          have hsym : ∀ c : Fin q, W u p c cp = W p u cp c := fun c => hW u p c cp
          simp_rw [hsym, ← Finset.mul_sum, hrow cp]
        rw [hsum_w]
        ring
    · refine Finset.prod_congr rfl (fun v hv => ?_)
      have hvp : v ≠ p := (Finset.mem_erase.mp hv).1
      cases τ v <;> simp [Function.update_of_ne hvp]
  · simp

/-- Every nonempty finite vertex subset `S` of an acyclic graph `G` has a vertex with at most `1`
active neighbor inside `S \ {u}` (either isolated in `S` or a leaf of its connected component). -/
theorem exists_active_degree_le_one_of_isAcyclic {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hAcyc : G.IsAcyclic)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ u ∈ S, ((S.erase u).filter (G.Adj u)).card ≤ 1 := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  let Gs : SimpleGraph S := G.induce (S : Set V)
  have hAcyc_s : Gs.IsAcyclic := hAcyc.induce (S : Set V)
  let r₀ : S := ⟨x₀, hx₀⟩
  let C : Set S := {y : S | Gs.Reachable r₀ y}
  let Gc : SimpleGraph C := Gs.induce C
  have hAcyc_c : Gc.IsAcyclic := hAcyc_s.induce C
  -- Lift any `Gs.Walk` starting inside `C` to `Gc.Reachable`.
  have hlift : ∀ {a b : S} (p : Gs.Walk a b) (ha : a ∈ C),
      ∃ hb : b ∈ C, Gc.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil =>
      intro ha
      exact ⟨ha, SimpleGraph.Reachable.refl _⟩
    | @cons x y z hxy rest ih =>
      intro hx
      have hy : y ∈ C := hx.trans hxy.reachable
      obtain ⟨hz, hreach⟩ := ih hy
      have hadj_c : Gc.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
      exact ⟨hz, hadj_c.reachable.trans hreach⟩
  have hr₀C : r₀ ∈ C := SimpleGraph.Reachable.refl r₀
  haveI : Nonempty C := ⟨⟨r₀, hr₀C⟩⟩
  have hConn_c : Gc.Connected := by
    refine SimpleGraph.Connected.mk ?_
    intro u v
    obtain ⟨p⟩ := u.2
    obtain ⟨q⟩ := v.2
    obtain ⟨_, hru⟩ := hlift p hr₀C
    obtain ⟨_, hrv⟩ := hlift q hr₀C
    exact hru.symm.trans hrv
  have hTree_c : Gc.IsTree := ⟨hConn_c, hAcyc_c⟩
  by_cases hsub : Subsingleton C
  · refine ⟨x₀, hx₀, ?_⟩
    have hemp : (S.erase x₀).filter (G.Adj x₀) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hv_er, hadj⟩ := Finset.mem_filter.mp hv
      have hvS : v ∈ S := Finset.mem_of_mem_erase hv_er
      have hvx : v ≠ x₀ := (Finset.mem_erase.mp hv_er).1
      have hadj_s : Gs.Adj r₀ ⟨v, hvS⟩ := hadj
      have hvC : (⟨v, hvS⟩ : S) ∈ C := hadj_s.reachable
      have heq : (⟨⟨v, hvS⟩, hvC⟩ : C) = ⟨r₀, hr₀C⟩ := Subsingleton.elim _ _
      exact hvx (congrArg (fun z : C => z.1.1) heq)
    simp [hemp]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨uc, hdeg1⟩ := hTree_c.exists_vert_degree_one_of_nontrivial
    let u : V := uc.1.1
    have huS : u ∈ S := uc.1.2
    refine ⟨u, huS, ?_⟩
    -- Biject `(S.erase u).filter (G.Adj u)` with `Gc.neighborFinset uc`.
    have hcard_eq : ((S.erase u).filter (G.Adj u)).card = (Gc.neighborFinset uc).card := by
      refine Finset.card_bij (fun v hv => ?_) ?_ ?_ ?_
      · have hvS : v ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp hv).1
        have hadj : Gs.Adj uc.1 ⟨v, hvS⟩ := (Finset.mem_filter.mp hv).2
        exact ⟨⟨v, hvS⟩, uc.2.trans hadj.reachable⟩
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ heq
        exact congrArg (fun z : C => z.1.1) heq
      · intro vc hvc
        rw [SimpleGraph.mem_neighborFinset] at hvc
        have hadj_v : G.Adj u vc.1.1 := hvc
        have hne : vc.1.1 ≠ u := G.ne_of_adj hadj_v.symm
        exact ⟨vc.1.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, vc.1.2⟩, hadj_v⟩,
          by ext; rfl⟩
    rw [hcard_eq]
    exact le_of_eq hdeg1

/-- **Theorem 4(a1) (Exact Tree Mayer-Sum Universality on Finite Forests):**
On any finite acyclic graph `G` (`G.IsAcyclic`) and active site set `S ⊆ V`, if site fugacities
are species-symmetric (`lam v c = lamSite v`) and two symmetric Boltzmann couplings `W₁, W₂` share
the same constant row sum `∑_{c'} W₁ u v c c' = ∑_{c'} W₂ u v c c' = q - F u v` on every edge,
then `Ξ_G(S; lam, W₁) = Ξ_G(S; lam, W₂)`. -/
theorem grandPartition_forest_mayer_universal {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hForest : G.IsAcyclic)
    (S : Finset V) (lamSite : V → ℂ)
    (W₁ W₂ : V → V → Fin q → Fin q → ℂ)
    (hW₁ : IsSymmetricCoupling W₁) (hW₂ : IsSymmetricCoupling W₂)
    (F : V → V → ℂ)
    (hRow₁ : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, W₁ u v c c' = (q : ℂ) - F u v)
    (hRow₂ : ∀ u v, G.Adj u v → ∀ c : Fin q, ∑ c' : Fin q, W₂ u v c c' = (q : ℂ) - F u v) :
    grandPartition G S (fun v _ => lamSite v) W₁ hW₁ =
      grandPartition G S (fun v _ => lamSite v) W₂ hW₂ := by
  -- Prove equality for `speciesSymWeightedSum G S a b` for ALL `a, b : V → ℂ` by strong induction on `|S|`.
  have hgen : ∀ (n : ℕ) (T : Finset V), T.card = n → ∀ (a b : V → ℂ),
      speciesSymWeightedSum G T a b W₁ hW₁ = speciesSymWeightedSum G T a b W₂ hW₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTcard a b
      by_cases hTemp : T = ∅
      · subst hTemp
        rw [speciesSymWeightedSum_empty, speciesSymWeightedSum_empty]
      · obtain ⟨u, huT, hdeg⟩ :=
          exists_active_degree_le_one_of_isAcyclic hForest (Finset.nonempty_iff_ne_empty.mpr hTemp)
        have hlt : (T.erase u).card < n := by
          rw [← hTcard]
          exact Finset.card_erase_lt_of_mem huT
        by_cases h0 : ((T.erase u).filter (G.Adj u)).card = 0
        · have hemp : (T.erase u).filter (G.Adj u) = ∅ := Finset.card_eq_zero.mp h0
          rw [speciesSymWeightedSum_erase_isolated G huT hemp a b W₁ hW₁,
              speciesSymWeightedSum_erase_isolated G huT hemp a b W₂ hW₂,
              ih (T.erase u).card hlt (T.erase u) rfl a b]
        · have h1 : ((T.erase u).filter (G.Adj u)).card = 1 := by omega
          obtain ⟨p, hleaf⟩ := Finset.card_eq_one.mp h1
          have hp_mem : p ∈ (T.erase u).filter (G.Adj u) := by rw [hleaf]; simp
          have hadj_pu : G.Adj p u := (Finset.mem_filter.mp hp_mem).2.symm
          rw [speciesSymWeightedSum_erase_leaf G huT hleaf a b W₁ hW₁ (hRow₁ p u hadj_pu),
              speciesSymWeightedSum_erase_leaf G huT hleaf a b W₂ hW₂ (hRow₂ p u hadj_pu),
              ih (T.erase u).card hlt (T.erase u) rfl _ _]
  rw [grandPartition_eq_speciesSymWeightedSum, grandPartition_eq_speciesSymWeightedSum]
  exact hgen S.card S rfl (fun _ => 1) lamSite

/-- **Theorem 4(a2) (`K_3` Separation Between 3-State Potts and 3-Species Soft-Core Widom–Rowlinson):**
Both `pottsCoupling3` (`w_0 = 0, w_1 = 1`) and `widomRowlinsonCoupling3` (soft-core Widom–Rowlinson
with `w_0 = 1` and unlike occupied weight `w_1 = 1/2`, distinct from hard Widom–Rowlinson where
`w_1 = 0`) are symmetric with identical row sum `∑_{c'} W_{c, c'} = 2 = 3 - 1` (`q = 3, F = 1`),
yet on the triangle `K_3 = (⊤ : SimpleGraph (Fin 3))` their partition functions differ by
`-(9 / 4) z^3` (hence are unequal for every `z ≠ 0`). -/
theorem K3_potts_sub_widomRowlinson (z : ℂ) :
    (∀ c : Fin 3, ∑ c' : Fin 3, pottsCoupling3 c c' = 2) ∧
      (∀ c : Fin 3, ∑ c' : Fin 3, widomRowlinsonCoupling3 c c' = 2) ∧
      ∃ (hPotts : IsSymmetricCoupling (fun (_ _ : Fin 3) => pottsCoupling3))
        (hWR : IsSymmetricCoupling (fun (_ _ : Fin 3) => widomRowlinsonCoupling3)),
        grandPartition (⊤ : SimpleGraph (Fin 3)) Finset.univ (fun _ _ => z)
            (fun _ _ => pottsCoupling3) hPotts -
          grandPartition (⊤ : SimpleGraph (Fin 3)) Finset.univ (fun _ _ => z)
            (fun _ _ => widomRowlinsonCoupling3) hWR =
            -(9 / 4 : ℂ) * z ^ 3 := by
  have hPotts : IsSymmetricCoupling (fun (_ _ : Fin 3) => pottsCoupling3) := by
    intro _ _ c c'
    unfold pottsCoupling3
    by_cases h : c = c'
    · subst h; simp
    · have h' : c' ≠ c := Ne.symm h; simp [h, h']
  have hWR : IsSymmetricCoupling (fun (_ _ : Fin 3) => widomRowlinsonCoupling3) := by
    intro _ _ c c'
    unfold widomRowlinsonCoupling3
    by_cases h : c = c'
    · subst h; simp
    · have h' : c' ≠ c := Ne.symm h; simp [h, h']
  refine ⟨?_, ?_, hPotts, hWR, ?_⟩
  · intro c
    fin_cases c <;> { simp [pottsCoupling3, Fin.sum_univ_three]; norm_num }
  · intro c
    fin_cases c <;> { simp [widomRowlinsonCoupling3, Fin.sum_univ_three]; norm_num }
  · -- Expand `grandPartition` on `Fin 3` using Theorem 1(1) three times or direct `Fintype.piFinSuccAbove` sum!
    -- Even faster: `K_3` has edges `{s(0, 1), s(0, 2), s(1, 2)}`!
    have hedges : (⊤ : SimpleGraph (Fin 3)).edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
      decide
    let e3 : (Option (Fin 3) × Option (Fin 3) × Option (Fin 3)) ≃ (Fin 3 → Option (Fin 3)) :=
      { toFun := fun t i => match i with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
        invFun := fun σ => (σ 0, σ 1, σ 2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun σ => by ext i; fin_cases i <;> rfl }
    unfold grandPartition
    rw [← Equiv.sum_comp e3, ← Equiv.sum_comp e3]
    have hnd01 : (s(0, 1) : Sym2 (Fin 3)) ∉ ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
    have hnd02 : (s(0, 2) : Sym2 (Fin 3)) ∉ ({s(1, 2)} : Finset (Sym2 (Fin 3))) := by decide
    simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff, implies_true, ↓reduceIte,
      hedges, Finset.prod_insert hnd01, Finset.prod_insert hnd02, Finset.prod_singleton,
      Fin.prod_univ_three, Fintype.sum_prod_type, Fintype.sum_option, Fin.sum_univ_three,
      e3, Equiv.coe_fn_mk, edgeLiftWeight, Sym2.lift_mk, siteBondWeight,
      pottsCoupling3, widomRowlinsonCoupling3]
    norm_num
    ring

/-- **Theorem 4(b, `Δ = 1` Boundary Sharpness on `K_2`):**
For any `q ≥ 1`, `F > 0`, and symmetric coupling `W : Fin q → Fin q → ℂ` with constant row sum
`∑_{c'} W c c' = q - F`, `Ξ_{K_2}(-α_c(1, q, F); W) = 0`. -/
theorem K2_boundary_zero {q : ℕ} (hq : 1 ≤ q) {F : ℝ} (hF : 0 < F)
    (W : Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling (fun (_ _ : Fin 2) => W))
    (hRow : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℂ) - (F : ℂ)) :
    let G : SimpleGraph (Fin 2) := ⊤
    let z : ℂ := -(alphaCrit 1 q F : ℂ)
    grandPartition G Finset.univ (fun _ _ => z) (fun _ _ => W) hW = 0 := by
  dsimp only
  set z : ℂ := -(alphaCrit 1 q F : ℂ)
  -- Apply Theorem 1(1) at `0 ∈ univ` and then at `1 ∈ {1}`.
  have h0_mem : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
  have her0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [grandPartition_erase_add_damped ⊤ Finset.univ h0_mem (fun _ _ => z) (fun _ _ => W) hW, her0]
  have h1_mem : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
  have her1 : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
  rw [grandPartition_erase_add_damped ⊤ {1} h1_mem (fun _ _ => z) (fun _ _ => W) hW, her1,
      grandPartition_empty]
  have hdamp1 : ∀ c : Fin q,
      grandPartition (⊤ : SimpleGraph (Fin 2)) {1}
          (dampedFugacity ⊤ 0 c (fun _ _ => z) (fun _ _ => W)) (fun _ _ => W) hW =
        1 + ((q : ℂ) - (F : ℂ)) * z := by
    intro c
    rw [grandPartition_erase_add_damped ⊤ {1} h1_mem _ (fun _ _ => W) hW, her1,
        grandPartition_empty]
    simp only [grandPartition_empty, mul_one, dampedFugacity, SimpleGraph.top_adj, ne_eq]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h01, not_false_eq_true, ↓reduceIte, ← Finset.sum_mul, hRow c]
  simp only [grandPartition_empty, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hdamp1]
  -- Evaluate `1 + 2 q z + q (q - F) z^2 = 0` at `z = -1 / (q + √(q F))` in `ℝ` lifted to `ℂ`.
  have hreal : (1 : ℝ) + 2 * (q : ℝ) * (-alphaCrit 1 q F) +
      (q : ℝ) * ((q : ℝ) - F) * (-alphaCrit 1 q F) ^ 2 = 0 := by
    unfold alphaCrit
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqF_pos : 0 < (q : ℝ) * F := mul_pos hq_pos hF
    set s : ℝ := Real.sqrt ((q : ℝ) * F)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hqF_pos
    have hs_sq : s ^ 2 = (q : ℝ) * F := Real.sq_sqrt (le_of_lt hqF_pos)
    have hden_ne : (q : ℝ) + s ≠ 0 := by positivity
    field_simp
    linear_combination hs_sq
  have hcast : ((1 : ℝ) + 2 * (q : ℝ) * (-alphaCrit 1 q F) +
      (q : ℝ) * ((q : ℝ) - F) * (-alphaCrit 1 q F) ^ 2 : ℂ) = 0 := by
    exact_mod_cast hreal
  push_cast at hcast
  dsimp [z]
  linear_combination hcast

/-! ### Structural Lemmas for `betheTree b L` (`IsAcyclic`, Degree `≤ b + 1`, and Exact DP) -/

private lemma betheVertex_ext {b L : ℕ} {u v : BetheVertex b L}
    (h1 : u.1.val = v.1.val)
    (h2 : ∀ (i : Fin u.1.val) (j : Fin v.1.val), i.val = j.val → u.2 i = v.2 j) :
    u = v := by
  rcases u with ⟨du, fu⟩
  rcases v with ⟨dv, fv⟩
  dsimp at h1 h2
  have hd : du = dv := Fin.ext h1
  subst hd
  congr 1
  funext i
  exact h2 i i rfl

private lemma betheParent_unique {b L : ℕ} {p₁ p₂ v : BetheVertex b L}
    (h₁ : betheParent b L p₁ v) (h₂ : betheParent b L p₂ v) : p₁ = p₂ :=
  betheVertex_ext (by have := h₁.1; have := h₂.1; omega) (fun i j hij =>
    have hj_lt : i.val < v.1.val := by have := i.isLt; have := h₁.1; omega
    (h₁.2 i ⟨i.val, hj_lt⟩ rfl).trans (h₂.2 j ⟨i.val, hj_lt⟩ hij.symm).symm)

/-- Every `betheTree b L` is acyclic (`IsAcyclic`). -/
theorem betheTree_isAcyclic (b L : ℕ) : (betheTree b L).IsAcyclic := by
  intro v₀ c hc
  -- Pick a vertex `u` in `c.support` maximizing depth `u.1.val`.
  let S_sup : Finset (BetheVertex b L) := c.support.toFinset
  have hne : S_sup.Nonempty := ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_fin, hmax⟩ := Finset.exists_max_image S_sup (fun x : BetheVertex b L => x.1.val) hne
  have hu_sup : u ∈ c.support := List.mem_toFinset.mp hu_fin
  -- Rotate the cycle so it starts and ends at `u`.
  let c' := c.rotate u hu_sup
  have hc' : c'.IsCycle := hc.rotate hu_sup
  have hmax' : ∀ x ∈ c'.support, x.1.val ≤ u.1.val := by
    intro x hx
    simp only [c', SimpleGraph.Walk.mem_support_rotate_iff] at hx
    exact hmax x (List.mem_toFinset.mpr hx)
  -- Decompose `c'` at its first step `u ~ x` and last step `y ~ u` without dependent `cases`.
  have hc'_nnil : ¬ c'.Nil := fun hn => hc'.ne_nil hn.eq_nil
  obtain ⟨x, hux, rest, hc'_eq⟩ := SimpleGraph.Walk.not_nil_iff.mp hc'_nnil
  rw [hc'_eq] at hc' hmax'
  by_cases hrev_nil : rest.reverse.Nil
  · have hux_eq : u = x := hrev_nil.eq
    subst hux_eq
    exact (betheTree b L).loopless.irrefl u hux
  · obtain ⟨y, huy, rev_mid, hrev⟩ := SimpleGraph.Walk.not_nil_iff.mp hrev_nil
    have hx_sup : x ∈ (SimpleGraph.Walk.cons hux rest).support := by simp
    have hy_sup : y ∈ (SimpleGraph.Walk.cons hux rest).support := by
      have hy_rev : y ∈ rest.reverse.support := by rw [hrev]; simp
      have hy_rest : y ∈ rest.support := by
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy_rev
      exact List.mem_cons_of_mem u hy_rest
    have hx_le : x.1.val ≤ u.1.val := hmax' x hx_sup
    have hy_le : y.1.val ≤ u.1.val := hmax' y hy_sup
    -- Since `x.1.val ≤ u.1.val` and `u ~ x`, `x` must be a parent of `u`, and so must `y`!
    have hpx : betheParent b L x u := by
      rcases hux with h1 | h2
      · exfalso; have := h1.1; omega
      · exact h2
    have hpy : betheParent b L y u := by
      rcases huy with h1 | h2
      · exfalso; have := h1.1; omega
      · exact h2
    have hxy : x = y := betheParent_unique hpx hpy
    -- Now `s(u, x)` appears at both the head and the end of `(cons hux rest).edges`, violating `edges_nodup`.
    have hnodup : (SimpleGraph.Walk.cons hux rest).edges.Nodup := hc'.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    have hmem_last : s(u, y) ∈ rest.edges := by
      have hmem_rev : s(u, y) ∈ rest.reverse.edges := by rw [hrev]; simp
      rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hmem_rev
    rw [← hxy] at hmem_last
    exact hnodup.1 hmem_last

/-- Every vertex of `betheTree b L` has degree at most `b + 1` (at most `1` parent and `b` children). -/
theorem betheTree_degree_le (b L : ℕ) (v : BetheVertex b L) :
    (betheTree b L).degree v ≤ b + 1 := by
  classical
  -- Inject `neighborFinset v` into `Option (Fin b)`: `none` for parent, `some a` for child `a`.
  let tag (w : BetheVertex b L) : Option (Fin b) :=
    if h : v.1.val < w.1.val then
      some (w.2 ⟨v.1.val, h⟩)
    else
      none
  have hinj : Set.InjOn tag ((betheTree b L).neighborFinset v) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw₁ hw₂
    rcases hw₁ with hp₁ | hc₁ <;> rcases hw₂ with hp₂ | hc₂
    · -- Both `w₁` and `w₂` are children of `v` (`v.1.val + 1 = wᵢ.1.val`).
      have hlt₁ : v.1.val < w₁.1.val := by have := hp₁.1; omega
      have hlt₂ : v.1.val < w₂.1.val := by have := hp₂.1; omega
      dsimp only [tag] at heq
      rw [dif_pos hlt₁, dif_pos hlt₂, Option.some.injEq] at heq
      have h1d : v.1.val + 1 = w₁.1.val := hp₁.1
      have h2d : v.1.val + 1 = w₂.1.val := hp₂.1
      refine betheVertex_ext (by omega) (fun j₁ j₂ hj12 => ?_)
      by_cases hj : j₁.val < v.1.val
      · exact (hp₁.2 ⟨j₁.val, hj⟩ j₁ rfl).symm.trans (hp₂.2 ⟨j₁.val, hj⟩ j₂ hj12)
      · have hjeq₁ : j₁ = ⟨v.1.val, hlt₁⟩ := Fin.ext (by dsimp; have := j₁.isLt; omega)
        subst hjeq₁
        dsimp at hj12
        have hjeq₂ : j₂ = ⟨v.1.val, hlt₂⟩ := Fin.ext hj12.symm
        subst hjeq₂
        exact heq
    · have hlt₁ : v.1.val < w₁.1.val := by have := hp₁.1; omega
      have hnlt₂ : ¬ v.1.val < w₂.1.val := by have := hc₂.1; omega
      dsimp only [tag] at heq
      rw [dif_pos hlt₁, dif_neg hnlt₂] at heq
      cases heq
    · have hnlt₁ : ¬ v.1.val < w₁.1.val := by have := hc₁.1; omega
      have hlt₂ : v.1.val < w₂.1.val := by have := hp₂.1; omega
      dsimp only [tag] at heq
      rw [dif_neg hnlt₁, dif_pos hlt₂] at heq
      cases heq
    · exact betheParent_unique hc₁ hc₂
  calc (betheTree b L).degree v
    _ = ((betheTree b L).neighborFinset v).card := rfl
    _ ≤ (Finset.univ : Finset (Option (Fin b))).card :=
        Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _) hinj
    _ = b + 1 := by simp [add_comm]

/-- Recursive pair `(A_h, B_h)` for a `b`-ary tree at uniform real fugacity `z` and row sum `q - F`:
`A_0 = 1, B_0 = z` and `A_{h+1} = (A_h + q B_h)^b`, `B_{h+1} = z * (A_h + (q - F) B_h)^b`. -/
def betheSubtreeAB (b q : ℕ) (F z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, z)
  | h + 1 =>
    let p := betheSubtreeAB b q F z h
    ((p.1 + (q : ℝ) * p.2) ^ b, z * (p.1 + ((q : ℝ) - F) * p.2) ^ b)

private def betheUpTo (b L d : ℕ) : Finset (BetheVertex b L) :=
  Finset.univ.filter (fun v : BetheVertex b L => v.1.val ≤ d)

private def betheDepthEq (b L d : ℕ) : Finset (BetheVertex b L) :=
  Finset.univ.filter (fun v : BetheVertex b L => v.1.val = d)

open Classical in
private lemma betheLeaves_peel {b q L d : ℕ} (hdL : d + 1 ≤ L) (F : ℝ)
    (Ak Bk : ℂ) (W : Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling (fun (_ _ : BetheVertex b L) => W))
    (hRow : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℂ) - (F : ℂ))
    (U : Finset (BetheVertex b L)) (hU : U ⊆ betheDepthEq b L (d + 1))
    (a₀ b₀ : BetheVertex b L → ℂ) :
    speciesSymWeightedSum (betheTree b L) (betheUpTo b L d ∪ U)
        (fun v => if v ∈ U then Ak else a₀ v)
        (fun v => if v ∈ U then Bk else b₀ v) (fun _ _ => W) hW =
      speciesSymWeightedSum (betheTree b L) (betheUpTo b L d)
        (fun v => a₀ v * (Ak + (q : ℂ) * Bk) ^ (U.filter (betheParent b L v)).card)
        (fun v => b₀ v * (Ak + ((q : ℂ) - (F : ℂ)) * Bk) ^ (U.filter (betheParent b L v)).card)
        (fun _ _ => W) hW := by
  revert hU a₀ b₀
  induction U using Finset.induction_on with
  | empty =>
    intro _ a₀ b₀
    simp only [Finset.union_empty, Finset.notMem_empty, ↓reduceIte, Finset.filter_empty,
      Finset.card_empty, pow_zero, mul_one]
  | @insert w U' hwU' ihU =>
    intro hUsub a₀ b₀
    have hwL : w ∈ betheDepthEq b L (d + 1) := hUsub (Finset.mem_insert_self w U')
    have hU'sub : U' ⊆ betheDepthEq b L (d + 1) := (Finset.subset_insert w U').trans hUsub
    have hw_depth : w.1.val = d + 1 := (Finset.mem_filter.mp hwL).2
    have hw_not_Sd : w ∉ betheUpTo b L d := by simp [betheUpTo, hw_depth]
    let pw : BetheVertex b L :=
      ⟨⟨d, by omega⟩, fun i => w.2 ⟨i.val, by have hi := i.isLt; dsimp at hi; omega⟩⟩
    have hpw_Sd : pw ∈ betheUpTo b L d := by simp [betheUpTo, pw]
    have hpw_not_L : pw ∉ betheDepthEq b L (d + 1) := by simp [betheDepthEq, pw]
    have hpw_not_U' : pw ∉ U' := fun h => hpw_not_L (hU'sub h)
    have hpw_not_ins : pw ∉ insert w U' := by
      rw [Finset.mem_insert]
      rintro (heq | h)
      · exact hw_not_Sd (heq ▸ hpw_Sd)
      · exact hpw_not_U' h
    have hpw_par : betheParent b L pw w := by
      refine ⟨by simp [pw, hw_depth], fun i j hij => ?_⟩
      dsimp [pw]
      exact congrArg w.2 (Fin.ext hij)
    set T : Finset (BetheVertex b L) := betheUpTo b L d ∪ insert w U'
    have hwT : w ∈ T := Finset.mem_union_right _ (Finset.mem_insert_self w U')
    have herT : T.erase w = betheUpTo b L d ∪ U' := by
      ext x
      simp only [T, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hxw, hxd | rfl | hxU'⟩
        · exact Or.inl hxd
        · exact absurd rfl hxw
        · exact Or.inr hxU'
      · rintro (hxd | hxU')
        · exact ⟨fun h => hw_not_Sd (h ▸ hxd), Or.inl hxd⟩
        · exact ⟨fun h => hwU' (h ▸ hxU'), Or.inr (Or.inr hxU')⟩
    have hleaf_w : (T.erase w).filter ((betheTree b L).Adj w) = {pw} := by
      ext x
      rw [herT, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨hxd | hxU', hadj⟩
        · have hx_le : x.1.val ≤ d := (Finset.mem_filter.mp hxd).2
          rcases hadj with hp_wx | hp_xw
          · exfalso; have := hp_wx.1; omega
          · exact betheParent_unique hp_xw hpw_par
        · have hx_eq : x.1.val = d + 1 := (Finset.mem_filter.mp (hU'sub hxU')).2
          exfalso
          rcases hadj with hp_wx | hp_xw
          · have := hp_wx.1; omega
          · have := hp_xw.1; omega
      · rintro rfl
        exact ⟨Or.inl hpw_Sd, Or.inr hpw_par⟩
    rw [speciesSymWeightedSum_erase_leaf (betheTree b L) hwT hleaf_w _ _
          (fun _ _ => W) hW hRow, herT]
    let a₁ := Function.update a₀ pw (a₀ pw * (Ak + (q : ℂ) * Bk))
    let b₁ := Function.update b₀ pw (b₀ pw * (Ak + ((q : ℂ) - (F : ℂ)) * Bk))
    have hcongr : ∀ (fa₁ fa₂ fb₁ fb₂ : BetheVertex b L → ℂ),
        (∀ v ∈ betheUpTo b L d ∪ U', fa₁ v = fa₂ v ∧ fb₁ v = fb₂ v) →
        speciesSymWeightedSum (betheTree b L) (betheUpTo b L d ∪ U') fa₁ fb₁ (fun _ _ => W) hW =
          speciesSymWeightedSum (betheTree b L) (betheUpTo b L d ∪ U') fa₂ fb₂ (fun _ _ => W) hW := by
      intro fa₁ fa₂ fb₁ fb₂ hfg
      unfold speciesSymWeightedSum
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      split_ifs with hsupp
      · congr 1
        refine Finset.prod_congr rfl (fun v hv => ?_)
        cases σ v with
        | none => exact (hfg v hv).1
        | some _ => exact (hfg v hv).2
      · rfl
    rw [hcongr _ (fun v => if v ∈ U' then Ak else a₁ v) _
          (fun v => if v ∈ U' then Bk else b₁ v) ?_]
    · rw [ihU hU'sub a₁ b₁]
      unfold speciesSymWeightedSum
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      split_ifs with hsupp
      · congr 1
        refine Finset.prod_congr rfl (fun v _ => ?_)
        dsimp only
        by_cases hvp : v = pw
        · subst hvp
          have hcard_ins :
              ((insert w U').filter (betheParent b L pw)).card =
                (U'.filter (betheParent b L pw)).card + 1 := by
            rw [Finset.filter_insert]
            simp [hpw_par, hwU']
          rw [hcard_ins, pow_succ']
          cases σ pw <;> { simp [a₁, b₁]; ring }
        · have hnot_par : ¬ betheParent b L v w := fun hp => hvp (betheParent_unique hp hpw_par)
          have hcard_eq :
              ((insert w U').filter (betheParent b L v)).card =
                (U'.filter (betheParent b L v)).card := by
            rw [Finset.filter_insert]
            simp [hnot_par]
          rw [hcard_eq]
          cases σ v <;> simp [a₁, b₁, Function.update_of_ne hvp]
      · rfl
    · intro v hv
      have hvw : v ≠ w := by
        rintro rfl
        rcases Finset.mem_union.mp hv with hwd | hwU
        · exact hw_not_Sd hwd
        · exact hwU' hwU
      by_cases hvp : v = pw
      · subst hvp
        simp [a₁, b₁, hpw_not_ins, hpw_not_U']
      · simp [a₁, b₁, Function.update_of_ne hvp, Finset.mem_insert, hvw]

open Classical in
private lemma betheChildren_card {b L d : ℕ} (hdL : d + 1 ≤ L)
    {v : BetheVertex b L} (hvd : v.1.val = d) :
    ((betheDepthEq b L (d + 1)).filter (betheParent b L v)).card = b := by
  let mkChild (s : Fin b) : BetheVertex b L :=
    ⟨⟨d + 1, by omega⟩, fun j =>
      if hj : j.val < v.1.val then v.2 ⟨j.val, hj⟩ else s⟩
  have himg : (Finset.univ : Finset (Fin b)).image mkChild =
      (betheDepthEq b L (d + 1)).filter (betheParent b L v) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, betheDepthEq]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨by simp [mkChild], by dsimp [mkChild]; omega, fun i j hij => ?_⟩
      dsimp [mkChild]
      have hj_lt : j.val < v.1.val := hij ▸ i.isLt
      rw [dif_pos hj_lt]
      exact congrArg v.2 (Fin.ext hij)
    · rintro ⟨hw_dep, hp⟩
      refine ⟨w.2 ⟨d, by omega⟩, ?_⟩
      refine betheVertex_ext (by dsimp [mkChild]; omega) (fun j₁ j₂ hj12 => ?_)
      dsimp [mkChild] at j₁ hj12 ⊢
      by_cases hj : j₁.val < v.1.val
      · rw [dif_pos hj]
        exact hp.2 ⟨j₁.val, hj⟩ j₂ hj12
      · rw [dif_neg hj]
        have hj1_lt : j₁.val < d + 1 := j₁.isLt
        exact congrArg w.2 (Fin.ext (by dsimp; omega))
  have hinj : Function.Injective mkChild := by
    intro s₁ s₂ heq
    have hval := congrFun (eq_of_heq (Sigma.mk.inj heq).2) ⟨d, Nat.lt_succ_self d⟩
    dsimp only [mkChild] at hval
    have hnlt : ¬ d < v.1.val := by omega
    rwa [dif_neg hnlt, dif_neg hnlt] at hval
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Peeling one depth layer at a time shows `grandPartition (betheTree b L) univ z W` equals
`((A_L + q B_L) : ℂ)` whenever `W` is symmetric and has constant row sum `q - F`. -/
theorem grandPartition_betheTree_eq_AB {b q : ℕ} (L : ℕ) (F z : ℝ)
    (W : Fin q → Fin q → ℂ)
    (hW : IsSymmetricCoupling (fun (_ _ : BetheVertex b L) => W))
    (hRow : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℂ) - (F : ℂ)) :
    grandPartition (betheTree b L) Finset.univ (fun _ _ => (z : ℂ)) (fun _ _ => W) hW =
      (((betheSubtreeAB b q F z L).1 + (q : ℝ) * (betheSubtreeAB b q F z L).2 : ℝ) : ℂ) := by
  classical
  let a_at (k d : ℕ) (v : BetheVertex b L) : ℂ :=
    if v.1.val = d then ((betheSubtreeAB b q F z k).1 : ℂ) else 1
  let b_at (k d : ℕ) (v : BetheVertex b L) : ℂ :=
    if v.1.val = d then ((betheSubtreeAB b q F z k).2 : ℂ) else (z : ℂ)
  have hlayer : ∀ k : ℕ, k ≤ L →
      speciesSymWeightedSum (betheTree b L) (betheUpTo b L L) (fun _ => 1) (fun _ => (z : ℂ))
        (fun _ _ => W) hW =
      speciesSymWeightedSum (betheTree b L) (betheUpTo b L (L - k))
        (a_at k (L - k)) (b_at k (L - k)) (fun _ _ => W) hW := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have ha : a_at 0 L = fun _ => (1 : ℂ) := by funext v; simp [a_at, betheSubtreeAB]
      have hb : b_at 0 L = fun _ => (z : ℂ) := by funext v; simp [b_at, betheSubtreeAB]
      rw [ha, hb]
    | succ k ih =>
      intro hk1
      have hkL : k ≤ L := by omega
      rw [ih hkL]
      set d : ℕ := L - (k + 1)
      have hd1 : L - k = d + 1 := by omega
      have hdL : d + 1 ≤ L := by omega
      rw [hd1]
      have hSup_eq : betheUpTo b L (d + 1) = betheUpTo b L d ∪ betheDepthEq b L (d + 1) := by
        ext v
        simp only [betheUpTo, betheDepthEq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        omega
      set Ak : ℂ := ((betheSubtreeAB b q F z k).1 : ℂ)
      set Bk : ℂ := ((betheSubtreeAB b q F z k).2 : ℂ)
      have ha_init : a_at k (d + 1) = fun v => if v ∈ betheDepthEq b L (d + 1) then Ak else 1 := by
        funext v; simp [a_at, betheDepthEq, Ak]
      have hb_init : b_at k (d + 1) = fun v => if v ∈ betheDepthEq b L (d + 1) then Bk else (z : ℂ) := by
        funext v; simp [b_at, betheDepthEq, Bk]
      rw [hSup_eq, ha_init, hb_init,
        betheLeaves_peel hdL F Ak Bk W hW hRow (betheDepthEq b L (d + 1))
          (Finset.Subset.refl _) (fun _ => 1) (fun _ => (z : ℂ))]
      unfold speciesSymWeightedSum
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      split_ifs with hsupp
      · congr 1
        refine Finset.prod_congr rfl (fun v hv => ?_)
        dsimp only
        have hv_le : v.1.val ≤ d := (Finset.mem_filter.mp hv).2
        by_cases hvd : v.1.val = d
        · rw [betheChildren_card hdL hvd]
          cases σ v with
          | none =>
            dsimp only [a_at, betheSubtreeAB, Ak, Bk]
            rw [if_pos hvd]
            push_cast
            ring
          | some _ =>
            dsimp only [b_at, betheSubtreeAB, Ak, Bk]
            rw [if_pos hvd]
            push_cast
            ring
        · have hchild_zero : ((betheDepthEq b L (d + 1)).filter (betheParent b L v)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw
            obtain ⟨hwL, hpar⟩ := Finset.mem_filter.mp hw
            have hw_eq : w.1.val = d + 1 := (Finset.mem_filter.mp hwL).2
            have := hpar.1
            omega
          rw [hchild_zero, pow_zero, pow_zero]
          cases σ v <;> simp [a_at, b_at, hvd]
      · rfl
  have hSup_full : betheUpTo b L L = Finset.univ := by
    ext v
    simp only [betheUpTo, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Nat.lt_succ_iff.mp v.1.isLt
  have h0_eq := hlayer L le_rfl
  rw [hSup_full, Nat.sub_self] at h0_eq
  let root : BetheVertex b L := ⟨⟨0, Nat.zero_lt_succ L⟩, Fin.elim0⟩
  have hSup0 : betheUpTo b L 0 = {root} := by
    ext v
    simp only [betheUpTo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hv0
      exact betheVertex_ext (by dsimp [root]; omega) (fun _ j _ => j.elim0)
    · rintro rfl
      rfl
  rw [hSup0] at h0_eq
  have hiso_root : (({root} : Finset (BetheVertex b L)).erase root).filter
      ((betheTree b L).Adj root) = ∅ := by simp
  have hroot_mem : root ∈ ({root} : Finset (BetheVertex b L)) := Finset.mem_singleton_self root
  rw [speciesSymWeightedSum_erase_isolated (betheTree b L) hroot_mem hiso_root] at h0_eq
  rw [Finset.erase_singleton, speciesSymWeightedSum_empty, mul_one] at h0_eq
  have hgp_eq :
      grandPartition (betheTree b L) Finset.univ (fun _ _ => (z : ℂ)) (fun _ _ => W) hW =
        speciesSymWeightedSum (betheTree b L) Finset.univ (fun _ => 1) (fun _ => (z : ℂ))
          (fun _ _ => W) hW :=
    grandPartition_eq_speciesSymWeightedSum (betheTree b L) Finset.univ (fun _ => (z : ℂ))
      (fun _ _ => W) hW
  rw [hgp_eq, h0_eq]
  have hr0 : root.1.val = 0 := rfl
  simp only [a_at, b_at, hr0, ↓reduceIte]
  push_cast
  ring

private lemma betheSubtreeAB_pos_at_alphaCrit {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q)
    {F : ℝ} (hF : 0 < F) (h : ℕ) :
    let p := betheSubtreeAB (Δ - 1) q F (-alphaCrit Δ q F) h
    0 < p.1 ∧ p.2 < 0 ∧
      -p.2 / p.1 < rStar Δ q F / (1 + (q : ℝ) * rStar Δ q F) ∧
      0 < p.1 + (q : ℝ) * p.2 := by
  set b : ℕ := Δ - 1
  have hb1 : 1 ≤ b := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hrs_pos, hval_ac, _⟩ := alphaCrit_isGreatest_treeGaugePhi hΔ hq hF
  set ac := alphaCrit Δ q F
  set rs := rStar Δ q F
  have hac_pos : 0 < ac := by
    rw [← hval_ac]; unfold treeGaugePhi; positivity
  induction h with
  | zero =>
    dsimp [betheSubtreeAB]
    have hx0 : ac < rs / (1 + (q : ℝ) * rs) := by
      rw [← hval_ac]
      unfold treeGaugePhi
      have h1Fr : 1 < 1 + F * rs := by have := mul_pos hF hrs_pos; linarith
      have hpow1 : 1 < (1 + F * rs) ^ b := one_lt_pow₀ h1Fr (by omega)
      have hden_pos : 0 < 1 + (q : ℝ) * rs := by positivity
      rw [div_lt_div_iff₀ (mul_pos hden_pos (by linarith)) hden_pos]
      have hmul := mul_lt_mul_of_pos_left hpow1 (mul_pos hrs_pos hden_pos)
      linarith [hmul]
    have hqac : (q : ℝ) * ac < 1 := by
      have hrs_lt : (q : ℝ) * (rs / (1 + (q : ℝ) * rs)) < 1 := by
        rw [mul_div_assoc', div_lt_one (by positivity)]
        linarith
      exact lt_trans (mul_lt_mul_of_pos_left hx0 hq_pos) hrs_lt
    exact ⟨zero_lt_one, by linarith, by simpa using hx0, by linarith⟩
  | succ h ih =>
    obtain ⟨hA_pos, hB_neg, hx_lt, htot_pos⟩ := ih
    set Ah := (betheSubtreeAB b q F (-ac) h).1
    set Bh := (betheSubtreeAB b q F (-ac) h).2
    have hdamp_pos : 0 < Ah + ((q : ℝ) - F) * Bh := by
      have : 0 < F * (-Bh) := mul_pos hF (neg_pos.mpr hB_neg)
      linarith
    have hA1 : 0 < (Ah + (q : ℝ) * Bh) ^ b := pow_pos htot_pos b
    have hB1 : -ac * (Ah + ((q : ℝ) - F) * Bh) ^ b < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (pow_pos hdamp_pos b)
    set xh : ℝ := -Bh / Ah
    have hxh_pos : 0 < xh := div_pos (by linarith) hA_pos
    have h1qxh : 0 < 1 - (q : ℝ) * xh := by
      have hprod : Ah * (1 - (q : ℝ) * xh) = Ah + (q : ℝ) * Bh := by
        dsimp [xh]; field_simp; ring
      exact pos_of_mul_pos_right (by linarith [hprod]) (le_of_lt hA_pos)
    set Rh : ℝ := xh / (1 - (q : ℝ) * xh)
    have hRh_pos : 0 < Rh := div_pos hxh_pos h1qxh
    have hRh_lt : Rh < rs := by
      dsimp [Rh]
      rw [div_lt_iff₀ h1qxh]
      have hx_lt' : xh * (1 + (q : ℝ) * rs) < rs :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + (q : ℝ) * rs)).mp hx_lt
      linarith [hx_lt']
    have hrat_eq : (Ah + ((q : ℝ) - F) * Bh) / (Ah + (q : ℝ) * Bh) = 1 + F * Rh := by
      rw [div_eq_iff (ne_of_gt htot_pos)]
      dsimp [Rh, xh]
      have h1 : 1 - (q : ℝ) * (-Bh / Ah) = (Ah + (q : ℝ) * Bh) / Ah := by
        have := ne_of_gt hA_pos; field_simp; ring
      rw [h1]
      have := ne_of_gt hA_pos
      have := ne_of_gt htot_pos
      field_simp
      ring
    have hx1_eq : -(-ac * (Ah + ((q : ℝ) - F) * Bh) ^ b) / (Ah + (q : ℝ) * Bh) ^ b =
        ac * (1 + F * Rh) ^ b := by
      calc -(-ac * (Ah + ((q : ℝ) - F) * Bh) ^ b) / (Ah + (q : ℝ) * Bh) ^ b
        _ = ac * ((Ah + ((q : ℝ) - F) * Bh) / (Ah + (q : ℝ) * Bh)) ^ b := by
            rw [div_pow]; ring
        _ = ac * (1 + F * Rh) ^ b := by rw [hrat_eq]
    have hx1_lt : -(-ac * (Ah + ((q : ℝ) - F) * Bh) ^ b) / (Ah + (q : ℝ) * Bh) ^ b <
        rs / (1 + (q : ℝ) * rs) := by
      rw [hx1_eq]
      have hpow_lt : (1 + F * Rh) ^ b < (1 + F * rs) ^ b :=
        pow_lt_pow_left₀ (by linarith [mul_lt_mul_of_pos_left hRh_lt hF]) (by positivity) (by omega)
      have hac_rs : ac * (1 + F * rs) ^ b = rs / (1 + (q : ℝ) * rs) := by
        rw [← hval_ac]
        unfold treeGaugePhi
        dsimp [b]
        field_simp
      exact (mul_lt_mul_of_pos_left hpow_lt hac_pos).trans_eq hac_rs
    have htot1_pos : 0 < (Ah + (q : ℝ) * Bh) ^ b +
        (q : ℝ) * (-ac * (Ah + ((q : ℝ) - F) * Bh) ^ b) := by
      have hrs_lt : (q : ℝ) * (rs / (1 + (q : ℝ) * rs)) < 1 := by
        rw [mul_div_assoc', div_lt_one (by positivity)]
        linarith
      have hqx1 := lt_trans (mul_lt_mul_of_pos_left hx1_lt hq_pos) hrs_lt
      rw [mul_div_assoc', div_lt_one hA1] at hqx1
      linarith
    dsimp only [betheSubtreeAB]
    exact ⟨hA1, hB1, hx1_lt, htot1_pos⟩

private lemma betheSubtreeAB_continuous (b q : ℕ) (F : ℝ) (h : ℕ) :
    Continuous (fun z : ℝ => (betheSubtreeAB b q F z h).1) ∧
    Continuous (fun z : ℝ => (betheSubtreeAB b q F z h).2) := by
  induction h with
  | zero =>
    dsimp [betheSubtreeAB]
    exact ⟨continuous_const, continuous_id⟩
  | succ h ih =>
    dsimp [betheSubtreeAB]
    exact ⟨(ih.1.add (continuous_const.mul ih.2)).pow b,
      continuous_id.mul ((ih.1.add (continuous_const.mul ih.2)).pow b)⟩

private lemma betheSubtreeAB_exists_nonpos {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q)
    {F α' : ℝ} (hF : 0 < F) (hac_lt_α' : alphaCrit Δ q F < α') (hα'_le_invq : α' ≤ 1 / (q : ℝ)) :
    ∃ L : ℕ, 1 ≤ L ∧
      (betheSubtreeAB (Δ - 1) q F (-α') L).1 +
        (q : ℝ) * (betheSubtreeAB (Δ - 1) q F (-α') L).2 ≤ 0 := by
  set b : ℕ := Δ - 1
  have hb1 : 1 ≤ b := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hrs_pos, hval_ac, hgreat⟩ := alphaCrit_isGreatest_treeGaugePhi hΔ hq hF
  set ac := alphaCrit Δ q F
  have hac_pos : 0 < ac := by rw [← hval_ac]; unfold treeGaugePhi; positivity
  have hα'_pos : 0 < α' := lt_trans hac_pos hac_lt_α'
  by_cases hcap : α' = 1 / (q : ℝ)
  · refine ⟨1, le_rfl, ?_⟩
    rw [hcap]
    dsimp [betheSubtreeAB]
    have h1 : (1 : ℝ) + (q : ℝ) * -(1 / (q : ℝ)) = 0 := by field_simp; ring
    have h2 : (1 : ℝ) + ((q : ℝ) - F) * -(1 / (q : ℝ)) = F / (q : ℝ) := by field_simp; ring
    rw [h1, h2, zero_pow (by omega : b ≠ 0), zero_add]
    have hFq_pos : 0 < (F / (q : ℝ)) ^ b := pow_pos (div_pos hF hq_pos) b
    have h3 : (q : ℝ) * (-(1 / (q : ℝ)) * (F / (q : ℝ)) ^ b) = -(F / (q : ℝ)) ^ b := by
      field_simp
    linarith
  · have hlt_invq : α' < 1 / (q : ℝ) := lt_of_le_of_ne hα'_le_invq hcap
    have h1qα' : 0 < 1 - (q : ℝ) * α' := by
      have := (lt_div_iff₀ hq_pos).mp hlt_invq
      linarith
    by_contra hall
    simp only [not_exists, not_and, not_le] at hall
    have htot_all : ∀ h : ℕ,
        0 < (betheSubtreeAB b q F (-α') h).1 + (q : ℝ) * (betheSubtreeAB b q F (-α') h).2 := by
      intro h
      cases h with
      | zero => dsimp [betheSubtreeAB]; linarith
      | succ m => exact hall (m + 1) (by omega)
    have harch : ∀ h : ℕ,
        let p := betheSubtreeAB b q F (-α') h
        0 < p.1 ∧ p.2 < 0 ∧ α' + (h : ℝ) * (α' - ac) ≤ -p.2 / p.1 := by
      intro h
      induction h with
      | zero =>
        dsimp [betheSubtreeAB]
        exact ⟨zero_lt_one, by linarith, by ring_nf; exact le_rfl⟩
      | succ h ih =>
        obtain ⟨hAh, hBh, hxh_lb⟩ := ih
        set Ah := (betheSubtreeAB b q F (-α') h).1
        set Bh := (betheSubtreeAB b q F (-α') h).2
        have htot_h : 0 < Ah + (q : ℝ) * Bh := htot_all h
        have hdamp_h : 0 < Ah + ((q : ℝ) - F) * Bh := by
          have : 0 < F * (-Bh) := mul_pos hF (neg_pos.mpr hBh)
          linarith
        have hA1 : 0 < (Ah + (q : ℝ) * Bh) ^ b := pow_pos htot_h b
        have hB1 : -α' * (Ah + ((q : ℝ) - F) * Bh) ^ b < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (pow_pos hdamp_h b)
        set xh : ℝ := -Bh / Ah
        have hxh_pos : 0 < xh := div_pos (by linarith) hAh
        have h1qxh : 0 < 1 - (q : ℝ) * xh := by
          have hprod : Ah * (1 - (q : ℝ) * xh) = Ah + (q : ℝ) * Bh := by
            dsimp [xh]; field_simp; ring
          exact pos_of_mul_pos_right (by linarith [hprod]) (le_of_lt hAh)
        set Rh : ℝ := xh / (1 - (q : ℝ) * xh)
        have hRh_pos : 0 < Rh := div_pos hxh_pos h1qxh
        have hxh_R : xh = Rh / (1 + (q : ℝ) * Rh) := by
          rw [eq_div_iff (by positivity)]
          dsimp [Rh]
          have hne1 : 1 - (q : ℝ) * xh ≠ 0 := ne_of_gt h1qxh
          have hne2 : 1 - xh * (q : ℝ) ≠ 0 := by linarith
          field_simp
          ring
        have hrat_eq : (Ah + ((q : ℝ) - F) * Bh) / (Ah + (q : ℝ) * Bh) = 1 + F * Rh := by
          rw [div_eq_iff (ne_of_gt htot_h)]
          dsimp [Rh, xh]
          have h1 : 1 - (q : ℝ) * (-Bh / Ah) = (Ah + (q : ℝ) * Bh) / Ah := by
            have := ne_of_gt hAh; field_simp; ring
          rw [h1]
          have := ne_of_gt hAh
          have := ne_of_gt htot_h
          field_simp
          ring
        have hx1_eq : -(-α' * (Ah + ((q : ℝ) - F) * Bh) ^ b) / (Ah + (q : ℝ) * Bh) ^ b =
            α' * (1 + F * Rh) ^ b := by
          calc -(-α' * (Ah + ((q : ℝ) - F) * Bh) ^ b) / (Ah + (q : ℝ) * Bh) ^ b
            _ = α' * ((Ah + ((q : ℝ) - F) * Bh) / (Ah + (q : ℝ) * Bh)) ^ b := by
                rw [div_pow]; ring
            _ = α' * (1 + F * Rh) ^ b := by rw [hrat_eq]
        have hphi_le : treeGaugePhi Δ q F Rh ≤ ac := hgreat.2 ⟨Rh, hRh_pos, rfl⟩
        have hstep_gap : xh + (α' - ac) ≤ α' * (1 + F * Rh) ^ b := by
          unfold treeGaugePhi at hphi_le
          have hb_sub : Δ - 1 = b := rfl
          rw [hb_sub] at hphi_le
          have hpow_ge1 : 1 ≤ (1 + F * Rh) ^ b :=
            one_le_pow₀ (by have := mul_pos hF hRh_pos; linarith)
          have hmul_le : Rh / (1 + (q : ℝ) * Rh) ≤ ac * (1 + F * Rh) ^ b := by
            have hden_pos : 0 < (1 + (q : ℝ) * Rh) * (1 + F * Rh) ^ b := by positivity
            have h1 := (div_le_iff₀ hden_pos).mp hphi_le
            exact (div_le_iff₀ (by positivity : 0 < 1 + (q : ℝ) * Rh)).mpr (by linarith [h1])
          have hgap_pow : α' - ac ≤ (α' - ac) * (1 + F * Rh) ^ b :=
            le_mul_of_one_le_right (by linarith) hpow_ge1
          have hadd : ac * (1 + F * Rh) ^ b + (α' - ac) * (1 + F * Rh) ^ b =
              α' * (1 + F * Rh) ^ b := by ring
          rw [hxh_R]
          linarith [hmul_le, hgap_pow, hadd]
        have hx1_lb : α' + ((h + 1 : ℕ) : ℝ) * (α' - ac) ≤
            -(-α' * (Ah + ((q : ℝ) - F) * Bh) ^ b) / (Ah + (q : ℝ) * Bh) ^ b := by
          rw [hx1_eq, Nat.cast_add, Nat.cast_one]
          linarith [hxh_lb, hstep_gap]
        dsimp only [betheSubtreeAB]
        exact ⟨hA1, hB1, hx1_lb⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 / (q : ℝ)) / (α' - ac))
    have hgap_pos : 0 < α' - ac := by linarith
    have hN_gt : 1 / (q : ℝ) < (N : ℝ) * (α' - ac) := (div_lt_iff₀ hgap_pos).mp hN
    obtain ⟨hAN, _, hxN_lb⟩ := harch N
    have htot_N := htot_all N
    set AN := (betheSubtreeAB b q F (-α') N).1
    set BN := (betheSubtreeAB b q F (-α') N).2
    have hqxN_lt1 : -BN / AN < 1 / (q : ℝ) := by
      rw [div_lt_div_iff₀ hAN hq_pos]
      linarith
    linarith

/-- **Theorem 4(b, `Δ ≥ 2` Finite Bethe-Tree Phase-Transition Sharpness):**
For every `Δ ≥ 2`, `q ≥ 1`, `F > 0`, real symmetric coupling `W : Fin q → Fin q → ℝ` with
constant row sum `∑_{c'} W c c' = q - F`, and every `α > α_c(Δ, q, F)`, there exist a finite depth
`L ≥ 1` and a real parameter `α₀` with `α_c(Δ, q, F) < α₀ ≤ α` such that `betheTree (Δ - 1) L` is
acyclic, has maximum degree `≤ Δ`, and satisfies `Ξ_{T_L}(-α₀; W) = 0`. -/
theorem bethe_tree_zero_above_alphaCrit {Δ q : ℕ} (hΔ : 2 ≤ Δ) (hq : 1 ≤ q)
    {F : ℝ} (hF : 0 < F)
    (W : Fin q → Fin q → ℝ)
    (hW_sym : ∀ c c', W c c' = W c' c)
    (hRow : ∀ c : Fin q, ∑ c' : Fin q, W c c' = (q : ℝ) - F)
    {α : ℝ} (hα : alphaCrit Δ q F < α) :
    ∃ (L : ℕ) (α₀ : ℝ)
      (hW : IsSymmetricCoupling (fun (_ _ : BetheVertex (Δ - 1) L) (c c' : Fin q) => (W c c' : ℂ))),
      1 ≤ L ∧
      alphaCrit Δ q F < α₀ ∧ α₀ ≤ α ∧
      (betheTree (Δ - 1) L).IsAcyclic ∧
      (∀ v : BetheVertex (Δ - 1) L, (betheTree (Δ - 1) L).degree v ≤ Δ) ∧
      grandPartition (betheTree (Δ - 1) L) Finset.univ (fun _ _ => -(α₀ : ℂ))
        (fun _ _ c c' => (W c c' : ℂ)) hW = 0 := by
  set b : ℕ := Δ - 1
  have hb_add : b + 1 = Δ := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨hrs_pos, _, _⟩ := alphaCrit_isGreatest_treeGaugePhi hΔ hq hF
  set ac := alphaCrit Δ q F
  set rs := rStar Δ q F
  have hqac_lt1 : (q : ℝ) * ac < 1 := by
    have hrs_lt : (q : ℝ) * (rs / (1 + (q : ℝ) * rs)) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      linarith
    have hx0 : ac < rs / (1 + (q : ℝ) * rs) := by
      simpa [betheSubtreeAB, ac, rs] using (betheSubtreeAB_pos_at_alphaCrit hΔ hq hF 0).2.2.1
    exact lt_trans (mul_lt_mul_of_pos_left hx0 hq_pos) hrs_lt
  have hac_lt_invq : ac < 1 / (q : ℝ) := (lt_div_iff₀ hq_pos).mpr (by linarith)
  set α' : ℝ := min α (1 / (q : ℝ))
  have hac_lt_α' : ac < α' := lt_min hα hac_lt_invq
  have hα'_le_α : α' ≤ α := min_le_left _ _
  have hα'_le_invq : α' ≤ 1 / (q : ℝ) := min_le_right _ _
  obtain ⟨L, hL1, hflip_L⟩ := betheSubtreeAB_exists_nonpos hΔ hq hF hac_lt_α' hα'_le_invq
  let g (t : ℝ) : ℝ :=
    (betheSubtreeAB b q F (-t) L).1 + (q : ℝ) * (betheSubtreeAB b q F (-t) L).2
  have hg_cont : Continuous g := by
    obtain ⟨hc1, hc2⟩ := betheSubtreeAB_continuous b q F L
    exact (hc1.comp continuous_neg).add (continuous_const.mul (hc2.comp continuous_neg))
  have hg_ac_pos : 0 < g ac := (betheSubtreeAB_pos_at_alphaCrit hΔ hq hF L).2.2.2
  have hg_α'_le : g α' ≤ 0 := hflip_L
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g α') (g ac) := ⟨hg_α'_le, le_of_lt hg_ac_pos⟩
  obtain ⟨α₀, ⟨hα₀_ge, hα₀_le⟩, hg0⟩ :=
    intermediate_value_Icc' (le_of_lt hac_lt_α') hg_cont.continuousOn hzero_mem
  have hα₀_gt : ac < α₀ :=
    lt_of_le_of_ne hα₀_ge (fun heq => by rw [← heq] at hg0; linarith [hg_ac_pos])
  have hWC : IsSymmetricCoupling
      (fun (_ _ : BetheVertex (Δ - 1) L) (c c' : Fin q) => (W c c' : ℂ)) :=
    fun _ _ c c' => congrArg Complex.ofReal (hW_sym c c')
  refine ⟨L, α₀, hWC,
    hL1, hα₀_gt, le_trans hα₀_le hα'_le_α, betheTree_isAcyclic b L, ?_, ?_⟩
  · intro v
    rw [← hb_add]
    exact betheTree_degree_le b L v
  · have hRowC : ∀ c : Fin q, ∑ c' : Fin q, (W c c' : ℂ) = (q : ℂ) - (F : ℂ) := by
      intro c
      have hc := congrArg Complex.ofReal (hRow c)
      push_cast at hc
      exact hc
    have hneg : (-(α₀ : ℂ)) = ((-α₀ : ℝ) : ℂ) := by push_cast; ring
    simp_rw [hneg]
    rw [grandPartition_betheTree_eq_AB L F (-α₀) (fun c c' => (W c c' : ℂ)) hWC hRowC]
    change (g α₀ : ℂ) = 0
    rw [hg0, Complex.ofReal_zero]

/-- **Theorem 4(c) (Sharpness of `α_c(Δ, q, F)` Across the Full Dissipative Range `0 < F ≤ 2q`):**
For every `q ≥ 1` and `0 < F ≤ 2q`, `uniformDissipativeMatrix q F` (`W_{c, c'} = 1 - F / q`) is
symmetric, satisfies `|W_{c, c'}| ≤ 1`, Boltzmann row sum `q - F`, and complex Mayer row sum `F`,
and furnishes admissible dissipative finite-graph witnesses matching every hypothesis of
`polydisk_zero_free_open` and `polydisk_zero_free_closed`: an exact boundary zero at
`-α_c(1, q, F)` on `K_2` (`Δ = 1`) and, for every `Δ ≥ 2` and `α > α_c(Δ, q, F)`, a finite
`(Δ - 1)`-ary Bethe tree of degree `≤ Δ` with an exact real negative zero `-α₀` satisfying
`α_c(Δ, q, F) < α₀ ≤ α`. -/
theorem uniformDissipativeMatrix_polydisk_sharp {q : ℕ} (hq : 1 ≤ q)
    {F : ℝ} (hF_pos : 0 < F) (hF_le : F ≤ 2 * (q : ℝ)) :
    (∀ c c' : Fin q, uniformDissipativeMatrix q F c c' = uniformDissipativeMatrix q F c' c) ∧
      (∀ c c' : Fin q, |uniformDissipativeMatrix q F c c'| ≤ 1) ∧
      (∀ c : Fin q, ∑ c' : Fin q, uniformDissipativeMatrix q F c c' = (q : ℝ) - F) ∧
      (∀ c : Fin q, ∑ c' : Fin q, ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ = F) ∧
      (∃ hW : IsSymmetricCoupling
          (fun (_ _ : Fin 2) (c c' : Fin q) => (uniformDissipativeMatrix q F c c' : ℂ)),
        (∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v ≤ 1) ∧
        IsDissipativeCoupling (⊤ : SimpleGraph (Fin 2))
          (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) ∧
        (∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj u v → ∀ c : Fin q,
          ∑ c' : Fin q, ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ ≤ F) ∧
        grandPartition (⊤ : SimpleGraph (Fin 2)) Finset.univ
          (fun _ _ => -(alphaCrit 1 q F : ℂ))
          (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) hW = 0) ∧
      (∀ {Δ : ℕ}, 2 ≤ Δ → ∀ {α : ℝ}, alphaCrit Δ q F < α →
        ∃ (L : ℕ) (α₀ : ℝ)
          (hW : IsSymmetricCoupling
            (fun (_ _ : BetheVertex (Δ - 1) L) (c c' : Fin q) =>
              (uniformDissipativeMatrix q F c c' : ℂ))),
          1 ≤ L ∧
          alphaCrit Δ q F < α₀ ∧ α₀ ≤ α ∧
          (betheTree (Δ - 1) L).IsAcyclic ∧
          (∀ v : BetheVertex (Δ - 1) L, (betheTree (Δ - 1) L).degree v ≤ Δ) ∧
          IsDissipativeCoupling (betheTree (Δ - 1) L)
            (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) ∧
          (∀ u v : BetheVertex (Δ - 1) L, (betheTree (Δ - 1) L).Adj u v → ∀ c : Fin q,
            ∑ c' : Fin q, ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ ≤ F) ∧
          grandPartition (betheTree (Δ - 1) L) Finset.univ (fun _ _ => -(α₀ : ℂ))
            (fun _ _ c c' => (uniformDissipativeMatrix q F c c' : ℂ)) hW = 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv_pos : 0 < F / (q : ℝ) := div_pos hF_pos hq_pos
  have hdiv_le2 : F / (q : ℝ) ≤ 2 := (div_le_iff₀ hq_pos).mpr hF_le
  have hsym : ∀ c c' : Fin q,
      uniformDissipativeMatrix q F c c' = uniformDissipativeMatrix q F c' c :=
    fun _ _ => rfl
  have hdiss_abs : ∀ c c' : Fin q, |uniformDissipativeMatrix q F c c'| ≤ 1 := by
    intro _ _
    unfold uniformDissipativeMatrix
    rw [abs_le]
    constructor <;> linarith
  have hrow : ∀ c : Fin q, ∑ c' : Fin q, uniformDissipativeMatrix q F c c' = (q : ℝ) - F := by
    intro c
    have hterm_r : ∀ c' : Fin q, uniformDissipativeMatrix q F c c' = 1 - F / (q : ℝ) := fun _ => rfl
    rw [Finset.sum_congr rfl (fun c' _ => hterm_r c'), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmayer : ∀ c : Fin q,
      ∑ c' : Fin q, ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ = F := by
    intro c
    have hterm : ∀ c' : Fin q,
        ‖(1 : ℂ) - (uniformDissipativeMatrix q F c c' : ℂ)‖ = F / (q : ℝ) := by
      intro c'
      have hval : uniformDissipativeMatrix q F c c' = 1 - F / (q : ℝ) := rfl
      rw [hval]
      have hdiff : (1 : ℂ) - ((1 - F / (q : ℝ) : ℝ) : ℂ) = ((F / (q : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdiv_pos]
    rw [Finset.sum_congr rfl (fun c' _ => hterm c'), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ F (ne_of_gt hq_pos)
  refine ⟨hsym, hdiss_abs, hrow, hmayer, ?_, ?_⟩
  · have hW2 : IsSymmetricCoupling
        (fun (_ _ : Fin 2) (c c' : Fin q) => (uniformDissipativeMatrix q F c c' : ℂ)) :=
      fun _ _ _ _ => rfl
    have hrowC : ∀ c : Fin q,
        ∑ c' : Fin q, (uniformDissipativeMatrix q F c c' : ℂ) = (q : ℂ) - (F : ℂ) := by
      intro c
      have hc := congrArg Complex.ofReal (hrow c)
      push_cast at hc
      exact hc
    refine ⟨hW2, (fun v => by fin_cases v <;> decide), ?_, ?_, ?_⟩
    · intro _ _ _ c c'
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hdiss_abs c c'
    · intro _ _ _ c
      exact le_of_eq (hmayer c)
    · exact K2_boundary_zero hq hF_pos
        (fun c c' => (uniformDissipativeMatrix q F c c' : ℂ)) hW2 hrowC
  · intro Δ hΔ α hα
    obtain ⟨L, α₀, hWB, hL1, hα₀_gt, hα₀_le, hacyc, hdeg, hzero⟩ :=
      bethe_tree_zero_above_alphaCrit hΔ hq hF_pos (uniformDissipativeMatrix q F) hsym hrow hα
    refine ⟨L, α₀, hWB, hL1, hα₀_gt, hα₀_le, hacyc, hdeg, ?_, ?_, hzero⟩
    · intro _ _ _ c c'
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hdiss_abs c c'
    · intro _ _ _ c
      exact le_of_eq (hmayer c)

end MultiSpeciesLatticeGas

