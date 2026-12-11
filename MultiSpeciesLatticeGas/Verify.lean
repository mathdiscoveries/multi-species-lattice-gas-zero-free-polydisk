/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import MultiSpeciesLatticeGas

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Axiom Verification Audit for `MultiSpeciesLatticeGas`

Runs 68 explicit `#print axioms` commands across named public definitions, instances, and
theorems spanning the six implementation modules of `MultiSpeciesLatticeGas` (distinct from
`Sanity.lean`'s 73 public test/witness theorems and compiler-generated projections/recursors).
Only `{propext, Classical.choice, Quot.sound}` are permitted (`Challenge.lean` holds 27
intentional Palomar Comparator proof placeholders; `Solution.lean` re-exports the library).

Generated and checked by AI systems.
-/

-- 1. Core Definitions (Defs.lean)
#print axioms MultiSpeciesLatticeGas.IsSymmetricCoupling
#print axioms MultiSpeciesLatticeGas.IsDissipativeCoupling
#print axioms MultiSpeciesLatticeGas.siteBondWeight
#print axioms MultiSpeciesLatticeGas.grandPartition
#print axioms MultiSpeciesLatticeGas.dampedFugacity
#print axioms MultiSpeciesLatticeGas.rescaledSiteFugacity
#print axioms MultiSpeciesLatticeGas.pinnedOccupationRatio
#print axioms MultiSpeciesLatticeGas.rStar
#print axioms MultiSpeciesLatticeGas.treeGaugePhi
#print axioms MultiSpeciesLatticeGas.alphaCrit
#print axioms MultiSpeciesLatticeGas.scottSokalPhi
#print axioms MultiSpeciesLatticeGas.bfpsPhi
#print axioms MultiSpeciesLatticeGas.temmelPhi
#print axioms MultiSpeciesLatticeGas.pottsCoupling3
#print axioms MultiSpeciesLatticeGas.widomRowlinsonCoupling3
#print axioms MultiSpeciesLatticeGas.BetheVertex
#print axioms MultiSpeciesLatticeGas.betheParent
#print axioms MultiSpeciesLatticeGas.betheTree
#print axioms MultiSpeciesLatticeGas.instDecidableRelBetheTree
#print axioms MultiSpeciesLatticeGas.begCoupling
#print axioms MultiSpeciesLatticeGas.ringTransferMatrix
#print axioms MultiSpeciesLatticeGas.ringModeDenomPlus
#print axioms MultiSpeciesLatticeGas.bipartiteAlpha
#print axioms MultiSpeciesLatticeGas.uniformDissipativeMatrix

-- 2. Deletion–Damping & Single-Site Ratio (DeletionDamping.lean)
#print axioms MultiSpeciesLatticeGas.edgeLiftWeight
#print axioms MultiSpeciesLatticeGas.grandPartition_congr_lam
#print axioms MultiSpeciesLatticeGas.grandPartition_empty
#print axioms MultiSpeciesLatticeGas.grandPartition_zero_lam
#print axioms MultiSpeciesLatticeGas.grandPartition_erase_add_damped
#print axioms MultiSpeciesLatticeGas.pinnedOccupationRatio_one_add_sum
#print axioms MultiSpeciesLatticeGas.grandPartition_update_site_ratio

-- 3. Inhomogeneous Tree-Gauge & Bounded-Degree Polydisks (PolydiskZeroFree.lean)
#print axioms MultiSpeciesLatticeGas.single_neighbor_damping_bound_sub
#print axioms MultiSpeciesLatticeGas.single_neighbor_damping_bound
#print axioms MultiSpeciesLatticeGas.rStar_pos_and_quad
#print axioms MultiSpeciesLatticeGas.grandPartition_norm_ge_pow
#print axioms MultiSpeciesLatticeGas.alphaCrit_low_degree_identities
#print axioms MultiSpeciesLatticeGas.polydisk_zero_free_open
#print axioms MultiSpeciesLatticeGas.polydisk_zero_free_closed
#print axioms MultiSpeciesLatticeGas.ferromagnetic_K11_lee_yang_counterexample

-- 4. Prior Cluster-Expansion Dominance (PriorBoundDominance.lean)
#print axioms MultiSpeciesLatticeGas.bernoulli_sos_isGreatest
#print axioms MultiSpeciesLatticeGas.alphaCrit_isGreatest_treeGaugePhi
#print axioms MultiSpeciesLatticeGas.scottSokal_isGreatest_eq_alphaCrit_succ
#print axioms MultiSpeciesLatticeGas.scott_sokal_soft_strict_lt
#print axioms MultiSpeciesLatticeGas.bfps_strict_lt
#print axioms MultiSpeciesLatticeGas.temmel_scub_strict_lt
#print axioms MultiSpeciesLatticeGas.shifted_species_strict_lt

-- 5. Tree Mayer-Sum Universality & Bethe-Tree Sharpness (TreeUniversality.lean)
#print axioms MultiSpeciesLatticeGas.speciesSymWeightedSum
#print axioms MultiSpeciesLatticeGas.exists_active_degree_le_one_of_isAcyclic
#print axioms MultiSpeciesLatticeGas.grandPartition_forest_mayer_universal
#print axioms MultiSpeciesLatticeGas.K3_potts_sub_widomRowlinson
#print axioms MultiSpeciesLatticeGas.K2_boundary_zero
#print axioms MultiSpeciesLatticeGas.betheTree_isAcyclic
#print axioms MultiSpeciesLatticeGas.betheTree_degree_le
#print axioms MultiSpeciesLatticeGas.betheSubtreeAB
#print axioms MultiSpeciesLatticeGas.grandPartition_betheTree_eq_AB
#print axioms MultiSpeciesLatticeGas.bethe_tree_zero_above_alphaCrit
#print axioms MultiSpeciesLatticeGas.uniformDissipativeMatrix_polydisk_sharp

-- 6. Periodic Ring Transfer Matrix & Bipartite Bidisks (PeriodicRingAndBipartite.lean)
#print axioms MultiSpeciesLatticeGas.matrix_pow_trace_eq_sum_cyclic
#print axioms MultiSpeciesLatticeGas.ringTransferMatrix_pow_trace
#print axioms MultiSpeciesLatticeGas.ring_grandPartition_transfer_trace
#print axioms MultiSpeciesLatticeGas.ringMode_roots_spec
#print axioms MultiSpeciesLatticeGas.ring_disorder_variety_exact_zero
#print axioms MultiSpeciesLatticeGas.ring_real_zero_sandwich
#print axioms MultiSpeciesLatticeGas.ring_real_zero_sandwich_unconditional
#print axioms MultiSpeciesLatticeGas.bipartite_bidisk_zero_free
#print axioms MultiSpeciesLatticeGas.bipartite_asymmetric_strict_enhancement
#print axioms MultiSpeciesLatticeGas.bipartite_lieb_dice_heavyhex_certificates
#print axioms MultiSpeciesLatticeGas.bipartite_lieb_dice_heavyhex_zero_free
