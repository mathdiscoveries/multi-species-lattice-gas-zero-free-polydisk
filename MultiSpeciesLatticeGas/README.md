# `MultiSpeciesLatticeGas` Library Overview

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Module Map

- `Defs.lean`: Shared public definitions (`IsSymmetricCoupling`, `IsDissipativeCoupling`, `siteBondWeight`, `grandPartition`, `dampedFugacity`, `rescaledSiteFugacity`, `pinnedOccupationRatio`, `rStar`, `treeGaugePhi`, `alphaCrit`, `scottSokalPhi`, `bfpsPhi`, `temmelPhi`, `pottsCoupling3`, `widomRowlinsonCoupling3`, `BetheVertex`, `betheParent`, `betheTree`, `instDecidableRelBetheTree`, `begCoupling`, `ringTransferMatrix`, `ringModeDenomPlus`, `bipartiteAlpha`, `uniformDissipativeMatrix`), mirrored verbatim in `../Challenge.lean`.
- `DeletionDamping.lean`: Theorem 1 (`grandPartition_erase_add_damped`, `pinnedOccupationRatio_one_add_sum`, `grandPartition_update_site_ratio`).
- `PolydiskZeroFree.lean`: Theorem 2 (`single_neighbor_damping_bound`, `rStar_pos_and_quad`, `grandPartition_norm_ge_pow`, `polydisk_zero_free_open`, `polydisk_zero_free_closed`, `ferromagnetic_K11_lee_yang_counterexample`).
- `PriorBoundDominance.lean`: Theorem 3 (`alphaCrit_isGreatest_treeGaugePhi`, `scott_sokal_soft_strict_lt`, `bfps_strict_lt`, `temmel_scub_strict_lt`, `shifted_species_strict_lt`).
- `TreeUniversality.lean`: Theorem 4 (`grandPartition_forest_mayer_universal`, `K3_potts_sub_widomRowlinson`, `K2_boundary_zero`, `bethe_tree_zero_above_alphaCrit`, `uniformDissipativeMatrix_polydisk_sharp`).
- `PeriodicRingAndBipartite.lean`: Theorems 5 and 6 (`ring_grandPartition_transfer_trace`, `ring_disorder_variety_exact_zero`, `ring_real_zero_sandwich`, `ring_real_zero_sandwich_unconditional`, `bipartite_bidisk_zero_free`, `bipartite_asymmetric_strict_enhancement`, `bipartite_lieb_dice_heavyhex_certificates`, `bipartite_lieb_dice_heavyhex_zero_free`).
- `Sanity.lean`: Affirmative and negative tests for every public specification definition (`48` tests) and non-vacuity witnesses for every binder-bearing compared theorem (`25` witnesses; `73` public Sanity theorems total).
- `Verify.lean`: `68` explicit `#print axioms` commands covering named public declarations across the six implementation modules (distinct from `Sanity.lean`'s `73` separate public test/witness theorems and compiler-generated projections/recursors; in the audited `MultiSpeciesLatticeGas` library and its `Solution.lean` re-export: `0 sorry`, `0 native_decide`, and standard axioms `{propext, Classical.choice, Quot.sound}` only, while `Challenge.lean` intentionally holds `27` Palomar Comparator proof placeholders).
