/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Independent Researcher, Spokane, Washington, USA.

Axiom Audit (`VerifyAxioms.lean`):
Audits `#print axioms` on EVERY crown theorem across all four pillars, every `Solution.*`
entry point, and every non-vacuity / adversarial control theorem.
Expected axioms: STRICT subset of `[propext, Classical.choice, Quot.sound]`
(ZERO `sorryAx`, ZERO `Lean.ofReduceBool` / `native_decide`, ZERO custom axioms!).
-/
import CrownSweep
import Solution

-- Pillar 1: Erdős (1955) Multiplication Table
#print axioms CrownSweep.ErdosMultiplicationTable.multTableSize_two_sieve
#print axioms CrownSweep.ErdosMultiplicationTable.erdos_multiplication_table_zero_density

-- Pillar 2A: All-Prime Super-Kovács ω(p^{3/2}) Crown in AG(3, F_p)
#print axioms CrownSweep.SuperKovacsAG3.super_kovacs_omega_p_three_halves
#print axioms CrownSweep.SuperKovacsAG3.super_kovacs_explicit_beats_one_eighth

-- Pillar 2B: All-q^2 Subfield & Disjoint Baer-Cone Crowns in AG(3, F_{q^2})
#print axioms CrownSweep.SubfieldAndBaerAG3.QuadExtData.subfield_ag3_zero_deletion
#print axioms CrownSweep.SubfieldAndBaerAG3.DisjointBaerCubic.baer_cone_ag3_bound
#print axioms CrownSweep.SubfieldAndBaerAG3.ag3_f9_subfield_ge_516
#print axioms CrownSweep.SubfieldAndBaerAG3.ag3_f25_subfield_ge_13846
#print axioms CrownSweep.SubfieldAndBaerAG3.ag3_f9_baer_ge_520
#print axioms CrownSweep.SubfieldAndBaerAG3.ag3_f25_baer_ge_14136

-- Pillar 3: Complete Two-Sided Sweep of Pach–Palincza (2022) on (ℤ/6ℤ)^n
#print axioms CrownSweep.Fp3SliceRank.ellenberg_gijswijt_f3
#print axioms CrownSweep.Fp3SliceRank.M3_le_1722_div_625
#print axioms CrownSweep.PachPalinczaZ6Sweep.affine_subspace_3ap_supersat
#print axioms CrownSweep.PachPalinczaZ6Sweep.universal_fiber_6ap_bound
#print axioms CrownSweep.PachPalinczaZ6Sweep.r6_z6_beats_pach_palincza_all_n
#print axioms CrownSweep.PachPalinczaZ6Sweep.r6_z6_beats_5709_all_n
#print axioms CrownSweep.PachPalinczaZ6Sweep.r6_z6_cube_ge_118

-- Pillar 4: All-Integer Composite Krachun + Naslund K_17 Furstenberg–Sárközy Lift (> 0.7531)
#print axioms CrownSweep.SarkozyCompositeLift.composite_glued_set_square_diff_free
#print axioms CrownSweep.SarkozyCompositeLift.composite_next_scale_lt_card_7531
#print axioms CrownSweep.SarkozyCompositeLift.sarkozy_all_N_beats_krachun_07531

-- Non-Vacuity & Adversarial Negative Controls
#print axioms CrownSweep.NonVacuityAndControls.isPrime_9000011
#print axioms CrownSweep.NonVacuityAndControls.super_kovacs_nonvacuous_at_9000011
#print axioms CrownSweep.NonVacuityAndControls.ag3_f3_cube_minus_one_line_free
#print axioms CrownSweep.NonVacuityAndControls.ag3_f3_full_not_line_free
#print axioms CrownSweep.NonVacuityAndControls.ag3_f9_full_not_line_free
#print axioms CrownSweep.NonVacuityAndControls.f3_dim2_cap_4
#print axioms CrownSweep.NonVacuityAndControls.f3_dim1_full_not_3ap_free
#print axioms CrownSweep.NonVacuityAndControls.z6_dim1_full_not_6ap_free
#print axioms CrownSweep.NonVacuityAndControls.z6_dim3_full_not_6ap_free
#print axioms CrownSweep.NonVacuityAndControls.sarkozy_witness_0_2_free
#print axioms CrownSweep.NonVacuityAndControls.sarkozy_negative_0_4

-- All 16 Canonical Solution Entry Points
#print axioms CrownSweep.Solution.solve_multTableTwoSieve
#print axioms CrownSweep.Solution.solve_erdosMultiplicationTableZeroDensity
#print axioms CrownSweep.Solution.solve_superKovacsOmega
#print axioms CrownSweep.Solution.solve_superKovacsExplicitBeat
#print axioms CrownSweep.Solution.solve_subfieldAG3ZeroDeletion
#print axioms CrownSweep.Solution.solve_baerConeAG3Bound
#print axioms CrownSweep.Solution.solve_ag3_f9_subfield
#print axioms CrownSweep.Solution.solve_ag3_f25_subfield
#print axioms CrownSweep.Solution.solve_ag3_f9_baer
#print axioms CrownSweep.Solution.solve_ag3_f25_baer
#print axioms CrownSweep.Solution.solve_ellenbergGijswijtF3
#print axioms CrownSweep.Solution.solve_affineSubspace3APSupersat
#print axioms CrownSweep.Solution.solve_r6_z6_beatsPachPalinczaAllN
#print axioms CrownSweep.Solution.solve_r6_z6_beats5709AllN
#print axioms CrownSweep.Solution.solve_r6_z6_cubeGe118
#print axioms CrownSweep.Solution.solve_sarkozyAllNBeatsKrachun07531
