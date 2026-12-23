/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648).
Independent Researcher, Spokane, Washington, USA.

Verified Solution (`Solution.lean`):
Discharges every single canonical statement in `Challenge.lean` directly from
`CrownSweep.*` with zero `sorry`, zero `axiom`, zero `native_decide`, and zero Mathlib.
-/
import Challenge
import CrownSweep

namespace CrownSweep.Solution

open CrownSweep.Challenge
open CrownSweep.ErdosMultiplicationTable
open CrownSweep.SuperKovacsAG3
open CrownSweep.SubfieldAndBaerAG3
open CrownSweep.Fp3SliceRank
open CrownSweep.PachPalinczaZ6Sweep
open CrownSweep.SarkozyCompositeLift

theorem solve_multTableTwoSieve : Statement_MultTableTwoSieve :=
  multTableSize_two_sieve

theorem solve_erdosMultiplicationTableZeroDensity : Statement_ErdosMultiplicationTableZeroDensity :=
  erdos_multiplication_table_zero_density

theorem solve_superKovacsOmega : Statement_SuperKovacsOmega :=
  super_kovacs_omega_p_three_halves

theorem solve_superKovacsExplicitBeat : Statement_SuperKovacsExplicitBeat :=
  super_kovacs_explicit_beats_one_eighth

theorem solve_subfieldAG3ZeroDeletion : Statement_SubfieldAG3ZeroDeletion :=
  fun E ℓ hℓ => E.subfield_ag3_zero_deletion ℓ hℓ

theorem solve_baerConeAG3Bound : Statement_BaerConeAG3Bound :=
  fun B => B.baer_cone_ag3_bound

theorem solve_ag3_f9_subfield : Statement_AG3_F9_Subfield :=
  ag3_f9_subfield_ge_516

theorem solve_ag3_f25_subfield : Statement_AG3_F25_Subfield :=
  ag3_f25_subfield_ge_13846

theorem solve_ag3_f9_baer : Statement_AG3_F9_Baer :=
  ag3_f9_baer_ge_520

theorem solve_ag3_f25_baer : Statement_AG3_F25_Baer :=
  ag3_f25_baer_ge_14136

theorem solve_ellenbergGijswijtF3 : Statement_EllenbergGijswijtF3 :=
  ellenberg_gijswijt_f3

theorem solve_affineSubspace3APSupersat : Statement_AffineSubspace3APSupersat :=
  fun hn hmn S => affine_subspace_3ap_supersat hn hmn S

theorem solve_r6_z6_beatsPachPalinczaAllN : Statement_R6_Z6_BeatsPachPalinczaAllN :=
  r6_z6_beats_pach_palincza_all_n

theorem solve_r6_z6_beats5709AllN : Statement_R6_Z6_Beats5709AllN :=
  r6_z6_beats_5709_all_n

theorem solve_r6_z6_cubeGe118 : Statement_R6_Z6_CubeGe118 :=
  r6_z6_cube_ge_118

theorem solve_sarkozyAllNBeatsKrachun07531 : Statement_SarkozyAllNBeatsKrachun07531 :=
  sarkozy_all_N_beats_krachun_07531

end CrownSweep.Solution
