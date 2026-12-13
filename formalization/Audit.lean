import RiemannCurve
import Lean.Util.CollectAxioms
import Lean.Compiler.Old
import Lean.Elab.Command

/-! Audit transitive axiom dependencies of every declaration in `RiemannCurve`
(adapted from the companion's `Audit.lean`). -/
open Lean Elab Command in
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut observed : Array Name := #[]
  for (name, info) in env.constants.toList do
    if !(`RiemannCurve).isPrefixOf name then continue
    if info.isUnsafe then
      match Compiler.isUnsafeRecName? name with
      | some parent =>
        if let some checked := env.find? parent then
          unless checked.isUnsafe do continue
      | none => pure ()
      throwError "unsafe project declaration: {name}"
    count := count + 1
    if info.isTheorem then proofs := proofs + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "unexpected axiom {ax} in {name}"
      unless observed.contains ax do observed := observed.push ax
  if count == 0 then throwError "empty namespace"
  logInfo m!"Theorem declarations in scope: {proofs}."
  logInfo m!"Checked {count} declarations in RiemannCurve. Transitive axioms: {observed}."

#print axioms RiemannCurve.integral_norm_sq_increment
#print axioms RiemannCurve.curve_partition
#print axioms RiemannCurve.image_cover
#print axioms RiemannCurve.scalar_cover
#print axioms RiemannCurve.upper_bounds
#print axioms RiemannCurve.theoremA_of_inputs
#print axioms RiemannCurve.theta_inv
#print axioms RiemannCurve.lemma_theta
#print axioms RiemannCurve.cylinder_norm
#print axioms RiemannCurve.cusp
#print axioms RiemannCurve.lemma_odd
#print axioms RiemannCurve.theoremB
#print axioms RiemannCurve.critical_F3
#print axioms RiemannCurve.criticalInput
#print axioms RiemannCurve.theoremA_of_lower
#print axioms RiemannCurve.wPrim_real
#print axioms RiemannCurve.hasDerivAt_Dn
#print axioms RiemannCurve.fS_word
#print axioms RiemannCurve.lemma_nonconstant
#print axioms RiemannCurve.finite_order
#print axioms RiemannCurve.lemma_tangent
#print axioms RiemannCurve.measurePreserving_Smap
#print axioms RiemannCurve.ergodic_Smap
#print axioms RiemannCurve.birkhoff_ergodic
#print axioms RiemannCurve.condExp_comp_mp
#print axioms RiemannCurve.cvar_zero_transfer
#print axioms RiemannCurve.G_rel
#print axioms RiemannCurve.rank_dichotomy_one
#print axioms RiemannCurve.rank_dichotomy_two
#print axioms RiemannCurve.x_determined_one
#print axioms RiemannCurve.x_determined_two
#print axioms RiemannCurve.integral_gk
#print axioms RiemannCurve.mixR_eq
#print axioms RiemannCurve.deBruijn
#print axioms RiemannCurve.ent_sub
#print axioms RiemannCurve.fis_le
#print axioms RiemannCurve.ent_map_affine
#print axioms RiemannCurve.nuS_Ia_eq
#print axioms RiemannCurve.nuS_sum
#print axioms RiemannCurve.ent_bounds
#print axioms RiemannCurve.integral_mS_disint
#print axioms RiemannCurve.integral_rho_Phi
#print axioms RiemannCurve.ccost_eq
#print axioms RiemannCurve.integral_ccost
#print axioms RiemannCurve.Bbar_le_chi
#print axioms RiemannCurve.Bbar_le_EL
#print axioms RiemannCurve.chi_eq
#print axioms RiemannCurve.Bbar_tendsto
#print axioms RiemannCurve.cond_gibbs
#print axioms RiemannCurve.lintegral_gibbs
#print axioms RiemannCurve.lintegral_ccost_le
#print axioms RiemannCurve.exists_coding_small
#print axioms RiemannCurve.ccost_tendsto_zero
#print axioms RiemannCurve.hasDerivAt_Mn
#print axioms RiemannCurve.norm_Drn_le
#print axioms RiemannCurve.Hn_Drn_sq_le
#print axioms RiemannCurve.lintegral_Mn4_le
#print axioms RiemannCurve.lintegral_Drn2_le
#print axioms RiemannCurve.lintegral_wMn2
#print axioms RiemannCurve.integral_nuR_explicit
#print axioms RiemannCurve.ibp_y
#print axioms RiemannCurve.ibp_nuR
#print axioms RiemannCurve.nuR_condExp_orth
#print axioms RiemannCurve.nuR_posterior_orth
#print axioms RiemannCurve.exists_smooth_approx
#print axioms RiemannCurve.tendsto_nuR_sq
#print axioms RiemannCurve.exists_smooth_sigV
#print axioms RiemannCurve.orth_GμMZG
#print axioms RiemannCurve.T0_bound
#print axioms RiemannCurve.tendsto_T0
#print axioms RiemannCurve.fis_tendsto_zero
#print axioms RiemannCurve.rank_zero_two
#print axioms RiemannCurve.exists_coding_two
#print axioms RiemannCurve.rank_full_one
#print axioms RiemannCurve.ccost_tendsto_quarter
#print axioms RiemannCurve.exists_coding_le
#print axioms RiemannCurve.exists_coding_one
#print axioms RiemannCurve.smallBalls_of_exhaust
#print axioms RiemannCurve.log_mQ_eq
#print axioms RiemannCurve.ae_avg_zero
#print axioms RiemannCurve.tree_sum
#print axioms RiemannCurve.mass_from_prefix
#print axioms RiemannCurve.smallBalls_Fc
#print axioms RiemannCurve.smallBalls_two
#print axioms RiemannCurve.mass_graph
#print axioms RiemannCurve.smallBalls_graph
#print axioms RiemannCurve.lowerInput
#print axioms RiemannCurve.theoremA
