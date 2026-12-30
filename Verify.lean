import CentroAffine

/-!
Run `lake build` and then `lake env lean Verify.lean` in the project directory.
The audit covers every declaration from the modules in `CentroAffine`, including
private declarations.
-/

open Lean

private def sourceModules : IO NameSet := do
  let mut modules : NameSet := {}
  unless ← System.FilePath.pathExists "CentroAffine.lean" do
    throw <| IO.userError "Run Verify.lean in the project directory."
  modules := modules.insert `CentroAffine
  for path in (← System.FilePath.walkDir "CentroAffine") do
    if path.extension == some "lean" then
      let stem := String.intercalate "." (path.withExtension "").components
      modules := modules.insert stem.toName
  return modules

private def isProjectModule (m : Name) : Bool :=
  (`CentroAffine).isPrefixOf m

private def standardAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/- Lean generates runtime implementations for recursive definitions and for
   constructor indices. The audit checks their axiom dependencies too. -/
private def isRuntimeImpl (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let .defnInfo d := ci | return false
  if let some p := Compiler.isUnsafeRecName? d.name then
    let some original := env.find? p | return false
    return ci.isPartial && !original.isUnsafe && !original.isPartial
  let .str p "_impl" := d.name | return false
  return ci.isUnsafe && (isCtorIdxCore? env p).isSome && Compiler.getImplementedBy? env p == some d.name &&
    d.value.getUsedConstants.contains `getObjTagNat

run_cmd do
  let env ← getEnv
  let sources ← sourceModules
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut modules : Nat := 0
  let mut used : NameSet := {}
  for m in env.header.moduleNames do
    unless isProjectModule m do continue
    unless sources.contains m do throwError "Imported module {m} has no source"
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    modules := modules + 1
    for ci in env.header.moduleData[i.toNat]!.constants do
      let n := ci.name
      if let .axiomInfo _ := ci then throwError "Project axiom {n}"
      if ci.isUnsafe || ci.isPartial then
        unless isRuntimeImpl env ci do throwError "Unsafe or partial declaration {n}"
        logInfo m!"Lean generated the runtime implementation {n}."
      if ci.type.hasSorry || (ci.value? true).any Expr.hasSorry then
        throwError "Incomplete declaration {n}"
      for ax in (← collectAxioms n) do
        unless standardAxioms.contains ax do throwError "Unexpected axiom {ax} in {n}"
        used := used.insert ax
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
  unless thms > 0 do throwError "No theorems found"
  logInfo m!"Checked {decls} declarations, including {thms} theorems, in {modules} modules."
  logInfo m!"Axioms used by the library: {used.toList}"
  for m in sources do
    unless (env.getModuleIdx? m).isSome do logError m!"Source module {m} was not imported"

private def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    isProjectModule m

/- Follow constants occurring in proof terms, including private results. -/
private partial def proofTerms (env : Environment) (n : Name)
    (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n || !inProject env n then return seen
  let some ci := env.find? n | return seen
  let mut result := seen.insert n
  if let some term := ci.value? true then
    for d in term.getUsedConstants do
      result := proofTerms env d result
  return result

private def routes : List (Name × List Name) := [
  (`CentroAffine.main_theorem,
   [`CentroAffine.EmbeddedMotion.motion, `CentroAffine.EmbeddedMotionOn.smooth_inverse,
    `CentroAffine.EmbeddedMotionOn.onto, `CentroAffine.CurveMotion.flow,
    `CentroAffine.CurveMotion.support_deriv, `CentroAffine.Flow.sigma_constant,
    `CentroAffine.Flow.perimeter_limit, `CentroAffine.Planar.subsequence,
    `CentroAffine.John.normalized, `CentroAffine.Geometry.ellipse_limit,
    `CentroAffine.Geometry.weak_equation, `CentroAffine.Geometry.petty,
    `CentroAffine.Oval.omega_two_le, `CentroAffine.Flow.energy_zero,
    `CentroAffine.Flow.corollary_3_10, `CentroAffine.Flow.dissipation_seq,
    `CentroAffine.Flow.log_area_unbounded, `CentroAffine.Flow.inverse_bound,
    `CentroAffine.minimizing_position, `CentroAffine.Oval.omega_one_le,
    `CentroAffine.Flow.omega_normal_mono, `CentroAffine.Planar.straddle,
    `CentroAffine.Flow.omega_two_mono, `CentroAffine.Flow.omega_deriv,
    `CentroAffine.Flow.area_product_mono, `CentroAffine.lemma_3_6,
    `CentroAffine.lemma_3_5, `CentroAffine.proposition_3_1,
    `CentroAffine.corollary_2_4, `CentroAffine.proposition_2_3,
    `CentroAffine.Harnack.R_nonpos, `CentroAffine.Harnack.R_identity,
    `CentroAffine.Harnack.periodic_maximum, `CentroAffine.Harnack.lemma_2_2,
    `CentroAffine.Flow.shape_fixed, `CentroAffine.CurveMotion.affine,
    `CentroAffine.CurveMotion.affine_parametrization, `CentroAffine.Curve.affine_equation,
    `CentroAffine.AffineMotion.flow, `CentroAffine.AffineMotion.support_deriv,
    `CentroAffine.Flow.lemma_3_2, `CentroAffine.Flow.along_deriv,
    `CentroAffine.material_deriv, `CentroAffine.Curve.angles_deriv,
    `CentroAffine.inequality_35, `CentroAffine.Oval.dissipation_normalize,
    `CentroAffine.Flow.inverse_four_deriv, `CentroAffine.Flow.area_deriv,
    `CentroAffine.Flow.material_sigma]),
  (`CentroAffine.EmbeddedMotionOn.harnack,
   [`CentroAffine.EmbeddedMotionOn.slice, `CentroAffine.harnack,
    `CentroAffine.harnack_initial, `CentroAffine.Harnack.R_nonpos,
    `CentroAffine.Harnack.periodic_maximum, `CentroAffine.Harnack.R_identity,
    `CentroAffine.Harnack.lemma_2_2]),
  (`CentroAffine.CurveMotion.affine_parametrization,
   [`CentroAffine.Curve.affine_equation, `CentroAffine.Curve.angles_inverse,
    `CentroAffine.Curve.angles_smooth, `CentroAffine.Curve.angles_periodic,
    `CentroAffine.CurveMotion.flow]),
  (`CentroAffine.Flow.scalar_classification,
   [`CentroAffine.Geometry.reconstruct, `CentroAffine.Flow.ellipse]),
  (`CentroAffine.Flow.liminf_zero,
   [`CentroAffine.Flow.corollary_3_9, `CentroAffine.Flow.inverse_bound,
    `CentroAffine.Flow.log_area_unbounded]),
  (`CentroAffine.Planar.isoperimetric,
   [`CentroAffine.Oval.affine_mean, `CentroAffine.Planar.santalo]),
  (`CentroAffine.Planar.isoperimetric_equality,
   [`CentroAffine.Planar.ellipse, `CentroAffine.Planar.isoperimetric_constant]),
  (`CentroAffine.Flow.contraction_law,
   [`CentroAffine.Flow.sigma_constant, `CentroAffine.Flow.contraction_rate]),
  (`CentroAffine.Geometry.centroid_isoperimetric,
   [`CentroAffine.Geometry.centroid_santalo, `CentroAffine.Centroid.Data.affine_mean]),
  (`CentroAffine.Geometry.centroid_isoperimetric_equality,
   [`CentroAffine.Geometry.ellipse_of_constant, `CentroAffine.Geometry.petty]),
  (`CentroAffine.Geometry.isoRatio_GL,
   [`CentroAffine.Geometry.area_GL, `CentroAffine.Geometry.omega_GL]),
  (`CentroAffine.Geometry.omega_two_GL,
   [`CentroAffine.Geometry.omega_GL])]

run_cmd do
  let env ← getEnv
  for (result, required) in routes do
    let some thm := env.find? result | throwError "Missing result {result}"
    unless thm.isTheorem do throwError "Expected theorem {result}"
    let used := proofTerms env result
    for step in required do
      unless used.contains step do logError m!"{result} does not use {step}"
    logInfo m!"Checked {required.length} dependencies of {result}."

#check CentroAffine.main_theorem
#print axioms CentroAffine.main_theorem
#print axioms CentroAffine.EmbeddedMotionOn.harnack
