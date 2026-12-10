module
public import Orbit
open Lean Elab Command Meta

/- Confirm that both equivalences have the official conjecture on the right. -/
run_cmd liftTermElabM do
  let target := (← getConstInfo `Erdos412.erdos_412).type
  for name in [`LDJAI.E412.basin_periodic_iff, `LDJAI.E412.prime_edges_iff] do
    let prop := (← getConstInfo name).type
    unless prop.isAppOfArity `Iff 2 && (← isDefEq prop.appArg! target) do
      throwError "Target mismatch: {name}"
    logInfo m!"{name}: exact upstream proposition on the right"
#print axioms LDJAI.E412.basin_periodic_iff
#print axioms LDJAI.E412.prime_edges_iff
#print axioms LDJAI.E412.force_zero
#print axioms LDJAI.E412.barriers_intersect
#print axioms LDJAI.E412.prime_edge_first_images
#print axioms LDJAI.E412.first_edge_iff
