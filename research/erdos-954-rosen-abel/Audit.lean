module

public import RosenLimit

open Lean Elab Command Meta
open LDJAI.Rosen

/- Compare the type of the official declaration to the hypothesis of the
necessary condition. Only the declaration's type is inspected. -/
run_cmd liftTermElabM do
  let info ← getConstInfo `Erdos954.erdos_954
  unless ← isDefEq info.type (mkConst `LDJAI.Rosen.Target) do
    throwError "The official target and the hypothesis differ."
  logInfo "The hypothesis is definitionally equal to the full official target."

#print axioms finite_abel
#print axioms abel_identity
#print axioms necessary_abel_limit
#print axioms refute_of_frequent_nonneg
