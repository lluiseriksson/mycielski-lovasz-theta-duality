import Lake
open Lake DSL

package mycielskiTheta49 where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib MycielskiTheta49 where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib AuditAxioms where
  moreLeanArgs := #["-DwarningAsError=true"]
