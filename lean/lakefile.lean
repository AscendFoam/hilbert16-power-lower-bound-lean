import Lake
open Lake DSL
package hilbert16 where
  leanOptions := #[⟨`autoImplicit, false⟩]
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"
@[default_target]
lean_lib Hilbert16 where
  roots := #[`Hilbert16, `Paper, `Algebra, `Analysis, `Geometry, `Topology, `TargetsCheck]
  globs := #[.andSubmodules `Hilbert16, .submodules `Paper, .submodules `Algebra, .submodules `Analysis, .submodules `Geometry, .submodules `Topology, .one `TargetsCheck]
@[default_target]
lean_lib Solution
