module

public import ReluIdentifiability.Solution

@[expose] public section

/-
Root library module: re-exports the proved solution.
`ReluIdentifiability.Challenge` is the separate pure-data comparator
module; it is not co-imported here because the Challenge and Solution
modules declare the same `ReluIdentifiability` names for comparator
checking, and Lean environments cannot contain both declarations.
-/
