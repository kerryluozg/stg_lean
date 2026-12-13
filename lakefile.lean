import Lake
open Lake DSL

package stg where
  -- add package configuration options here

lean_lib STG where
  -- add library configuration options here

requires mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"
