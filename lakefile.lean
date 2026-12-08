import Lake
open Lake DSL

package longRange1D

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "104616cfc1a7ce83fa467178135d6105ef2a5e54"

lean_lib Analytic where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib KBody where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib LRNotes where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib LiebRobinson where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib PowerLaw where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib QTO where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Thm1 where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Thm2 where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Thm3 where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib TwoBody where
  srcDir := "Proofs"
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib Paper where
  leanOptions := #[⟨`autoImplicit, false⟩]

lean_lib MainResults where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Publication where
  leanOptions := #[⟨`autoImplicit, false⟩]
