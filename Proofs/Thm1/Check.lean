import Thm1.Paper

/-! Sanity checks: axioms used, and consistency of the hypotheses. -/

open scoped NNReal

-- Theorem `timeEvDeco` as stated in the notes
#print axioms Thm1.timeEvDeco_tau
#print axioms Thm1.timeEvDeco_Delta
#print axioms Thm1.timeEvDeco_Delta'
#print axioms Thm1.timeEvDeco_Gamma
#print axioms Thm1.thm1_B_local
#print axioms Thm1.B_entire
-- ingredients
#print axioms Thm1.T_union_le
#print axioms Thm1.Tegf_le_Bq
#print axioms Thm1.thm1_bound

/-- The hypotheses are consistent: the (commutative) one-point model. -/
noncomputable example : Thm1.QuasiLocal ℂ where
  L _ := ⊤
  mono _ := le_rfl
  comm _ x _ y _ := mul_comm x y
