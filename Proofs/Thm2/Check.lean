import Thm2.Main
-- Theorem `nonAnalyticityT`, item 1
#print axioms Thm2.nonAnalyticityT_item1
#print axioms Thm2.nonAnalyticityT_Delta
#print axioms Thm2.nonAnalyticityT_Delta_site
#print axioms Thm2.nonAnalyticityT_Gamma
-- item 2
#print axioms Thm2.nonAnalyticityT_eq65
#print axioms Thm2.nonAnalyticityT_item2
#print axioms Thm2.nonAnalyticityT_item2_lower
-- ingredients
#print axioms Thm2.tsum_le_Cxe
#print axioms Thm2.tsum_tail_le
#print axioms Thm2.D_lower_gen
#print axioms Thm2.wq_succ

/-! Consistency: the model profile `F(r) = e^{-ξ r^ε}` satisfies the hypotheses of both items. -/
example (ξ ε : ℝ) : ∀ r : ℕ, 1 ≤ r →
    (((Real.exp (-ξ * (r : ℝ) ^ ε)).toNNReal : NNReal) : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε) :=
  fun r _ => by rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
example (ξ ε : ℝ) : ∀ r : ℕ, 1 ≤ r → ENNReal.ofReal (Real.exp (-ξ * (r : ℝ) ^ ε)) ≤
    (((Real.exp (-ξ * (r : ℝ) ^ ε)).toNNReal : NNReal) : ENNReal) :=
  fun r _ => le_of_eq rfl
