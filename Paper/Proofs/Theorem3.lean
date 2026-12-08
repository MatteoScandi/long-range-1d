import Paper.Statements.Theorem3

open scoped Matrix.Norms.L2Operator

namespace Publication

/-- Proof certificate for **Theorem 3** (`\label{thm:nonAnalyticityH}`). -/
theorem theorem3 : Theorem3Statement := by
  intro ξ ε s hξ hε1
  refine ⟨fun hs => ⟨Thm3.nonAnalyticityH ξ ε s hξ hε1 hs,
      Thm3.nonAnalyticityH_complex ξ ε s hξ hε1 hs⟩,
    fun hs0 k => Thm3.nonAnalyticityH_bound_complex ξ ε s hε1 hs0 k,
    fun hs => Thm3.nonAnalyticityH_unitNorm ξ ε s hξ hε1 hs⟩

end Publication
