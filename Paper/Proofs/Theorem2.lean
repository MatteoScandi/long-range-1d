import Paper.Statements.Theorem2

namespace Publication

/-- Proof certificate for **Theorem 2** (`\label{thm:nonAnalyticityT}`). -/
theorem theorem2 : Theorem2Statement := by
  refine ⟨?_, ?_⟩
  · intro A _ _ _ 𝔄 ξ ε hξ hε hε1 F hF h hloc M hM S hS Q hQ z
    refine ⟨fun Λ R m => Thm1.thm1_B_local 𝔄 Λ F R h hloc S Q hQ z m, fun hy => ?_⟩
    exact ⟨fun Λ => Thm2.nonAnalyticityT_item1 𝔄 hξ hε Λ F hF h hloc M hM S hS Q hQ z hy,
      Thm2.nonAnalyticityT_Delta 𝔄 hξ hε F hF h hloc M hM S hS Q hQ z hy,
      fun Λ R hR m => Thm2.nonAnalyticityT_Gamma 𝔄 hξ hε hε1 Λ F hF R hR h hloc M hM S hS Q hQ z m hy⟩
  · intro ξ ε hξ hε1 F hF
    exact ⟨fun k Λ hΛ => Thm2.nonAnalyticityT_eq65 hε1 F hF k Λ hΛ,
      fun x hx => Thm2.nonAnalyticityT_item2 hξ hε1 F hF x hx⟩

end Publication
