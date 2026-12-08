import Paper.Statements.Theorem6

namespace Publication

/-- Proof certificate for **Theorem 6** (`\label{thm:loc3}`). -/
theorem theorem6
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem6Statement (𝔄 := 𝔄) := by
  refine ⟨fun q hS hTH Q => q.loc3 hS hTH Q, ?_⟩
  intro C Ξ K h0 hanti hsum hK
  obtain ⟨ℓ₀, hℓ₀⟩ := (QTO.eventually_admissible (C := C) hK h0 hanti hsum).exists_forall_of_atTop
  refine ⟨ℓ₀, fun ℓ hℓ N hN q => ?_⟩
  obtain ⟨hS, hTH⟩ := hℓ₀ ℓ hℓ N hN
  exact ⟨hS, hTH q, fun Q => q.loc3 hS (hTH q) Q⟩

end Publication
