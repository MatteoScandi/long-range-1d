import Paper.Statements.Theorem5

namespace Publication

/-- Proof certificate for **Theorem 5** (`\label{thm:fixedPoint}`). -/
theorem theorem5
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem5Statement (𝔄 := 𝔄) := by
  refine ⟨?_, ?_⟩
  · intro C N ℓ K Ξ q hS hTH
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := q.hvec_spec hS hTH
    exact ⟨h1, h2, h3, h4, h5, h6, h7,
      q.rhoH_L hS hTH, q.rhoH_one hS hTH, q.rhoH_hN hS hTH, q.Lit_one_bounds hS hTH⟩
  · intro C Ξ K h0 hanti hsum hK
    obtain ⟨ℓ₀, hℓ₀⟩ := (QTO.eventually_admissible (C := C) hK h0 hanti hsum).exists_forall_of_atTop
    refine ⟨ℓ₀, fun ℓ hℓ N hN q => ?_⟩
    obtain ⟨hS, hTH⟩ := hℓ₀ ℓ hℓ N hN
    obtain ⟨hcone, -, -, -, -, -, heig⟩ := q.hvec_spec hS (hTH q)
    exact ⟨hS, hTH q, hcone, heig⟩

end Publication
