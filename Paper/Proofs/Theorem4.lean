import Paper.Statements.Theorem4

open Filter Topology

namespace Publication

/-- Proof certificate for **Theorem 4** (`\label{thm:thermodynamic-limit}`). -/
theorem theorem4
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem4Statement (𝔄 := 𝔄) := by
  refine ⟨?_, ?_⟩
  · intro C N ℓ K Ξ G q hS hTH H
    have hmain := QTO.thermodynamic_limit G q hS hTH H
    refine ⟨hmain,
      fun q' hS' hTH' H' => QTO.thermodynamic_limit_Z G q q' hS hTH hS' hTH' H H',
      fun q' hS' hTH' H' =>
        tendsto_nhds_unique hmain.2.2.2 (QTO.thermodynamic_limit G q' hS' hTH' H').2.2.2⟩
  · intro C Ξ K h0 hanti hsum hK
    obtain ⟨ℓ₀, hℓ₀⟩ := (QTO.eventually_admissible (C := C) hK h0 hanti hsum).exists_forall_of_atTop
    refine ⟨ℓ₀, fun ℓ hℓ N hN G q H => ?_⟩
    obtain ⟨hS, hTH⟩ := hℓ₀ ℓ hℓ N hN
    have hmain := QTO.thermodynamic_limit G q hS (hTH q) H
    exact ⟨hS, hTH q, hmain.1, hmain.2.2.2⟩

end Publication
