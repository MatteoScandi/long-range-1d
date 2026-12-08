import Paper.Statements.Theorem7

open Filter Topology

namespace Publication

/-- Proof certificate for **Theorem 7** (`\label{thm:decayCorr}`), including infinite-volume
clustering (`QTO.decayCorr`, `q.rhoH_corr`), uniform finite-volume clustering (`H.corr_fin`),
and the lifted unconditional certificate where `Standing` and `Thresh` at block sizes `N`
and `N + 1` are automatically discharged for all large `ℓ` and `N ≥ 2ℓ + 1`. -/
theorem theorem7
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] :
    Theorem7Statement (𝔄 := 𝔄) := by
  refine ⟨?_, ?_, ?_⟩
  · intro C G N ℓ ℓ' K K' Ξ Ξ' q q' hS hTH hS' hTH' H H'
    exact ⟨q.Δ_anti hS hTH, q.Δ_tendsto hS hTH,
      fun b r _ hX Y => q.rhoH_corr hS hTH b r hX Y,
      QTO.decayCorr q q' hS hTH hS' hTH' H H'⟩
  · intro C N ℓ K Ξ G q H hS hTH
    exact ⟨H.Δfin_anti hS hTH, H.Δfin_tendsto hS hTH,
      fun _ _ _ _ habc _ _ hX hY => H.corr_fin hS hTH habc hX hY⟩
  · intro C Ξ K h0 hanti hsum hK
    obtain ⟨ℓ₀, hℓ₀⟩ := (QTO.eventually_admissible (C := C) hK h0 hanti hsum).exists_forall_of_atTop
    refine ⟨ℓ₀, fun ℓ hℓ N hN G q q' H H' => ?_⟩
    obtain ⟨hS, hTH⟩ := hℓ₀ ℓ hℓ N hN
    obtain ⟨hS', hTH'⟩ := hℓ₀ ℓ hℓ (N + 1) (by omega)
    exact ⟨hS, hTH q, q.Δ_anti hS (hTH q), q.Δ_tendsto hS (hTH q),
      QTO.decayCorr q q' hS (hTH q) hS' (hTH' q') H H'⟩

end Publication
