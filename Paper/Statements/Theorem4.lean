import QTO.Main
import QTO.Admissible

open Filter Topology

namespace Publication

/-- Statement bundle for **Theorem 4** (`\label{thm:thermodynamic-limit}` in `quantumTransfer.tex`):
existence and uniqueness of the thermodynamic-limit half-chain and two-sided Gibbs states
`G.ω a → ρ_H`, uniqueness of the transfer-operator eigenstate `ρ_H ∘ ℒ_N = μ_N ρ_H`,
independence of the block size `N`, translation-invariant two-sided extension `ω^ℤ`,
and convergence of the finite-volume free-energy density `(1/a) log Z_{[1,a]} → (1/N) log μ_N`
(independent of `N`), together with the unconditional admissibility certificate lifting
`Standing` and `Thresh` for any nonnegative antitone summable profile `Ξ`. -/
def Theorem4Statement
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] : Prop :=
  (∀ {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    (G : QTO.Gibbs C) (q : QTO.QBPType C N ℓ K Ξ)
    (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS) (H : QTO.Hastings G q),
    ((∀ Q : 𝔄, Tendsto (fun a => G.ω a Q) atTop (𝓝 (q.rhoH hS hTH Q))) ∧
     (∀ ρ : 𝔄 →L[ℂ] ℂ, ρ 1 = 1 → (∀ Q, ρ (q.M Q) = q.mu * ρ Q) →
       ∀ Q, ρ Q = q.rhoH hS hTH Q) ∧
     (∀ Q : 𝔄, Tendsto (fun n => (q.mu ^ n)⁻¹ • q.Lit n Q) atTop
       (𝓝 (q.rhoH hS hTH Q • q.hN hS hTH))) ∧
     Tendsto (fun a : ℕ => Real.log (G.Zg a) / (a : ℝ)) atTop
       (𝓝 (Real.log q.mu / (N : ℝ)))) ∧
    (∀ {ℓ' : ℕ} {K' : ℝ} {Ξ' : ℕ → ℝ} (q' : QTO.QBPType C (N + 1) ℓ' K' Ξ')
      (hS' : QTO.Standing Ξ' (N + 1) ℓ' K') (hTH' : q'.Thresh hS') (H' : QTO.Hastings G q'),
      (∀ Q, q.rhoH hS hTH Q = q'.rhoH hS' hTH' Q) ∧
      ∃ ωZ : QTO.PosFun 𝔄, ωZ 1 = 1 ∧
        (∀ Y, Tendsto (fun k => q.rhoH hS hTH (C.T k Y)) atTop (𝓝 (ωZ Y))) ∧
        (∀ Y, ωZ (C.T 1 Y) = ωZ Y)) ∧
    (∀ {N' ℓ' : ℕ} {K' : ℝ} {Ξ' : ℕ → ℝ} (q' : QTO.QBPType C N' ℓ' K' Ξ')
      (hS' : QTO.Standing Ξ' N' ℓ' K') (hTH' : q'.Thresh hS') (_H' : QTO.Hastings G q'),
      Real.log q.mu / (N : ℝ) = Real.log q'.mu / (N' : ℝ))) ∧
  -- Lifted admissibility: for any nonnegative antitone summable `Ξ` and `1 ≤ K`,
  -- `Standing` and `Thresh` hold automatically for all `ℓ ≥ ℓ₀` and `N ≥ 2ℓ + 1`.
  (∀ {C : QTO.Chain 𝔄} {Ξ : ℕ → ℝ} {K : ℝ},
    (∀ x, 0 ≤ Ξ x) → Antitone Ξ → Summable Ξ → 1 ≤ K →
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1, ∀ (G : QTO.Gibbs C) (q : QTO.QBPType C N ℓ K Ξ),
      ∀ (_H : QTO.Hastings G q),
        ∃ (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS),
          (∀ Q : 𝔄, Tendsto (fun a => G.ω a Q) atTop (𝓝 (q.rhoH hS hTH Q))) ∧
          Tendsto (fun a : ℕ => Real.log (G.Zg a) / (a : ℝ)) atTop
            (𝓝 (Real.log q.mu / (N : ℝ))))

end Publication
