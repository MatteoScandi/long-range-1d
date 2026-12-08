import QTO.Main
import QTO.Admissible

open Filter Topology

namespace Publication

/-- Statement bundle for **Theorem 6** (`\label{thm:loc3}` in `ThermoLimitSupportingLemmas.tex`):
pointwise norm convergence of the rescaled transfer-operator powers
`lim_{n → ∞} ‖μ_N^{-n} ℒ_N^n(Q) - ρ_H(Q) h_N‖ = 0` for every `Q ∈ 𝒜_ℕ`,
together with the lifted admissibility certificate showing that `Standing` and `Thresh`
hold automatically for all large `ℓ` and `N ≥ 2ℓ + 1`. -/
def Theorem6Statement
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] : Prop :=
  (∀ {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    (q : QTO.QBPType C N ℓ K Ξ) (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS) (Q : 𝔄),
    Tendsto (fun n : ℕ => (q.mu ^ n)⁻¹ • q.Lit n Q) atTop
      (𝓝 (q.rhoH hS hTH Q • q.hN hS hTH))) ∧
  (∀ {C : QTO.Chain 𝔄} {Ξ : ℕ → ℝ} {K : ℝ},
    (∀ x, 0 ≤ Ξ x) → Antitone Ξ → Summable Ξ → 1 ≤ K →
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1, ∀ (q : QTO.QBPType C N ℓ K Ξ),
      ∃ (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS),
        ∀ Q : 𝔄, Tendsto (fun n : ℕ => (q.mu ^ n)⁻¹ • q.Lit n Q) atTop
          (𝓝 (q.rhoH hS hTH Q • q.hN hS hTH)))

end Publication
