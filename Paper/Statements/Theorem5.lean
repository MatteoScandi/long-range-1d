import QTO.Main
import QTO.Admissible

namespace Publication

/-- Statement bundle for **Theorem 5** (`\label{thm:fixedPoint}` in `ThermoLimitSupportingLemmas.tex`):
constructive Perron–Frobenius fixed-point theorem for the infinite-volume quantum transfer
operator `ℒ_N` on the invariant Ruelle cone `𝒞(A⃗)` (proved without Schauder–Tychonoff):
1. Eigenstate `ρ_H` with `ρ_H(ℒ_N(Q)) = μ_N ρ_H(Q)`, `ρ_H(𝟙) = 1`, and eigenvalue bounds
   `𝒵_N / (K² D²) ≤ μ_N ≤ K² 𝒵_N`;
2. Cone eigenoperator `h ∈ 𝒞(A⃗)` with `‖h‖ = 1`, `D⁻² 𝟙 ≤ h ≤ 𝟙`, `ℒ_N(h) = μ_N h`,
   and normalized eigenoperator `h_N` with `ρ_H(h_N) = 1`;
3. Uniform power bounds `D⁻² μ_N^n 𝟙 ≤ ℒ_N^n(𝟙) ≤ D² μ_N^n 𝟙` for all `n ≥ 0`;
together with the lifted admissibility certificate showing that `Standing` and `Thresh`
hold automatically for all large `ℓ` and `N ≥ 2ℓ + 1`. -/
def Theorem5Statement
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] : Prop :=
  (∀ {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    (q : QTO.QBPType C N ℓ K Ξ) (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS),
    q.hvec ∈ QTO.Cone C (QTO.Aseq K Ξ N) ∧
    ‖q.hvec‖ = 1 ∧
    QTO.LB (QTO.Dc K ^ 2)⁻¹ q.hvec ∧
    q.hvec ≤ QTO.sc 1 ∧
    C.Z N / (K ^ 2 * QTO.Dc K ^ 2) ≤ q.mu ∧
    q.mu ≤ K ^ 2 * C.Z N ∧
    q.M q.hvec = q.mu • q.hvec ∧
    (∀ Q, q.rhoH hS hTH (q.M Q) = q.mu * q.rhoH hS hTH Q) ∧
    q.rhoH hS hTH 1 = 1 ∧
    q.rhoH hS hTH (q.hN hS hTH) = 1 ∧
    (∀ n : ℕ,
      QTO.sc ((QTO.Dc K ^ 2)⁻¹ * q.mu ^ n) ≤ q.Lit n 1 ∧
      q.Lit n 1 ≤ QTO.sc (QTO.Dc K ^ 2 * q.mu ^ n))) ∧
  (∀ {C : QTO.Chain 𝔄} {Ξ : ℕ → ℝ} {K : ℝ},
    (∀ x, 0 ≤ Ξ x) → Antitone Ξ → Summable Ξ → 1 ≤ K →
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1, ∀ (q : QTO.QBPType C N ℓ K Ξ),
      ∃ (hS : QTO.Standing Ξ N ℓ K), q.Thresh hS ∧
        q.hvec ∈ QTO.Cone C (QTO.Aseq K Ξ N) ∧
        q.M q.hvec = q.mu • q.hvec)

end Publication
