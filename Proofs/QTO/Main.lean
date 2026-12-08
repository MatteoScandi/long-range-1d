import QTO.QBPLayer

/-!
# Main theorem: Thm. thermodynamic-limit

Under the standing hypothesis and the threshold condition (both implied by `admissible`, and
holding for all large `ℓ` and all `N ≥ 2ℓ+1` by `eventually_admissible`):

(i)   the half-chain Gibbs states converge, `ω^{[1,a]}_β → ρ_H` (weak-* on all of `𝒜_ℕ`);
(i')  `ρ_H` is the unique continuous normalised eigenfunctional of `L_N` with eigenvalue `μ_N`,
      and it does not depend on `N`;
(i'') if `N` and `N+1` are admissible, `ω^ℤ(Y) = lim_k ω^ℕ(T_k Y)` exists and is a
      translation-invariant state;
(ii)  `a^{-1} log 𝒵_{[1,a]} → N^{-1} log μ_N`.
-/

open Filter Topology

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]
variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}

/-- **Thm. thermodynamic-limit**, items (i) and (ii). -/
theorem thermodynamic_limit (G : Gibbs C) (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K)
    (hTH : q.Thresh hS) (H : Hastings G q) :
    (∀ Q : 𝔄, Tendsto (fun a => G.ω a Q) atTop (𝓝 (q.rhoH hS hTH Q))) ∧
    (∀ ρ : 𝔄 →L[ℂ] ℂ, ρ 1 = 1 → (∀ Q, ρ (q.M Q) = q.mu * ρ Q) →
      ∀ Q, ρ Q = q.rhoH hS hTH Q) ∧
    (∀ Q : 𝔄, Tendsto (fun n => (q.mu ^ n)⁻¹ • q.Lit n Q) atTop
      (𝓝 (q.rhoH hS hTH Q • q.hN hS hTH))) ∧
    Tendsto (fun a : ℕ => Real.log (G.Zg a) / a) atTop (𝓝 (Real.log q.mu / N)) :=
  ⟨H.omega_tendsto hS hTH, q.eigenstate_unique hS hTH, q.loc3 hS hTH, H.free_energy hS hTH⟩

/-- **Thm. thermodynamic-limit**, two-sided extension and independence of `N`. -/
theorem thermodynamic_limit_Z (G : Gibbs C) {ℓ' : ℕ} {K' : ℝ} {Ξ' : ℕ → ℝ}
    (q : QBPType C N ℓ K Ξ) (q' : QBPType C (N + 1) ℓ' K' Ξ')
    (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS) (hS' : Standing Ξ' (N + 1) ℓ' K')
    (hTH' : q'.Thresh hS') (H : Hastings G q) (H' : Hastings G q') :
    (∀ Q, q.rhoH hS hTH Q = q'.rhoH hS' hTH' Q) ∧
    ∃ ωZ : PosFun 𝔄, ωZ 1 = 1 ∧
      (∀ Y, Tendsto (fun k => q.rhoH hS hTH (C.T k Y)) atTop (𝓝 (ωZ Y))) ∧
      (∀ Y, ωZ (C.T 1 Y) = ωZ Y) :=
  ⟨rhoH_indep hS hTH hS' hTH' H H', omega_Z hS hTH hS' hTH' H H'⟩

end QTO
