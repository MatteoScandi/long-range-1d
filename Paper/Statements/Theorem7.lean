import QTO.Main
import QTO.Admissible
import QTO.FiniteCorr
import QTO.DecayCorr

open Filter Topology

namespace Publication

/-- Statement bundle for **Theorem 7** (`\label{thm:decayCorr}` in `decayOfCorrelations.tex`,
summarized as **Result 4** `\label{thm:clusteringCorrelations}` in `Intro.tex`):
1. Infinite-volume clustering in the two-sided translation-invariant Gibbs state `ω_β^ℤ`
   (`QTO.decayCorr`) and on the positive half-chain (`q.rhoH_corr`), with `Δ` antitone and
   `Δ(r) → 0`;
2. Uniform finite-volume clustering in `ω_β^{[1,a]}` (`H.corr_fin`, Eq. 300), with `Δ_fin`
   antitone (`H.Δfin_anti`) and `Δ_fin(r) → 0` (`H.Δfin_tendsto`);
3. Lifted unconditional admissibility certificate: for any nonnegative, antitone, summable
   decay profile `Ξ` and `1 ≤ K`, there exists `ℓ₀` such that for all `ℓ ≥ ℓ₀` and `N ≥ 2ℓ + 1`,
   both block sizes `N` and `N + 1` simultaneously satisfy `Standing` and `Thresh`, so Theorem 7
   holds unconditionally without assuming `Standing` or `Thresh`. -/
def Theorem7Statement
    {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄] : Prop :=
  (∀ {C : QTO.Chain 𝔄} {G : QTO.Gibbs C} {N ℓ ℓ' : ℕ} {K K' : ℝ} {Ξ Ξ' : ℕ → ℝ}
    (q : QTO.QBPType C N ℓ K Ξ) (q' : QTO.QBPType C (N + 1) ℓ' K' Ξ')
    (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS)
    (hS' : QTO.Standing Ξ' (N + 1) ℓ' K') (_hTH' : q'.Thresh hS')
    (_H : QTO.Hastings G q) (_H' : QTO.Hastings G q'),
    Antitone (q.Δ hS hTH) ∧
    Tendsto (q.Δ hS hTH) atTop (𝓝 0) ∧
    (∀ (b r : ℕ) (X : 𝔄), X ∈ C.loc (QTO.I1 b) → ∀ (Y : 𝔄),
      ‖q.rhoH hS hTH (X * C.T (b + r) Y) -
          q.rhoH hS hTH X * q.rhoH hS hTH (C.T (b + r) Y)‖ ≤
        q.Δ hS hTH r * ‖X‖ * ‖Y‖) ∧
    (∃ ωZ : QTO.PosFun 𝔄, ωZ 1 = 1 ∧
      (∀ Y, Tendsto (fun k => q.rhoH hS hTH (C.T k Y)) atTop (𝓝 (ωZ Y))) ∧
      (∀ Y, ωZ (C.T 1 Y) = ωZ Y) ∧
      ∀ (b r : ℕ) (X Y : 𝔄), X ∈ C.loc (QTO.I1 b) →
        ‖ωZ (X * C.T (b + r) Y) - ωZ X * ωZ Y‖ ≤ q.Δ hS hTH r * ‖X‖ * ‖Y‖)) ∧
  (∀ {C : QTO.Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
    {G : QTO.Gibbs C} {q : QTO.QBPType C N ℓ K Ξ}
    (H : QTO.Hastings G q) (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS),
    Antitone (H.Δfin hS hTH) ∧
    Tendsto (H.Δfin hS hTH) atTop (𝓝 0) ∧
    (∀ (b r c a : ℕ), b + r + c ≤ a → ∀ (X Y : 𝔄),
      X ∈ C.loc (QTO.I1 b) → Y ∈ C.loc (QTO.I1 c) →
      ‖G.ω a (X * C.T (b + r) Y) - G.ω a X * G.ω a (C.T (b + r) Y)‖ ≤
        H.Δfin hS hTH r * ‖X‖ * ‖Y‖)) ∧
  (∀ {C : QTO.Chain 𝔄} {Ξ : ℕ → ℝ} {K : ℝ},
    (∀ x, 0 ≤ Ξ x) → Antitone Ξ → Summable Ξ → 1 ≤ K →
    ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ N ≥ 2 * ℓ + 1,
      ∀ (G : QTO.Gibbs C) (q : QTO.QBPType C N ℓ K Ξ) (q' : QTO.QBPType C (N + 1) ℓ K Ξ)
        (_H : QTO.Hastings G q) (_H' : QTO.Hastings G q'),
        ∃ (hS : QTO.Standing Ξ N ℓ K) (hTH : q.Thresh hS),
          Antitone (q.Δ hS hTH) ∧
          Tendsto (q.Δ hS hTH) atTop (𝓝 0) ∧
          (∃ ωZ : QTO.PosFun 𝔄, ωZ 1 = 1 ∧
            (∀ Y, Tendsto (fun k => q.rhoH hS hTH (C.T k Y)) atTop (𝓝 (ωZ Y))) ∧
            (∀ Y, ωZ (C.T 1 Y) = ωZ Y) ∧
            ∀ (b r : ℕ) (X Y : 𝔄), X ∈ C.loc (QTO.I1 b) →
              ‖ωZ (X * C.T (b + r) Y) - ωZ X * ωZ Y‖ ≤ q.Δ hS hTH r * ‖X‖ * ‖Y‖))

end Publication
