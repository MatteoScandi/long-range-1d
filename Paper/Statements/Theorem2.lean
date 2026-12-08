import Thm2.Main

open scoped ENNReal NNReal Nat

namespace Publication

/-- Statement bundle for **Theorem 2** (`\label{thm:nonAnalyticityT}` in `ComplexTime.tex`):
quasi-exponentially decaying interactions `F(r) ≤ exp(-ξ r^ε)` (`ξ > 0`, `0 < ε < 1`).
- **Item 1**: Analyticity on the disk `4 M C_{ξ,ε} |z| < 1` (`C_{ξ,ε} = Γ(1/ε)/(ε ξ^{1/ε})`),
  with the decomposition `τ_z(Q) = B_{m,z}^R(Q) + Γ_{m,z}^R(Q) + Δ_{m,z}(Q)`, support inside
  `nbhd(supp(Q), mR)`, truncation bound Eq. (`eq:DeltaBound2`), and localization bound
  Eq. (`eq:GammaDecay2`).
- **Item 2**: Non-entireness of the volume-uniform cluster expansion generating function
  `𝒯_{ξ,ε}(x)` in the thermodynamic limit, via the dyadic tree lower bound Eq. (`eq:65`). -/
def Theorem2Statement : Prop :=
  -- Item 1: disk convergence, truncation bound, localization bound, and spatial support
  (∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (𝔄 : Thm1.QuasiLocal A) {ξ ε : ℝ}, 0 < ξ → 0 < ε → ε < 1 →
    ∀ (F : ℕ → ℝ≥0),
      (∀ r : ℕ, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-ξ * (r : ℝ) ^ ε)) →
      ∀ (h : ℤ → ℤ → A),
        (∀ x y, h x y ∈ 𝔄.L {x, y}) →
        ∀ (M : ℝ≥0),
          (∀ x y, ‖h x y‖₊ ≤ M) →
          ∀ (S : Finset ℤ), S.Nonempty →
            ∀ (Q : A), Q ∈ 𝔄.L S →
              ∀ (z : ℂ),
                (∀ (Λ : Finset ℤ) (R m : ℕ),
                  Thm1.Dtrunc (Thm1.ham Λ (Thm1.Fshort F R) h) z Q m ∈
                    𝔄.L (Thm1.nbhd S (m * R))) ∧
                (4 * M * Thm2.Cxe ξ ε * ‖z‖ < 1 →
                  (∀ Λ : Finset ℤ,
                    ‖Thm1.tau (Thm1.ham Λ F h) z Q‖ ≤
                      ‖Q‖ / (1 - 4 * M * Thm2.Cxe ξ ε * ‖z‖) ^ S.card) ∧
                  (∃ C₁ C₂ : ℝ, 0 < C₂ ∧ ∀ (Λ : Finset ℤ) (m : ℕ),
                    ‖Thm1.tau (Thm1.ham Λ F h) z Q - Thm1.Dtrunc (Thm1.ham Λ F h) z Q m‖ ≤
                      ‖Q‖ * C₁ * Real.exp (-(m * C₂))) ∧
                  (∀ (Λ : Finset ℤ) (R : ℕ), 1 ≤ R → ∀ (m : ℕ),
                    ‖Thm1.Dtrunc (Thm1.ham Λ F h) z Q m -
                        Thm1.Dtrunc (Thm1.ham Λ (Thm1.Fshort F R) h) z Q m‖ ≤
                      ‖Q‖ *
                        (4 * M * ‖z‖ * S.card * Thm2.Kxe ξ ε /
                          (1 - 4 * M * Thm2.Cxe ξ ε * ‖z‖) ^ (S.card + 1)) *
                        ((R : ℝ) ^ (1 - ε) * Real.exp (-ξ * (R : ℝ) ^ ε))))) ∧
  -- Item 2: dyadic tree lower bound Eq. (69) and divergence of the infinite-volume generating function
  (∀ {ξ ε : ℝ}, 0 < ξ → ε < 1 →
    ∀ (F : ℕ → ℝ≥0∞),
      (∀ r : ℕ, 1 ≤ r → ENNReal.ofReal (Real.exp (-ξ * (r : ℝ) ^ ε)) ≤ F r) →
      (∀ (k : ℕ) (Λ : Finset ℤ), Finset.Ico (0 : ℤ) (2 ^ k) ⊆ Λ →
        ENNReal.ofReal
            (((2 ^ k - 1) ! : ℕ) * ((2 : ℝ) ^ k / (2 : ℝ) ^ (2 ^ k - 1)) *
              Real.exp (-ξ * Thm2.cε ε *
                ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε))) ≤
          Thm1.T Λ F (2 ^ k - 1) {0}) ∧
      (∀ x : ℝ≥0, 2 * Real.exp (ξ * Thm2.cε ε) ≤ (x : ℝ) →
        ⨆ L : ℕ, ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n *
          Thm1.T (Finset.Icc (-(L : ℤ)) L) F n {0} = ⊤))

end Publication
