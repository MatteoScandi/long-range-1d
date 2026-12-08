import Thm1.Paper
import Thm3.Main
import KBody.Limit

open scoped NNReal

namespace Publication

/-- Statement bundle for **Theorem 1** (`\label{thm:timeEvDeco}` in `ComplexTime.tex`,
summarized as **Result 1** `\label{thm:analyticComplexEvEXP}` in `Intro.tex`):
complex time evolution and spatial localization for exponentially decaying interactions in 1D. -/
def Theorem1Statement : Prop :=
  ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (𝔄 : Thm1.QuasiLocal A) {ξ : ℝ}, 0 < ξ →
    ∀ (Λ : Finset ℤ) (F : ℕ → ℝ≥0),
      (∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-(ξ * ((r : ℝ) - 1)))) →
      ∀ (R : ℕ) (h : ℤ → ℤ → A),
        (∀ x y, h x y ∈ 𝔄.L {x, y}) →
        ∀ (M : ℝ≥0),
          (∀ x y, ‖h x y‖₊ ≤ M) →
          ∀ (S : Finset ℤ) (Q : A),
            Q ∈ 𝔄.L S →
            ∀ (z : ℂ) (m : ℕ),
              (∀ w : ℂ,
                Summable (fun n =>
                  (((Thm1.b (Thm1.cc (Thm1.pξ ξ)) (Thm1.pξ ξ) n : ℝ≥0) : ℝ) : ℂ) * w ^ n) ∧
                AnalyticAt ℂ (Thm1.Bξℂ ξ) w ∧
                Thm1.Bξℂ ξ 0 = 1) ∧
              ‖Thm1.tau (Thm1.ham Λ F h) z Q‖ ≤
                ‖Q‖ *
                  (Thm1.Bξ ξ ((2 * M * ‖z‖₊) *
                    (Real.exp (Thm1.q (Thm1.pξ ξ) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^
                    (2 * S.card) ∧
              Thm1.Dtrunc (Thm1.ham Λ (Thm1.Fshort F R) h) z Q m ∈ 𝔄.L (Thm1.nbhd S (m * R)) ∧
              (2 * S.card * Real.log
                  (Thm1.Bξ ξ (((Real.exp 2).toNNReal * (2 * M * ‖z‖₊)) *
                    (Real.exp (Thm1.q (Thm1.pξ ξ) *
                      ((Real.exp 2).toNNReal * (2 * M * ‖z‖₊)))).toNNReal)) < m →
                ‖Thm1.tau (Thm1.ham Λ F h) z Q - Thm1.Dtrunc (Thm1.ham Λ F h) z Q m‖ ≤
                  ‖Q‖ * Real.exp (-(m + 2 : ℝ)) ∧
                (S.Nonempty →
                  ‖Thm1.tau (Thm1.ham Λ F h) z Q - Thm1.Dtrunc (Thm1.ham Λ F h) z Q m‖ ≤
                    S.card * ‖Q‖ * 1 * Real.exp (-(m : ℝ)))) ∧
              ‖Thm1.Dtrunc (Thm1.ham Λ F h) z Q m -
                  Thm1.Dtrunc (Thm1.ham Λ (Thm1.Fshort F R) h) z Q m‖ ≤
                ‖Q‖ *
                  (Thm1.Bξ (ξ / 2) ((2 * M * ‖z‖₊) *
                    (Real.exp (Thm1.q (Thm1.pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^
                    (2 * S.card) *
                  Real.exp (-(ξ * R / 2)) ∧
              (S.Nonempty →
                ‖Thm1.Dtrunc (Thm1.ham Λ F h) z Q m -
                    Thm1.Dtrunc (Thm1.ham Λ (Thm1.Fshort F R) h) z Q m‖ ≤
                  S.card * ‖Q‖ *
                    (Thm1.Bξ (ξ / 2) ((2 * M * ‖z‖₊) *
                      (Real.exp (Thm1.q (Thm1.pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^
                      (2 * S.card) *
                    Real.exp (-(ξ * R / 2)))

/-- Statement bundle for **Theorem 1 + Appendix A (`kBodiesExp.tex`)**:
existence and entireness on `ℂ` of the thermodynamic-limit complex-time evolution
`τ_z^{[-L,L]}(Q) → τ_z^∞(Q)` (uniformly on compact disks `|z| ≤ R`) for general `k`-body
exponentially decaying interactions (`k ≥ 2`). -/
def Theorem1ThermodynamicLimitStatement : Prop :=
  ∀ {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (𝔄 : Thm1.QuasiLocal A) (k : ℕ), 2 ≤ k →
    ∀ {ξ : ℝ}, 0 < ξ →
    ∀ (Φ : Finset ℤ → A),
      (∀ X, Φ X ∈ 𝔄.L X) →
      ∀ (M : ℝ≥0),
        (∀ X, ‖Φ X‖₊ ≤ M * (Real.exp (-(ξ * KBody.diam X))).toNNReal) →
        ∀ (S : Finset ℤ), S.Nonempty →
          ∀ (Q : A), Q ∈ 𝔄.L S →
            ∃ τinf : ℂ → A,
              (∀ z, AnalyticAt ℂ τinf z) ∧
              (∀ R : ℝ≥0, TendstoUniformlyOn
                (fun L z => Thm1.tau (KBody.hamK k (KBody.Lam L) Φ) z Q)
                τinf Filter.atTop (Metric.closedBall 0 R)) ∧
              (∀ z, ‖τinf z‖ ≤ ‖Q‖ * (KBody.KB k ξ M S.card ‖z‖₊ : ℝ))

end Publication
