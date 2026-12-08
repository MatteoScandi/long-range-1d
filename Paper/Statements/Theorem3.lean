import Thm3.Main

open scoped Matrix.Norms.L2Operator

namespace Publication

/-- Statement bundle for **Theorem 3** (`\label{thm:nonAnalyticityH}` in `ComplexTime.tex`,
summarized as **Result 2** `\label{thm:nonanalyticComplexEvPOLY}` in `Intro.tex`):
divergence of the complex time evolution in the thermodynamic limit along the imaginary axis
`z = -is` for the explicit dyadic 1D qubit Hamiltonian `H_{[a,b];ξ,ε}` (`ξ > 0`, `0 < ε < 1`),
both on real matrices (`Matrix (B (Lam k)) (B (Lam k)) ℝ`) and on the complex qubit operator
algebra (`Matrix (B (Lam k)) (B (Lam k)) ℂ`), as well as for the unit-norm rescaled interaction
`Ṽ_{x,y} = V_{x,y} / √2`. -/
def Theorem3Statement : Prop :=
  ∀ (ξ ε s : ℝ), 0 < ξ → ε < 1 →
    (2 * Real.exp (ξ * Thm2.cε ε) ≤ |s| →
      Filter.Tendsto (fun k : ℕ => ‖Thm3.tauI (Thm3.Lam k) ξ ε s (Thm3.Xop (Thm3.Lam k) 0)‖)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun k : ℕ => ‖Thm3.tauIℂ (Thm3.Lam k) ξ ε s (Thm3.Xop (Thm3.Lam k) 0)‖)
        Filter.atTop Filter.atTop) ∧
    (0 ≤ s → ∀ k : ℕ,
      (s / 2) ^ (2 ^ k - 1) *
          Real.exp (-ξ * Thm2.cε ε *
            ((((2 ^ k - 1 : ℕ) : ℝ) + 1) - (((2 ^ k - 1 : ℕ) : ℝ) + 1) ^ ε)) *
          2 ^ k ≤
        ‖Thm3.tauIℂ (Thm3.Lam k) ξ ε s (Thm3.Xop (Thm3.Lam k) 0)‖) ∧
    (2 * Real.sqrt 2 * Real.exp (ξ * Thm2.cε ε) ≤ |s| →
      Filter.Tendsto
        (fun k : ℕ => ‖Thm3.tauI (Thm3.Lam k) ξ ε (s / Real.sqrt 2) (Thm3.Xop (Thm3.Lam k) 0)‖)
        Filter.atTop Filter.atTop)

end Publication
