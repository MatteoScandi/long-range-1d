import Analytic.Main
import Analytic.Fekete
import Analytic.Params
import Analytic.OneSpacer

open Filter Topology Analytic.Main

namespace Publication

/-- Statement bundle for **Theorem 8** (`\label{thm:analyticity}` in `analytic.tex`,
summarized as **Result 3** `\label{thm:analyticFreeEnergy}` in `Intro.tex`):
joint holomorphy of the infinite-volume free-energy density around `(β₀, 0)` from the
polymer expansion, Kotecký–Preiss criterion, Fekete subadditivity, and Vitali–Porter theorem. -/
def Theorem8Statement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V Ed : Type*} [DecidableEq V] [DecidableEq Ed] {sp : Ed → Finset V} : Prop :=
  -- Core Theorem 8: polymer + KP + Vitali–Porter analyticity
  (∀ {U Uᵣ : Set E} (_hUr : Uᵣ ⊆ U) (_hUrc : IsPreconnected Uᵣ) (x₀ : E) (_hx₀ : x₀ ∈ Uᵣ)
    (D : BlockRepresentation U sp)
    (_hreal : ∀ n, ∀ x ∈ Uᵣ, 0 < (D.Z n x).re ∧ (D.Z n x).im = 0)
    (φ : E → ℝ)
    (_hφ : ∀ x ∈ Uᵣ, Tendsto (fun n : ℕ => Real.log (D.Z n x).re / (n : ℝ)) atTop (𝓝 (φ x)))
    (_hV : VitaliPorter U Uᵣ),
    ∃ (ℓ : ℕ → E → ℂ) (f : E → ℂ),
      (∀ n, DifferentiableOn ℂ (ℓ n) U ∧ ∀ z ∈ U, Complex.exp (ℓ n z) = D.Z n z) ∧
      (∀ n, ∀ x ∈ Uᵣ, ℓ n x = Real.log (D.Z n x).re) ∧
      DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (fun n z => ℓ n z / (n : ℝ)) f atTop U ∧
      ∀ x ∈ Uᵣ, f x = φ x) ∧
  -- Lifted Theorem 8 with Fekete real-slice convergence proved from QBP subadditivity
  (∀ {U Uᵣ : Set E} (_hUr : Uᵣ ⊆ U) (_hUrc : IsPreconnected Uᵣ) (x₀ : E) (_hx₀ : x₀ ∈ Uᵣ)
    (D : BlockRepresentation U sp)
    (_hreal : ∀ n, ∀ x ∈ Uᵣ, 0 < (D.Z n x).re ∧ (D.Z n x).im = 0)
    (K c : E → ℝ)
    (_hsub : ∀ x ∈ Uᵣ, ∀ m n : ℕ,
      Real.log (D.Z (m + n) x).re ≤
        Real.log (D.Z m x).re + Real.log (D.Z n x).re + K x)
    (_hlow : ∀ x ∈ Uᵣ, ∀ n : ℕ, -c x * (n : ℝ) ≤ Real.log (D.Z n x).re)
    (_hV : VitaliPorter U Uᵣ),
    ∃ (ℓ : ℕ → E → ℂ) (f : E → ℂ) (φ : E → ℝ),
      (∀ n, DifferentiableOn ℂ (ℓ n) U ∧ ∀ z ∈ U, Complex.exp (ℓ n z) = D.Z n z) ∧
      (∀ n, ∀ x ∈ Uᵣ, ℓ n x = Real.log (D.Z n x).re) ∧
      DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (fun n z => ℓ n z / (n : ℝ)) f atTop U ∧
      ∀ x ∈ Uᵣ, Tendsto (fun n : ℕ => Real.log (D.Z n x).re / (n : ℝ)) atTop (𝓝 (φ x)) ∧
        f x = φ x)

end Publication
