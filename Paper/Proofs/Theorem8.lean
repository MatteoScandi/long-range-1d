import Paper.Statements.Theorem8

open Filter Topology Analytic.Main

namespace Publication

/-- Proof certificate for **Theorem 8** (`\label{thm:analyticity}`), including both the core
theorem (`Analytic.Main.analyticity`) and the lifted Fekete certificate that derives real-slice
convergence `hφ` from QBP subadditivity and linear lower bounds (`Analytic.Fekete.free_energy_real`). -/
theorem theorem8
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V Ed : Type*} [DecidableEq V] [DecidableEq Ed] {sp : Ed → Finset V} :
    Theorem8Statement (E := E) (sp := sp) := by
  refine ⟨?_, ?_⟩
  · intro U Uᵣ hUr hUrc x₀ hx₀ D hreal φ hφ hV
    exact Analytic.Main.analyticity hUr hUrc x₀ hx₀ D hreal φ hφ hV
  · intro U Uᵣ hUr hUrc x₀ hx₀ D hreal K c hsub hlow hV
    classical
    have hex : ∀ x, ∃ L : ℝ, x ∈ Uᵣ →
        Tendsto (fun n : ℕ => Real.log (D.Z n x).re / (n : ℝ)) atTop (𝓝 L) := by
      intro x
      by_cases hx : x ∈ Uᵣ
      · obtain ⟨L, hL⟩ := Analytic.Fekete.free_energy_real (fun n => Real.log (D.Z n x).re)
          (K x) (c x) (hsub x hx) (hlow x hx)
        exact ⟨L, fun _ => hL⟩
      · exact ⟨0, fun h => False.elim (hx h)⟩
    choose φ hφ using hex
    obtain ⟨ℓ, f, hℓ, hℓr, hf, hloc, hagree⟩ :=
      Analytic.Main.analyticity hUr hUrc x₀ hx₀ D hreal φ hφ hV
    exact ⟨ℓ, f, φ, hℓ, hℓr, hf, hloc, fun x hx => ⟨hφ x hx, hagree x hx⟩⟩

/-- Supporting certificate for **Theorem 8 (Lemma 10, `Params.choose`)**:
from long-range tail decay `JW(L) → 0` and one-spacer cluster decay `δ(L, M) → 0` as `M → ∞`,
one can choose block length `L`, spacer length `M ≥ L`, and complex neighborhood radii
`r_β, λ_* > 0` satisfying the per-block Kotecký–Preiss bound Eq. (381). -/
theorem theorem8_parameter_choice
    (β₀ C K d2 CΨ : ℝ) (hC : 0 < C) (JW : ℕ → ℝ) (hJW : Tendsto JW atTop (𝓝 0))
    (δ : ℕ → ℕ → ℝ) (hδ : ∀ L, Tendsto (δ L) atTop (𝓝 0))
    (η : ℕ → ℕ → ℝ → ℝ) (hη : ∀ L M, Tendsto (η L M) (𝓝[>] 0) (𝓝 0))
    (r₀ : ℕ → ℕ → ℝ) (hr₀ : ∀ L M, 0 < r₀ L M) :
    ∃ L M : ℕ, ∃ r lamS : ℝ, L ≤ M ∧ 0 < r ∧ r ≤ 1 ∧ r ≤ r₀ L M ∧ 0 < lamS ∧
      Real.exp (12 * C) * (2 * K ^ 6 * (δ L M + η L M r) +
        K ^ 14 * (Real.exp ((β₀ + 1) * d2 * JW L) - 1) +
        K ^ 14 * (Real.exp ((β₀ + 1) * d2 * lamS * M * CΨ) - 1)) ≤ C :=
  Analytic.Params.choose β₀ C K d2 CΨ hC JW hJW δ hδ η hη r₀ hr₀

end Publication
