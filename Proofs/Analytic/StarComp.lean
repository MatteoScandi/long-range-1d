/-
# Lemma `lemma:starComp` and the expansion Eq. (320)

**Lemma starComp.**  `T_⋆(T e^{∫A} T e^{∫B}) = T e^{∫(A+B)}`.  At order `ℓ` of the Dyson
series the right-hand side integrates the ordered product
`(A(v₁)+B(v₁)) ⋯ (A(v_ℓ)+B(v_ℓ))` over the simplex.  Expanding the product gives one term
per word `w ∈ {A,B}^ℓ`.  These are exactly the terms of Eq. (310) that the `⋆`-ordering
produces, so the identity is the expansion of a non-commutative product (`prod_add_expand`).
Integrating against any measure on the simplex then gives the identity for each Dyson term
(`dyson_term_expand`).

**Eq. (320).**  Inside `T_⋆` the factors commute and associate.  Hence
`ω_⋆(∏V ∏_{e∈W}(1+U_e) ∏_{g∈Q}(1+Q_g)) = ∑_{E⊆W} ∑_{G⊆Q} ω_⋆(∏V ∏_E U ∏_G Q)`
(`expand_320`), for any additive functional `ω_⋆` on a commutative ring.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset MeasureTheory

namespace Analytic.StarComp

/-- Ordered product of sums = sum over words of ordered products (any semiring). -/
theorem prod_add_expand {R : Type*} [Semiring R] :
    ∀ (n : ℕ) (A B : Fin n → R),
      (List.ofFn fun i => A i + B i).prod =
        ∑ σ : Fin n → Bool, (List.ofFn fun i => if σ i then A i else B i).prod
  | 0, A, B => by simp
  | n + 1, A, B => by
    rw [List.ofFn_succ, List.prod_cons, prod_add_expand n, add_mul, Finset.mul_sum,
      Finset.mul_sum]
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [Fin.consEquiv, List.ofFn_succ]

/-- **Lemma starComp**, Dyson term by Dyson term: for any measure `μ` on the time variables
(the ordered simplex) and integrable integrands. -/
theorem dyson_term_expand {𝔄 : Type*} [NormedRing 𝔄] [NormedSpace ℝ 𝔄] [CompleteSpace 𝔄]
    {n : ℕ} (μ : Measure (Fin n → ℝ)) (A B : ℝ → 𝔄)
    (hint : ∀ σ : Fin n → Bool,
      Integrable (fun v : Fin n → ℝ =>
        (List.ofFn fun i => if σ i then A (v i) else B (v i)).prod) μ) :
    ∫ v, (List.ofFn fun i => A (v i) + B (v i)).prod ∂μ =
      ∑ σ : Fin n → Bool, ∫ v, (List.ofFn fun i => if σ i then A (v i) else B (v i)).prod ∂μ := by
  rw [← integral_finsetSum _ fun σ _ => hint σ]
  congr 1
  funext v
  exact prod_add_expand n (fun i => A (v i)) (fun i => B (v i))

/-- **Eq. (320)**: the subset expansion inside the commutative `⋆`-ordered algebra. -/
theorem expand_320 {R : Type*} [CommRing R] (ω : R →+ ℂ) {ιV ιW ιQ : Type*}
    (Vs : Finset ιV) (Ws : Finset ιW) (Qs : Finset ιQ) (V : ιV → R) (U : ιW → R)
    (Q : ιQ → R) :
    ω ((∏ i ∈ Vs, V i) * (∏ e ∈ Ws, (1 + U e)) * ∏ g ∈ Qs, (1 + Q g)) =
      ∑ E ∈ Ws.powerset, ∑ G ∈ Qs.powerset,
        ω ((∏ i ∈ Vs, V i) * (∏ e ∈ E, U e) * ∏ g ∈ G, Q g) := by
  rw [prod_one_add, prod_one_add]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
  exact sum_comm

end Analytic.StarComp
