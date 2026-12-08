import TwoBody.TDN

/-!
# Two-body interactions on `ℤ`: the setting

* `Model`: a C*-algebra with closed local subalgebras `loc P` (monotone in `P`, with disjoint
  regions commuting), and a finite family of self-adjoint two-body terms `Φ i ∈ loc {p i, q i}`.
* Truncations: `Hpart M P` is the sum of the terms satisfying a predicate `P`.
* Locality of restricted dynamics: if `K, Q ∈ loc Λ` then `τ K s Q ∈ loc Λ`.
* A Duhamel bound with a general majorant.
* The short-range Lieb–Robinson input for any subfamily of terms of length `≤ χ`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson

/-- A two-body lattice model on `ℤ`. -/
structure Model (𝔄 : Type*) [CStarAlgebra 𝔄] where
  ι : Type
  [fin : Fintype ι]
  Φ : ι → 𝔄
  p : ι → ℤ
  q : ι → ℤ
  loc : Set ℤ → Subalgebra ℂ 𝔄
  closed : ∀ P, IsClosed (loc P : Set 𝔄)
  mono : ∀ {P Q : Set ℤ}, P ⊆ Q → loc P ≤ loc Q
  comm : ∀ {P Q : Set ℤ} {a b : 𝔄}, a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b
  sa : ∀ i, IsSelfAdjoint (Φ i)
  mem : ∀ i, Φ i ∈ loc ({p i, q i} : Set ℤ)

attribute [instance] Model.fin

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄)

namespace Model

/-- Support of a term. -/
def S (i : M.ι) : Finset ℤ := {M.p i, M.q i}

/-- Length of a term. -/
def len (i : M.ι) : ℝ := |(M.p i : ℝ) - M.q i|

lemma len_nonneg (i : M.ι) : 0 ≤ M.len i := abs_nonneg _

lemma S_nonempty (i : M.ι) : (M.S i).Nonempty := by simp [S]

lemma S_card (i : M.ι) : (M.S i).card ≤ 2 := by
  unfold S; exact Finset.card_le_two

lemma mem_S (i : M.ι) : M.Φ i ∈ M.loc (M.S i : Set ℤ) := by
  simpa [S] using M.mem i

/-- Sum of the terms satisfying `P`. -/
def Hpart (P : M.ι → Prop) : 𝔄 := ∑ i ∈ univ.filter P, M.Φ i

lemma Hpart_sa (P : M.ι → Prop) : IsSelfAdjoint (M.Hpart P) :=
  isSelfAdjoint_sum _ (fun i _ => M.sa i)

lemma Hpart_eq_sum_ite (P : M.ι → Prop) :
    M.Hpart P = ∑ i, (if P i then M.Φ i else 0) := by
  unfold Hpart; rw [Finset.sum_filter]

lemma Hpart_add (P Q : M.ι → Prop) (h : ∀ i, ¬ (P i ∧ Q i)) :
    M.Hpart (fun i => P i ∨ Q i) = M.Hpart P + M.Hpart Q := by
  rw [Hpart_eq_sum_ite, Hpart_eq_sum_ite, Hpart_eq_sum_ite, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp_all

lemma Hpart_congr {P Q : M.ι → Prop} (h : ∀ i, P i ↔ Q i) : M.Hpart P = M.Hpart Q := by
  unfold Hpart; congr 1; ext i; simp [h i]

lemma Hpart_mem (P : M.ι → Prop) (Λ : Set ℤ) (h : ∀ i, P i → (M.S i : Set ℤ) ⊆ Λ) :
    M.Hpart P ∈ M.loc Λ := by
  unfold Hpart
  apply Subalgebra.sum_mem
  intro i hi
  exact M.mono (h i (Finset.mem_filter.mp hi).2) (M.mem_S i)

/-! ### Locality of restricted dynamics -/

lemma U_mem {K : 𝔄} {P : Set ℤ} (hK : K ∈ M.loc P) (s : ℝ) : U K s ∈ M.loc P := by
  let +nondep : NormedAlgebra ℚ 𝔄 := NormedAlgebra.restrictScalars ℚ ℂ 𝔄
  unfold U
  apply NormedSpace.exp_mem (R := ℂ) (M.closed P)
  rw [← Complex.coe_smul]
  exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ hK _) _

lemma τ_mem {K Q : 𝔄} {P : Set ℤ} (hK : K ∈ M.loc P) (hQ : Q ∈ M.loc P) (s : ℝ) :
    τ K s Q ∈ M.loc P := by
  unfold τ
  exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (M.U_mem hK s) hQ) (M.U_mem hK (-s))

end Model

/-! ### Duhamel with a general majorant -/

lemma τ_diff_le {H0 H1 : 𝔄} (h0 : IsSelfAdjoint H0) (h1 : IsSelfAdjoint H1) (A : 𝔄)
    (Bf B' : ℝ → ℝ) (hB : ∀ s, HasDerivAt Bf (B' s) s) (hB0 : 0 ≤ Bf 0)
    (t : ℝ) (ht : 0 ≤ t) (hM : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖comm H1 (τ H0 s A)‖ ≤ B' s) :
    ‖τ (H0 + H1) t A - τ H0 t A‖ ≤ Bf t := by
  have hH : IsSelfAdjoint (H0 + H1) := h0.add h1
  set H := H0 + H1 with hHdef
  set g : ℝ → 𝔄 := fun s => U H (-s) * τ H0 s A * U H s with hg
  set x0 : 𝔄 := I • H0 with hx0
  set x1 : 𝔄 := I • H1 with hx1
  have hx : I • H = x0 + x1 := by rw [hHdef, smul_add]
  set g' : ℝ → 𝔄 := fun s => U H (-s) * -(comm x1 (τ H0 s A)) * U H s with hg'
  have hderiv : ∀ s, HasDerivAt g (g' s) s := by
    intro s
    have hfun : g = fun s => NormedSpace.exp (s • -(x0 + x1)) *
        (NormedSpace.exp (s • x0) * A * NormedSpace.exp (s • -x0)) *
          NormedSpace.exp (s • (x0 + x1)) := by
      funext s
      simp only [hg, τ, U, hx, ← hx0, neg_smul, smul_neg]
    rw [hfun]
    have hQ := ((hasDerivAt_exp_smul' x0 s).mul_const A).mul (hasDerivAt_exp_smul (-x0) s)
    have hF := ((hasDerivAt_exp_smul (-(x0 + x1)) s).mul hQ).mul
      (hasDerivAt_exp_smul' (x0 + x1) s)
    convert hF using 1
    simp only [Pi.mul_apply, hg', LiebRobinson.comm, τ, U, hx, ← hx0, neg_smul, smul_neg]
    noncomm_ring
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖g' s‖ ≤ B' s := by
    intro s hs
    rw [hg', norm_conj_unitary (U_mem_unitary hH (-s)) (U_mem_unitary hH s), norm_neg, hx1,
      comm_smul_left, norm_smul, Complex.norm_I, one_mul]
    exact hM s hs
  have hg0 : g 0 = A := by simp [hg]
  have hseg := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s => g s - g 0) (f' := g')
    (fun s _ => ((hderiv s).sub_const (g 0)).continuousAt.continuousWithinAt)
    (fun s _ => ((hderiv s).sub_const (g 0)).hasDerivWithinAt)
    (by simpa using hB0) hB hbound ⟨ht, le_rfl⟩
  simp only [hg0] at hseg
  have hdiff : τ H t A - τ H0 t A = U H t * (A - g t) * U H (-t) := by
    have e1 : U H t * g t * U H (-t) = τ H0 t A := by
      simp only [hg]
      calc U H t * (U H (-t) * τ H0 t A * U H t) * U H (-t)
          = (U H t * U H (-t)) * τ H0 t A * (U H t * U H (-t)) := by noncomm_ring
        _ = τ H0 t A := by rw [U_mul_U_neg hH]; simp
    rw [← e1, τ]; noncomm_ring
  rw [hdiff, norm_conj_unitary (U_mem_unitary hH t) (U_mem_unitary hH (-t)), norm_sub_rev]
  exact hseg

end TwoBody
