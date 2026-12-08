/-
# Lemma `lemma:holder` — the multi-factor Hölder bound for complex Gibbs weights

We work in the eigenbasis of the (Hermitian) block Hamiltonian `H_C`, so that
`e^{-wH_C}` is the diagonal matrix `diag(e^{-w E_k})`.  Every exponential is written as a
complex power `P^w = diag(p_k^w)` of a fixed positive diagonal matrix `P = diag(p)`
(`p_k = e^{-β E_k}`).

The core statement (`holder_list`) is the generalised Hölder inequality

  |Tr(P^{w₁} O₁ P^{w₂} O₂ ⋯ P^{w_n} O_n R)| ≤ Tr(P) · ‖O₁‖ ⋯ ‖O_n‖ · ‖R‖ ,
  Re wⱼ ≥ 0 ,  Σ Re wⱼ = 1 ,

for the ℓ²-operator norm.  It is proved by induction on `n` with Hadamard's three-lines
theorem (Mathlib), instead of Schatten-class Hölder (not in Mathlib).  Imaginary parts of
the exponents are unitary and are absorbed into the `Oⱼ`.

The paper's Lemma holder (`holder_gibbs`) and the strip bound used in Lemma oneSpacer
(`holder_strip`) are corollaries.
-/
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.CStarAlgebra.Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Complex Matrix
open scoped Matrix.Norms.L2Operator

namespace Analytic.Holder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Dg p w = P^w`, `P = diag p`. -/
noncomputable def Dg (p : ι → ℝ) (w : ℂ) : Matrix ι ι ℂ :=
  diagonal fun k => exp (w * (Real.log (p k) : ℂ))

lemma Dg_add (p : ι → ℝ) (w₁ w₂ : ℂ) : Dg p (w₁ + w₂) = Dg p w₁ * Dg p w₂ := by
  simp only [Dg, diagonal_mul_diagonal, add_mul, exp_add]

lemma Dg_one (p : ι → ℝ) (hp : ∀ k, 0 < p k) : Dg p 1 = diagonal fun k => ((p k : ℝ) : ℂ) := by
  unfold Dg
  congr 1
  funext k
  rw [one_mul, ← ofReal_exp, Real.exp_log (hp k)]

lemma norm_Dg_le (p : ι → ℝ) (w : ℂ) {B : ℝ} (hB : ∀ k, |Real.log (p k)| ≤ B) :
    ‖Dg p w‖ ≤ Real.exp (|w.re| * B) := by
  unfold Dg
  rw [l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun k => ?_
  rw [norm_exp]
  apply Real.exp_le_exp.2
  have : (w * (Real.log (p k) : ℂ)).re = w.re * Real.log (p k) := by simp
  rw [this]
  calc w.re * Real.log (p k) ≤ |w.re * Real.log (p k)| := le_abs_self _
    _ = |w.re| * |Real.log (p k)| := abs_mul _ _
    _ ≤ |w.re| * B := mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)

/-- A uniform bound on `|log p_k|`. -/
noncomputable def logB (p : ι → ℝ) : ℝ := ∑ k, |Real.log (p k)|

lemma abs_log_le_logB (p : ι → ℝ) (k : ι) : |Real.log (p k)| ≤ logB p :=
  Finset.single_le_sum (f := fun k => |Real.log (p k)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ k)

lemma norm_Dg_le_one (p : ι → ℝ) {w : ℂ} (hw : w.re = 0) : ‖Dg p w‖ ≤ 1 := by
  have := norm_Dg_le p w (abs_log_le_logB p)
  rwa [hw, abs_zero, zero_mul, Real.exp_zero] at this

lemma norm_Dg_le_exp (p : ι → ℝ) {w : ℂ} (hw : |w.re| ≤ 1) :
    ‖Dg p w‖ ≤ Real.exp (logB p) := by
  refine (norm_Dg_le p w (abs_log_le_logB p)).trans (Real.exp_le_exp.2 ?_)
  have h0 : 0 ≤ logB p := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [abs_nonneg w.re]

/-- Diagonal entries are bounded by the operator norm. -/
lemma norm_entry_le (A : Matrix ι ι ℂ) (k : ι) : ‖A k k‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single k (1 : ℂ)))
  have hx : ‖(WithLp.toLp 2 (Pi.single k (1 : ℂ)) : EuclideanSpace ℂ ι)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∀ x : ι, ‖(Pi.single k (1 : ℂ) : ι → ℂ) x‖ ^ 2 = if x = k then 1 else 0 := by
      intro x; by_cases hx : x = k <;> simp [Pi.single_apply, hx]
    simp only [WithLp.ofLp_toLp, this, Finset.sum_ite_eq', Finset.mem_univ, if_true, Real.sqrt_one]
  rw [hx, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℂ).symm
    (A *ᵥ (WithLp.toLp 2 (Pi.single k (1 : ℂ)) : EuclideanSpace ℂ ι))) k
  refine le_trans (le_of_eq ?_) this
  simp [mulVec, dotProduct, Pi.single_apply]

lemma norm_trace_le_card (A : Matrix ι ι ℂ) : ‖trace A‖ ≤ Fintype.card ι * ‖A‖ := by
  unfold trace
  calc ‖∑ k, diag A k‖ ≤ ∑ k, ‖diag A k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, ‖A‖ := Finset.sum_le_sum fun k _ => norm_entry_le A k
    _ = _ := by simp

/-- Base case: `|Tr(P M)| ≤ Tr(P) ‖M‖`. -/
lemma norm_trace_diag_mul_le (p : ι → ℝ) (hp : ∀ k, 0 ≤ p k) (M : Matrix ι ι ℂ) :
    ‖trace (diagonal (fun k => ((p k : ℝ) : ℂ)) * M)‖ ≤ (∑ k, p k) * ‖M‖ := by
  unfold trace
  calc ‖∑ k, diag (diagonal (fun k => ((p k : ℝ) : ℂ)) * M) k‖
      ≤ ∑ k, ‖diag (diagonal (fun k => ((p k : ℝ) : ℂ)) * M) k‖ := norm_sum_le _ _
    _ ≤ ∑ k, p k * ‖M‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [diag, diagonal_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hp k)]
        exact mul_le_mul_of_nonneg_left (norm_entry_le M k) (hp k)
    _ = _ := by rw [Finset.sum_mul]

/-- Norm of an ordered product, with a trailing factor. -/
lemma norm_prod_mul_le {α : Type*} (f : α → Matrix ι ι ℂ) (g : α → ℝ)
    (hfg : ∀ x, ‖f x‖ ≤ g x) (hg : ∀ x, 0 ≤ g x) :
    ∀ (l : List α) (R : Matrix ι ι ℂ), ‖(l.map f).prod * R‖ ≤ (l.map g).prod * ‖R‖
  | [], R => by simp
  | x :: l, R => by
      simp only [List.map_cons, List.prod_cons]
      rw [mul_assoc]
      calc ‖f x * ((l.map f).prod * R)‖ ≤ ‖f x‖ * ‖(l.map f).prod * R‖ := norm_mul_le _ _
        _ ≤ g x * ((l.map g).prod * ‖R‖) :=
            mul_le_mul (hfg x) (norm_prod_mul_le f g hfg hg l R) (norm_nonneg _) (hg x)
        _ = _ := by ring

/-- The ordered product `P^{w₁}O₁ ⋯ P^{w_n}O_n`. -/
noncomputable def lp (p : ι → ℝ) (l : List (ℂ × Matrix ι ι ℂ)) : Matrix ι ι ℂ :=
  (l.map fun x => Dg p x.1 * x.2).prod

/-- `‖O₁‖ ⋯ ‖O_n‖`. -/
noncomputable def nprod (l : List (ℂ × Matrix ι ι ℂ)) : ℝ := (l.map fun x => ‖x.2‖).prod

lemma nprod_nonneg (l : List (ℂ × Matrix ι ι ℂ)) : 0 ≤ nprod l :=
  List.prod_nonneg fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
    exact norm_nonneg _

/-- Products with purely imaginary exponents are contractions times the `‖Oⱼ‖`. -/
lemma norm_lp_imag_le (p : ι → ℝ) (l : List (ℂ × Matrix ι ι ℂ)) (hl : ∀ x ∈ l, x.1.re = 0)
    (R : Matrix ι ι ℂ) : ‖lp p l * R‖ ≤ nprod l * ‖R‖ := by
  classical
  -- restrict to the elements of `l`
  have key := norm_prod_mul_le (α := {x // x ∈ l}) (fun x => Dg p x.1.1 * x.1.2)
    (fun x => ‖x.1.2‖) (fun x => by
      calc ‖Dg p x.1.1 * x.1.2‖ ≤ ‖Dg p x.1.1‖ * ‖x.1.2‖ := norm_mul_le _ _
        _ ≤ 1 * ‖x.1.2‖ := mul_le_mul_of_nonneg_right (norm_Dg_le_one p (hl _ x.2))
            (norm_nonneg _)
        _ = _ := one_mul _) (fun _ => norm_nonneg _) l.attach R
  simpa [lp, nprod, List.map_attach_eq_pmap, List.pmap_eq_map] using key


lemma list_prod_le_prod {α : Type*} (f g : α → ℝ) (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    ∀ l : List α, (l.map f).prod ≤ (l.map g).prod
  | [] => le_rfl
  | x :: l => by
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul (hfg x) (list_prod_le_prod f g hf hfg l)
        (List.prod_nonneg fun a ha => by
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha; exact hf y) ((hf x).trans (hfg x))

lemma differentiable_Dg (p : ι → ℝ) {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ fun ξ => Dg p (g ξ) := by
  have h : (fun ξ => Dg p (g ξ)) = fun ξ =>
      (LinearMap.toContinuousLinearMap (diagonalLinearMap ι ℂ ℂ))
        (fun k => exp (g ξ * (Real.log (p k) : ℂ))) := by
    funext ξ; rfl
  rw [h]
  exact (ContinuousLinearMap.differentiable _).comp
    (differentiable_pi.2 fun k => (hg.mul_const _).cexp)

/-- The list carried along the three-lines interpolation. -/
noncomputable def stripList (p : ι → ℝ) (l : List (ℂ × Matrix ι ι ℂ)) (b₀ : ℝ) (ξ : ℂ) :
    List (ℂ × Matrix ι ι ℂ) :=
  l.map fun x => ((1 - ξ) * ((x.1.re / (1 - b₀) : ℝ) : ℂ), Dg p (I * (x.1.im : ℂ)) * x.2)

lemma differentiable_lp_strip (p : ι → ℝ) (b₀ : ℝ) :
    ∀ l : List (ℂ × Matrix ι ι ℂ), Differentiable ℂ fun ξ => lp p (stripList p l b₀ ξ)
  | [] => by simp [lp, stripList]
  | x :: l => by
      simp only [lp, stripList, List.map_cons, List.prod_cons]
      exact ((differentiable_Dg p ((differentiable_const _).sub differentiable_id |>.mul
        (differentiable_const _))).mul (differentiable_const _)).mul
        (differentiable_lp_strip p b₀ l)

lemma Dg_I_mul_norm (p : ι → ℝ) (y : ℝ) (O : Matrix ι ι ℂ) : ‖Dg p (I * (y : ℂ)) * O‖ ≤ ‖O‖ :=
  calc ‖Dg p (I * (y : ℂ)) * O‖ ≤ ‖Dg p (I * (y : ℂ))‖ * ‖O‖ := norm_mul_le _ _
    _ ≤ 1 * ‖O‖ := mul_le_mul_of_nonneg_right (norm_Dg_le_one p (by simp)) (norm_nonneg _)
    _ = ‖O‖ := one_mul _

lemma stripList_re (p : ι → ℝ) (l : List (ℂ × Matrix ι ι ℂ)) (b₀ : ℝ) (ξ : ℂ) :
    ∀ x ∈ stripList p l b₀ ξ, ∃ y ∈ l, x.1.re = (1 - ξ.re) * (y.1.re / (1 - b₀)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  refine ⟨y, hy, ?_⟩
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, mul_zero, sub_zero]

lemma nprod_stripList_le (p : ι → ℝ) (b₀ : ℝ) (ξ : ℂ) :
    ∀ l : List (ℂ × Matrix ι ι ℂ), nprod (stripList p l b₀ ξ) ≤ nprod l
  | [] => by simp [nprod, stripList]
  | x :: l => by
    have ih := nprod_stripList_le p b₀ ξ l
    simp only [nprod, stripList, List.map_cons, List.prod_cons] at ih ⊢
    exact mul_le_mul (Dg_I_mul_norm p x.1.im x.2) ih (nprod_nonneg _) (norm_nonneg _)

lemma lp_stripList_at (p : ι → ℝ) (b₀ : ℝ) (hb : b₀ ≠ 1) :
    ∀ l : List (ℂ × Matrix ι ι ℂ), lp p (stripList p l b₀ (b₀ : ℂ)) = lp p l
  | [] => by simp [lp, stripList]
  | x :: l => by
    have ih := lp_stripList_at p b₀ hb l
    simp only [lp, stripList, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, ← mul_assoc, ← Dg_add]
    congr 2
    have hd : (1 : ℝ) - b₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
    have : ((1 : ℂ) - (b₀ : ℂ)) * ((x.1.re / (1 - b₀) : ℝ) : ℂ) = (x.1.re : ℂ) := by
      rw [← ofReal_one, ← ofReal_sub, ← ofReal_mul]
      congr 1
      field_simp
    rw [this]
    conv_rhs => rw [← Complex.re_add_im x.1]
    ring

/-- **Generalised Hölder inequality** (core of Lemma holder). -/
theorem holder_aux (p : ι → ℝ) (hp : ∀ k, 0 < p k) (n : ℕ) :
    ∀ l : List (ℂ × Matrix ι ι ℂ), l.length = n → (∀ x ∈ l, 0 ≤ x.1.re) →
      (l.map fun x => x.1.re).sum = 1 → ∀ R : Matrix ι ι ℂ,
      ‖trace (lp p l * R)‖ ≤ (∑ k, p k) * nprod l * ‖R‖ := by
  induction n with
  | zero =>
    intro l hl _ hsum _
    rw [List.length_eq_zero_iff] at hl
    subst hl; simp at hsum
  | succ n ih =>
    intro l hl hnn hsum R
    obtain ⟨⟨ζ₀, O₀⟩, l', rfl⟩ : ∃ x l', l = x :: l' := by
      cases l with
      | nil => simp at hl
      | cons x l' => exact ⟨x, l', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    set S := ∑ k, p k with hSdef
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => (hp k).le
    have hnn' : ∀ x ∈ l', 0 ≤ x.1.re := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
    have hb₀ : 0 ≤ ζ₀.re := hnn _ List.mem_cons_self
    have hsum' : (l'.map fun x => x.1.re).sum = 1 - ζ₀.re := by
      simp only [List.map_cons, List.sum_cons] at hsum; linarith
    have hnprod : nprod ((ζ₀, O₀) :: l') = ‖O₀‖ * nprod l' := by
      simp [nprod]
    have hlp : lp p ((ζ₀, O₀) :: l') = Dg p ζ₀ * O₀ * lp p l' := by
      simp [lp]
    have hA : 0 ≤ (l'.map fun x => x.1.re).sum :=
      List.sum_nonneg fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact hnn' x hx
    rcases eq_or_lt_of_le (show ζ₀.re ≤ 1 by linarith) with h1 | h1
    · -- all the weight sits on the first factor
      have hzero : ∀ x ∈ l', x.1.re = 0 := by
        intro x hx
        have hle : x.1.re ≤ (l'.map fun x => x.1.re).sum :=
          List.single_le_sum (fun a ha => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact hnn' y hy) _
            (List.mem_map_of_mem hx)
        linarith [hnn' x hx]
      have heq : lp p ((ζ₀, O₀) :: l') * R =
          diagonal (fun k => ((p k : ℝ) : ℂ)) * (Dg p (ζ₀ - 1) * O₀ * (lp p l' * R)) := by
        rw [hlp, ← Dg_one p hp, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Dg_add]
        simp [mul_assoc]
      rw [heq]
      refine (norm_trace_diag_mul_le p (fun k => (hp k).le) _).trans ?_
      rw [hnprod]
      have h2 : ‖Dg p (ζ₀ - 1) * O₀ * (lp p l' * R)‖ ≤ ‖O₀‖ * (nprod l' * ‖R‖) := by
        calc ‖Dg p (ζ₀ - 1) * O₀ * (lp p l' * R)‖
            ≤ ‖Dg p (ζ₀ - 1) * O₀‖ * ‖lp p l' * R‖ := norm_mul_le _ _
          _ ≤ ‖O₀‖ * (nprod l' * ‖R‖) := by
            apply mul_le_mul _ (norm_lp_imag_le p l' hzero R) (norm_nonneg _) (norm_nonneg _)
            calc ‖Dg p (ζ₀ - 1) * O₀‖ ≤ ‖Dg p (ζ₀ - 1)‖ * ‖O₀‖ := norm_mul_le _ _
              _ ≤ 1 * ‖O₀‖ := mul_le_mul_of_nonneg_right
                  (norm_Dg_le_one p (by simp [h1])) (norm_nonneg _)
              _ = ‖O₀‖ := one_mul _
      calc S * ‖Dg p (ζ₀ - 1) * O₀ * (lp p l' * R)‖ ≤ S * (‖O₀‖ * (nprod l' * ‖R‖)) :=
            mul_le_mul_of_nonneg_left h2 hS
        _ = S * (‖O₀‖ * nprod l') * ‖R‖ := by ring
    · -- three-lines interpolation in the first exponent
      set b₀ := ζ₀.re with hb₀def
      have hd : 0 < 1 - b₀ := by linarith
      set O₀' := Dg p (I * (ζ₀.im : ℂ)) * O₀ with hO₀'
      set a := S * nprod ((ζ₀, O₀) :: l') * ‖R‖ with hadef
      have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hS (nprod_nonneg _)) (norm_nonneg _)
      let F : ℂ → ℂ := fun ξ => trace (Dg p ξ * O₀' * (lp p (stripList p l' b₀ ξ) * R))
      -- the strip list at a point of the strip
      have hstrip_re := stripList_re p l' b₀
      have hnprod_strip : ∀ ξ, nprod (stripList p l' b₀ ξ) ≤ nprod l' := fun ξ =>
        nprod_stripList_le p b₀ ξ l'
      -- (1) value at `b₀`
      have hF : F b₀ = trace (lp p ((ζ₀, O₀) :: l') * R) := by
        have e1 : Dg p (b₀ : ℂ) * O₀' = Dg p ζ₀ * O₀ := by
          rw [hO₀', ← mul_assoc, ← Dg_add]
          congr 2
          conv_rhs => rw [← Complex.re_add_im ζ₀]
          ring
        have e2 : lp p (stripList p l' b₀ (b₀ : ℂ)) = lp p l' :=
          lp_stripList_at p b₀ h1.ne l'
        show trace (Dg p (b₀ : ℂ) * O₀' * (lp p (stripList p l' b₀ (b₀ : ℂ)) * R)) = _
        rw [e1, e2, hlp]; simp only [mul_assoc]
      -- (2) differentiability and boundedness
      have hdiff : Differentiable ℂ F := by
        have h1 : Differentiable ℂ fun ξ => Dg p ξ * O₀' * (lp p (stripList p l' b₀ ξ) * R) :=
          ((differentiable_Dg p differentiable_id).mul (differentiable_const _)).mul
            ((differentiable_lp_strip p b₀ l').mul (differentiable_const _))
        exact (ContinuousLinearMap.differentiable
          (LinearMap.toContinuousLinearMap (traceLinearMap ι ℂ ℂ))).comp h1
      have hbdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
        set B := logB p
        let g : ℂ × Matrix ι ι ℂ → ℝ := fun x =>
          Real.exp (|x.1.re / (1 - b₀)| * B) * ‖Dg p (I * (x.1.im : ℂ)) * x.2‖
        refine ⟨Fintype.card ι * (Real.exp B * ‖O₀'‖ * ((l'.map g).prod * ‖R‖)), ?_⟩
        rintro _ ⟨ξ, hξ, rfl⟩
        have hξ' : ξ.re ∈ Set.Icc (0 : ℝ) 1 := hξ
        simp only [Function.comp_apply, F]
        refine (norm_trace_le_card _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        calc ‖Dg p ξ * O₀' * (lp p (stripList p l' b₀ ξ) * R)‖
            ≤ ‖Dg p ξ * O₀'‖ * ‖lp p (stripList p l' b₀ ξ) * R‖ := norm_mul_le _ _
          _ ≤ (Real.exp B * ‖O₀'‖) * ((l'.map g).prod * ‖R‖) := by
            apply mul_le_mul _ _ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
            · calc ‖Dg p ξ * O₀'‖ ≤ ‖Dg p ξ‖ * ‖O₀'‖ := norm_mul_le _ _
                _ ≤ Real.exp B * ‖O₀'‖ := mul_le_mul_of_nonneg_right
                    (norm_Dg_le_exp p (by rw [abs_le]; constructor <;> linarith [hξ'.1, hξ'.2]))
                    (norm_nonneg _)
            · have := norm_prod_mul_le
                (fun x : ℂ × Matrix ι ι ℂ => Dg p ((1 - ξ) * ((x.1.re / (1 - b₀) : ℝ) : ℂ)) *
                  (Dg p (I * (x.1.im : ℂ)) * x.2)) g (fun x => by
                    calc _ ≤ ‖Dg p ((1 - ξ) * ((x.1.re / (1 - b₀) : ℝ) : ℂ))‖ *
                          ‖Dg p (I * (x.1.im : ℂ)) * x.2‖ := norm_mul_le _ _
                      _ ≤ _ := by
                        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                        refine (norm_Dg_le p _ (abs_log_le_logB p)).trans
                          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_
                            (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
                        have : ((1 - ξ) * ((x.1.re / (1 - b₀) : ℝ) : ℂ)).re =
                            (1 - ξ.re) * (x.1.re / (1 - b₀)) := by
                          simp only [Complex.mul_re, Complex.sub_re, Complex.one_re,
                            Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
                            mul_zero, sub_zero]
                        rw [this, abs_mul]
                        have h0 : |1 - ξ.re| ≤ 1 := by
                          rw [abs_le]; constructor <;> linarith [hξ'.1, hξ'.2]
                        nlinarith [abs_nonneg (x.1.re / (1 - b₀)), abs_nonneg (1 - ξ.re)])
                (fun x => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) l' R
              have e : lp p (stripList p l' b₀ ξ) = (l'.map fun x : ℂ × Matrix ι ι ℂ =>
                  Dg p ((1 - ξ) * ((x.1.re / (1 - b₀) : ℝ) : ℂ)) *
                    (Dg p (I * (x.1.im : ℂ)) * x.2)).prod := by
                simp only [lp, stripList, List.map_map]; rfl
              rw [e]; exact this
          _ = Real.exp B * ‖O₀'‖ * ((l'.map g).prod * ‖R‖) := by ring
      -- (3) the line `Re ξ = 0`: induction hypothesis
      have hline0 : ∀ ξ ∈ re ⁻¹' {(0 : ℝ)}, ‖F ξ‖ ≤ a := by
        intro ξ hξ
        have hξ0 : ξ.re = 0 := hξ
        have hrot : F ξ = trace (lp p (stripList p l' b₀ ξ) * (R * (Dg p ξ * O₀'))) := by
          simp only [F]
          rw [trace_mul_comm (Dg p ξ * O₀'), mul_assoc]
        have hlen : (stripList p l' b₀ ξ).length = n := by simp [stripList, hl]
        have hnn'' : ∀ x ∈ stripList p l' b₀ ξ, 0 ≤ x.1.re := by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := hstrip_re ξ x hx
          rw [hxy, hξ0, sub_zero, one_mul]
          exact div_nonneg (hnn' y hy) hd.le
        have hsum'' : ((stripList p l' b₀ ξ).map fun x => x.1.re).sum = 1 := by
          have : ((stripList p l' b₀ ξ).map fun x => x.1.re) =
              l'.map fun x => x.1.re * (1 - b₀)⁻¹ := by
            simp only [stripList, List.map_map]
            refine List.map_congr_left fun x _ => ?_
            simp only [Function.comp_apply, Complex.mul_re, Complex.sub_re, Complex.one_re,
              Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, mul_zero,
              sub_zero, hξ0]
            ring
          rw [this, List.sum_map_mul_right, hsum', mul_inv_cancel₀ hd.ne']
        have := ih _ hlen hnn'' hsum'' (R * (Dg p ξ * O₀'))
        rw [hrot]
        refine this.trans ?_
        have hR : ‖R * (Dg p ξ * O₀')‖ ≤ ‖R‖ * ‖O₀‖ := by
          calc ‖R * (Dg p ξ * O₀')‖ ≤ ‖R‖ * ‖Dg p ξ * O₀'‖ := norm_mul_le _ _
            _ ≤ ‖R‖ * ‖O₀‖ := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
              calc ‖Dg p ξ * O₀'‖ ≤ ‖Dg p ξ‖ * ‖O₀'‖ := norm_mul_le _ _
                _ ≤ 1 * ‖O₀‖ := mul_le_mul (norm_Dg_le_one p hξ0) (Dg_I_mul_norm p _ _)
                    (norm_nonneg _) zero_le_one
                _ = ‖O₀‖ := one_mul _
        rw [hadef, hnprod]
        calc S * nprod (stripList p l' b₀ ξ) * ‖R * (Dg p ξ * O₀')‖
            ≤ S * nprod l' * (‖R‖ * ‖O₀‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hnprod_strip ξ) hS) hR (norm_nonneg _)
                (mul_nonneg hS (nprod_nonneg _))
          _ = S * (‖O₀‖ * nprod l') * ‖R‖ := by ring
      -- (4) the line `Re ξ = 1`: base case
      have hline1 : ∀ ξ ∈ re ⁻¹' {(1 : ℝ)}, ‖F ξ‖ ≤ a := by
        intro ξ hξ
        have hξ1 : ξ.re = 1 := hξ
        have hrw : F ξ = trace (diagonal (fun k => ((p k : ℝ) : ℂ)) *
            (Dg p (ξ - 1) * O₀' * (lp p (stripList p l' b₀ ξ) * R))) := by
          have hD : Dg p ξ = Dg p 1 * Dg p (ξ - 1) := by rw [← Dg_add]; congr 1; ring
          show trace (Dg p ξ * O₀' * (lp p (stripList p l' b₀ ξ) * R)) = _
          rw [hD, Dg_one p hp]
          simp only [mul_assoc]
        rw [hrw]
        refine (norm_trace_diag_mul_le p (fun k => (hp k).le) _).trans ?_
        have himag : ∀ x ∈ stripList p l' b₀ ξ, x.1.re = 0 := by
          intro x hx
          obtain ⟨y, -, hxy⟩ := hstrip_re ξ x hx
          rw [hxy, hξ1, sub_self, zero_mul]
        have h2 : ‖Dg p (ξ - 1) * O₀' * (lp p (stripList p l' b₀ ξ) * R)‖ ≤
            ‖O₀‖ * (nprod l' * ‖R‖) := by
          calc _ ≤ ‖Dg p (ξ - 1) * O₀'‖ * ‖lp p (stripList p l' b₀ ξ) * R‖ := norm_mul_le _ _
            _ ≤ ‖O₀‖ * (nprod l' * ‖R‖) := by
              apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
              · calc ‖Dg p (ξ - 1) * O₀'‖ ≤ ‖Dg p (ξ - 1)‖ * ‖O₀'‖ := norm_mul_le _ _
                  _ ≤ 1 * ‖O₀‖ := mul_le_mul (norm_Dg_le_one p (by simp [hξ1]))
                      (Dg_I_mul_norm p _ _) (norm_nonneg _) zero_le_one
                  _ = ‖O₀‖ := one_mul _
              · exact (norm_lp_imag_le p _ himag R).trans
                  (mul_le_mul_of_nonneg_right (hnprod_strip ξ) (norm_nonneg _))
        rw [hadef, hnprod]
        calc S * ‖Dg p (ξ - 1) * O₀' * (lp p (stripList p l' b₀ ξ) * R)‖
            ≤ S * (‖O₀‖ * (nprod l' * ‖R‖)) := mul_le_mul_of_nonneg_left h2 hS
          _ = S * (‖O₀‖ * nprod l') * ‖R‖ := by ring
      -- (5) Hadamard
      have hmem : (b₀ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
        show ((b₀ : ℂ)).re ∈ Set.Icc (0 : ℝ) 1
        simp only [ofReal_re]; exact ⟨hb₀, h1.le⟩
      have key := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hmem
        hdiff.diffContOnCl hbdd hline0 hline1
      rw [hF] at key
      refine key.trans (le_of_eq ?_)
      simp only [ofReal_re]
      rw [← Real.rpow_add' ha0 (by norm_num), sub_add_cancel, Real.rpow_one]

theorem holder_list (p : ι → ℝ) (hp : ∀ k, 0 < p k) (l : List (ℂ × Matrix ι ι ℂ))
    (hnn : ∀ x ∈ l, 0 ≤ x.1.re) (hsum : (l.map fun x => x.1.re).sum = 1) (R : Matrix ι ι ℂ) :
    ‖trace (lp p l * R)‖ ≤ (∑ k, p k) * nprod l * ‖R‖ :=
  holder_aux p hp l.length l rfl hnn hsum R


/-! ### Corollaries: the Gibbs form of Lemma holder and the strip bound of Lemma oneSpacer

`H_C = diag(E_k)` in its eigenbasis, `Ex E u = e^{uH_C}`. -/

/-- `e^{uH}` in the eigenbasis of `H`. -/
noncomputable def Ex (E : ι → ℝ) (u : ℂ) : Matrix ι ι ℂ := diagonal fun k => exp (u * (E k : ℂ))

lemma Ex_add (E : ι → ℝ) (u v : ℂ) : Ex E (u + v) = Ex E u * Ex E v := by
  simp only [Ex, diagonal_mul_diagonal, add_mul, exp_add]

lemma Ex_eq_Dg (E : ι → ℝ) {β : ℝ} (hβ : β ≠ 0) (u : ℂ) :
    Ex E u = Dg (fun k => Real.exp (-β * E k)) (-u / β) := by
  unfold Ex Dg
  congr 1; funext k
  rw [Real.log_exp]
  congr 1
  have hb : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ
  push_cast
  field_simp

/-- `∏_j e^{s_j H} O_j e^{-s_j H}` (time-ordered product of evolved observables). -/
noncomputable def conjProd (E : ι → ℝ) : List (ℂ × Matrix ι ι ℂ) → Matrix ι ι ℂ
  | [] => 1
  | x :: l => Ex E x.1 * x.2 * Ex E (-x.1) * conjProd E l

/-- `e^{cH} ∏_j e^{s_j H} O_j e^{-s_j H}`, with neighbouring exponentials merged. -/
noncomputable def chainProd (E : ι → ℝ) : ℂ → List (ℂ × Matrix ι ι ℂ) → Matrix ι ι ℂ
  | c, [] => Ex E c
  | c, x :: l => Ex E (c + x.1) * x.2 * chainProd E (-x.1) l

/-- The merged exponents `a_j` with their observables. -/
def chainList : ℂ → List (ℂ × Matrix ι ι ℂ) → List (ℂ × Matrix ι ι ℂ)
  | _, [] => []
  | c, x :: l => (c + x.1, x.2) :: chainList (-x.1) l

/-- The trailing exponent `a_last`. -/
def chainLast : ℂ → List (ℂ × Matrix ι ι ℂ) → ℂ
  | c, [] => c
  | _, x :: l => chainLast (-x.1) l

lemma conj_eq_chain (E : ι → ℝ) : ∀ (l : List (ℂ × Matrix ι ι ℂ)) (c : ℂ),
    Ex E c * conjProd E l = chainProd E c l
  | [], c => by simp [conjProd, chainProd]
  | x :: l, c => by
    simp only [conjProd, chainProd]
    rw [← conj_eq_chain E l (-x.1), Ex_add]
    simp only [mul_assoc]

lemma chain_eq (E : ι → ℝ) : ∀ (l : List (ℂ × Matrix ι ι ℂ)) (c : ℂ),
    chainProd E c l = ((chainList c l).map fun x => Ex E x.1 * x.2).prod * Ex E (chainLast c l)
  | [], c => by simp [chainProd, chainList, chainLast]
  | x :: l, c => by
    simp only [chainProd, chainList, chainLast, List.map_cons, List.prod_cons]
    rw [chain_eq E l (-x.1)]
    simp only [mul_assoc]

lemma chain_sum : ∀ (l : List (ℂ × Matrix ι ι ℂ)) (c : ℂ),
    ((chainList c l).map Prod.fst).sum + chainLast c l = c
  | [], c => by simp [chainList, chainLast]
  | x :: l, c => by
    simp only [chainList, chainLast, List.map_cons, List.sum_cons]
    have := chain_sum l (-x.1)
    linear_combination this

lemma chain_snd : ∀ (l : List (ℂ × Matrix ι ι ℂ)) (c : ℂ),
    (chainList c l).map Prod.snd = l.map Prod.snd
  | [], _ => rfl
  | x :: l, c => by simp only [chainList, List.map_cons, chain_snd l (-x.1)]

lemma map_Ex_eq_lp (E : ι → ℝ) {β : ℝ} (hβ : β ≠ 0) (L : List (ℂ × Matrix ι ι ℂ)) :
    (L.map fun x => Ex E x.1 * x.2).prod =
      lp (fun k => Real.exp (-β * E k)) (L.map fun x => (-x.1 / β, x.2)) := by
  simp only [lp, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp [Ex_eq_Dg E hβ]

/-- **Hölder bound for a merged chain of exponentials.**  Write
`e^{cH} ∏ e^{s_j H}O_j e^{-s_j H} = e^{a₁H}O₁e^{a₂H}O₂ ⋯ O_n e^{a_last H}`.  If the
exponents (with `a_last + a₁` merged by cyclicity) satisfy `Re(-a/β) ≥ 0` and their total is
`-β`, then `|Tr(⋯)| ≤ Tr e^{-βH} ∏‖O_j‖`. -/
theorem holder_chain (E : ι → ℝ) {β : ℝ} (hβ : 0 < β) (c : ℂ) (x : ℂ × Matrix ι ι ℂ)
    (l : List (ℂ × Matrix ι ι ℂ))
    (hnn : 0 ≤ (-(chainLast c (x :: l) + (c + x.1)) / β).re ∧
      ∀ y ∈ chainList (-x.1) l, 0 ≤ (-y.1 / β).re)
    (hc : (-c / β).re = 1) :
    ‖trace (Ex E c * conjProd E (x :: l))‖ ≤
      (∑ k, Real.exp (-β * E k)) * nprod (x :: l) := by
  set p : ι → ℝ := fun k => Real.exp (-β * E k)
  have hp : ∀ k, 0 < p k := fun k => Real.exp_pos _
  set L := chainList (-x.1) l
  set a := chainLast c (x :: l)
  have hβ0 : β ≠ 0 := hβ.ne'
  -- cyclic rearrangement
  have htr : trace (Ex E c * conjProd E (x :: l)) =
      trace (lp p ((-(a + (c + x.1)) / β, x.2) :: L.map fun y => (-y.1 / β, y.2)) * 1) := by
    rw [conj_eq_chain, chain_eq, mul_one]
    simp only [chainList, List.map_cons, List.prod_cons]
    rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, ← Ex_add, Ex_eq_Dg E hβ0, map_Ex_eq_lp E hβ0]
    simp only [lp, List.map_cons, List.prod_cons, List.map_map, mul_assoc]
    rfl
  rw [htr]
  have hsum : (((-(a + (c + x.1)) / β, x.2) :: L.map fun y => (-y.1 / β, y.2)).map
      fun y => y.1.re).sum = 1 := by
    have hs := chain_sum (x :: l) c
    simp only [chainList, List.map_cons, List.sum_cons] at hs
    simp only [List.map_cons, List.sum_cons, List.map_map]
    have : ∀ M : List (ℂ × Matrix ι ι ℂ),
        (M.map ((fun y : ℂ × Matrix ι ι ℂ => y.1.re) ∘
          fun y : ℂ × Matrix ι ι ℂ => (-y.1 / (β : ℂ), y.2))).sum =
          (-(M.map Prod.fst).sum / (β : ℂ)).re := by
      intro M
      induction M with
      | nil => simp
      | cons y M ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
        rw [ih, neg_add, add_div, add_re]
    rw [this, ← add_re]
    have e : -(a + (c + x.1)) / (β : ℂ) + -(L.map Prod.fst).sum / β = -c / β := by
      rw [← add_div]; congr 1; linear_combination (-1 : ℂ) * hs
    rw [e, hc]
  have hnn' : ∀ y ∈ ((-(a + (c + x.1)) / β, x.2) :: L.map fun y => (-y.1 / β, y.2)), 0 ≤ y.1.re := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hnn.1
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact hnn.2 y' hy'
  have key := holder_list p hp _ hnn' hsum 1
  have hnp : nprod ((-(a + (c + x.1)) / β, x.2) :: L.map fun y => (-y.1 / β, y.2)) =
      nprod (x :: l) := by
    simp only [nprod, List.map_cons, List.map_map]
    congr 1
    have := congrArg (List.map fun O : Matrix ι ι ℂ => ‖O‖) (chain_snd l (-x.1))
    simpa [List.map_map, Function.comp_def] using this
  rw [hnp] at key
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  calc _ ≤ (∑ k, p k) * nprod (x :: l) * ‖(1 : Matrix ι ι ℂ)‖ := key
    _ ≤ (∑ k, p k) * nprod (x :: l) * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (Finset.sum_nonneg fun k _ => (hp k).le)
          (nprod_nonneg _))
    _ = _ := mul_one _

/-- Decreasing times `τ ≥ t₁ ≥ t₂ ≥ ⋯ ≥ 0`. -/
def Desc : ℝ → List (ℝ × Matrix ι ι ℂ) → Prop
  | _, [] => True
  | τ, x :: l => x.1 ≤ τ ∧ 0 ≤ x.1 ∧ Desc x.1 l

/-- Along decreasing times, each merged exponent after the first is `-ξ (t_{j-1} - t_j)`,
and the last is `-ξ t_n`. -/
lemma chain_form (ξ : ℂ) : ∀ (τ : ℝ) (l : List (ℝ × Matrix ι ι ℂ)), 0 ≤ τ → Desc τ l →
    (∀ y ∈ chainList (-(ξ * τ)) (l.map fun x => (ξ * x.1, x.2)),
      ∃ r : ℝ, 0 ≤ r ∧ y.1 = -(ξ * r)) ∧
    ∃ r : ℝ, 0 ≤ r ∧ chainLast (-(ξ * τ)) (l.map fun x => (ξ * x.1, x.2)) = -(ξ * r)
  | τ, [], hτ, _ => ⟨by simp [chainList], τ, hτ, by simp [chainLast]⟩
  | τ, x :: l, hτ, ⟨h1, h2, h3⟩ => by
    obtain ⟨ih1, ih2⟩ := chain_form ξ x.1 l h2 h3
    simp only [List.map_cons, chainList, chainLast]
    refine ⟨fun y hy => ?_, ih2⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨τ - x.1, by linarith, by push_cast; ring⟩
    · exact ih1 y hy

lemma re_neg_div_nonneg {ξ : ℂ} (hξ : 0 ≤ ξ.re) {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (-(-(ξ * r)) / β).re := by
  rw [neg_neg]
  have : (ξ * r / β).re = ξ.re * r / β := by
    rw [show (ξ * r / β : ℂ) = ξ * ((r / β : ℝ) : ℂ) by push_cast; ring, Complex.mul_re]
    simp; ring
  rw [this]; positivity

/-- **Lemma holder** (Eq. (C)) in Gibbs form.  For `Re z > 0` and
`1 ≥ t₁ ≥ ⋯ ≥ t_n ≥ 0`:
`|Tr(e^{-zH} ∏_j e^{z t_j H} O_j e^{-z t_j H})| ≤ 𝒵(Re z) ∏_j ‖O_j‖`.
Dividing by `|𝒵(z)|` gives the bound of the notes. -/
theorem holder_gibbs (E : ι → ℝ) {z : ℂ} (hz : 0 < z.re) (x : ℝ × Matrix ι ι ℂ)
    (l : List (ℝ × Matrix ι ι ℂ)) (hl : Desc 1 (x :: l)) :
    ‖trace (Ex E (-z) * conjProd E ((x :: l).map fun y => (z * y.1, y.2)))‖ ≤
      (∑ k, Real.exp (-z.re * E k)) * ((x :: l).map fun y => ‖y.2‖).prod := by
  have hform := chain_form z 1 (x :: l) zero_le_one hl
  simp only [ofReal_one, mul_one] at hform
  have hz' : 0 ≤ z.re := hz.le
  have h := holder_chain E hz (-z) (z * x.1, x.2) (l.map fun y => (z * y.1, y.2)) ?_ ?_
  · simpa [nprod, List.map_map, Function.comp_def] using h
  · obtain ⟨hf1, r, hr, hlast⟩ := hform
    refine ⟨?_, fun y hy => ?_⟩
    · -- merged first exponent: `-(z r) + (-z + z t₁) = -z (r + 1 - t₁)`
      have hx1 : x.1 ≤ 1 := hl.1
      have e : -(chainLast (-z) ((z * (x.1 : ℂ), x.2) :: l.map fun y => (z * y.1, y.2)) +
          (-z + z * x.1)) / (z.re : ℂ) = -(-(z * ((r + (1 - x.1) : ℝ) : ℂ))) / (z.re : ℂ) := by
        have : chainLast (-z) ((z * (x.1 : ℂ), x.2) :: l.map fun y => (z * y.1, y.2)) =
            -(z * r) := by simpa [List.map_cons] using hlast
        rw [this]; push_cast; ring
      rw [e]
      exact re_neg_div_nonneg hz' hz (by linarith)
    · obtain ⟨r, hr, hy'⟩ := hf1 y (by simp [List.map_cons, chainList]; exact Or.inr hy)
      rw [hy']; exact re_neg_div_nonneg hz' hz hr
  · rw [neg_neg]
    have : (z / (z.re : ℂ)).re = 1 := by
      rw [Complex.div_ofReal_re]; exact div_self hz.ne'
    exact this

/-- **Strip bound** used in Lemma oneSpacer.  The state is the fixed Gibbs state at `β₀`, the
evolutions are at complex times `ξ s_j`, with `0 ≤ Re ξ` and `Re ξ · s₁ ≤ β₀`, where
`s₁ ≥ ⋯ ≥ s_n ≥ 0`.  Then
`|Tr(e^{-β₀H} ∏_j e^{ξ s_j H} O_j e^{-ξ s_j H})| ≤ 𝒵(β₀) ∏_j ‖O_j‖`, i.e. `|ω_{β₀}(⋯)| ≤ ∏‖O_j‖`. -/
theorem holder_strip (E : ι → ℝ) {β₀ : ℝ} (hβ₀ : 0 < β₀) {ξ : ℂ} (hξ : 0 ≤ ξ.re)
    (x : ℝ × Matrix ι ι ℂ) (l : List (ℝ × Matrix ι ι ℂ)) (hl : Desc x.1 l) (hx0 : 0 ≤ x.1)
    (hx : ξ.re * x.1 ≤ β₀) :
    ‖trace (Ex E (-(β₀ : ℂ)) * conjProd E ((x :: l).map fun y => (ξ * y.1, y.2)))‖ ≤
      (∑ k, Real.exp (-β₀ * E k)) * ((x :: l).map fun y => ‖y.2‖).prod := by
  have hform := chain_form ξ x.1 l hx0 hl
  have h := holder_chain E hβ₀ (-(β₀ : ℂ)) (ξ * x.1, x.2) (l.map fun y => (ξ * y.1, y.2)) ?_ ?_
  · simpa [nprod, List.map_map, Function.comp_def] using h
  · obtain ⟨hf1, r, hr, hlast⟩ := hform
    refine ⟨?_, fun y hy => ?_⟩
    · have : chainLast (-(β₀ : ℂ)) ((ξ * (x.1 : ℂ), x.2) :: l.map fun y => (ξ * y.1, y.2)) =
          -(ξ * r) := by simpa [List.map_cons, chainLast] using hlast
      rw [this]
      have e : (-(-(ξ * (r : ℂ)) + (-(β₀ : ℂ) + ξ * x.1)) / (β₀ : ℂ)).re =
          1 + ξ.re * r / β₀ - ξ.re * x.1 / β₀ := by
        rw [show (-(-(ξ * (r : ℂ)) + (-(β₀ : ℂ) + ξ * x.1)) / (β₀ : ℂ)) =
          1 + ξ * ((r / β₀ : ℝ) : ℂ) - ξ * ((x.1 / β₀ : ℝ) : ℂ) by
            have hb : (β₀ : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ₀.ne'
            push_cast; field_simp; ring]
        simp only [add_re, sub_re, one_re, Complex.mul_re, ofReal_re, ofReal_im, mul_zero,
          sub_zero]
        ring
      rw [e]
      have h1 : ξ.re * x.1 / β₀ ≤ 1 := by rw [div_le_one hβ₀]; exact hx
      have h2 : 0 ≤ ξ.re * r / β₀ := by positivity
      linarith
    · obtain ⟨r, hr, hy'⟩ := hf1 y hy
      rw [hy']; exact re_neg_div_nonneg hξ hβ₀ hr
  · rw [neg_neg, Complex.div_ofReal_re, ofReal_re]; exact div_self hβ₀.ne'

end Analytic.Holder
