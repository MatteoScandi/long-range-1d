/-
# Lemma `lemma:oneSpacer`: `d_{L,M}(β₀) → 0` as `M → ∞`

The proof in the notes has four analytic ingredients.  Each is certified here.

1. `three_lines_gauss`: Hadamard's three-lines theorem on the strip `0 ≤ Re ξ ≤ λ`, applied
   to the Gaussian-damped function `e^{(ξ-1)²} F(ξ)`.  This is Eqs. (345)–(346).
2. `imag_line_bound`: on the imaginary line, the coefficient `C̃_i(iy)` is a covariance.  The
   Lieb–Robinson localisation (hypothesis (ii) of the theorem) and clustering of correlations
   (hypothesis (i)) give `|C̃_i(iy)| ≤ 2nθ + Δ`.  This is stated in an abstract normed algebra
   with a contractive functional `ω` and two commuting localised subalgebras.
3. Series estimates (`pow_sub_pow_le`, `series_split`, `series_loc`).  These give the
   localisation error (Eq. (335)) and the simplex split (`t₁ ≤ 1/λ` versus `t₁ > 1/λ`).
4. `oneSpacer_limit`: the order of the choices `ℓ → λ → Y → r → M` that closes the proof.

Ingredients 1–3 combine into the "master inequality" for `d_{L,M}(β₀)`.  The term-by-term
assembly (`term_bound`, `master_bound`) is stated for abstract word data.  Its interface is the
pointwise bounds `|C_i| ≤ 2` (from Lemma holder), the three-lines bound above, and the simplex
volumes `λ^{-n}/n!`.
-/
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Complex Filter Topology Finset

namespace Analytic.OneSpacer

open Complex.HadamardThreeLines in
/-- **Three lines with a Gaussian factor** (Eqs. (345)–(346)).
Let `F` be holomorphic on the strip `0 < Re ξ < λ` and continuous up to its boundary, with
`|F| ≤ 2` on the closed strip and `|F(iy)| ≤ ε` for `|y| ≤ Y`.  Then
`|F(1)| ≤ B₀^{1-1/λ} B_λ^{1/λ}`, where `B₀ = max(2e^{1-Y²}, eε)` and `B_λ = 2e^{(λ-1)²}`. -/
theorem three_lines_gauss {F : ℂ → ℂ} {lam : ℝ} (hlam : 1 < lam)
    (hd : DiffContOnCl ℂ F (verticalStrip 0 lam))
    (hb : ∀ ξ ∈ verticalClosedStrip 0 lam, ‖F ξ‖ ≤ 2) {Y ε : ℝ} (hY : 0 ≤ Y)
    (h0 : ∀ y : ℝ, |y| ≤ Y → ‖F (y * I)‖ ≤ ε) :
    ‖F 1‖ ≤ (max (2 * Real.exp (1 - Y ^ 2)) (Real.exp 1 * ε)) ^ (1 - 1 / lam) *
      (2 * Real.exp ((lam - 1) ^ 2)) ^ (1 / lam) := by
  set f : ℂ → ℂ := fun ξ => exp ((ξ - 1) ^ 2) * F ξ
  have hlam0 : 0 < lam := by linarith
  have hnormg : ∀ ξ : ℂ, ‖exp ((ξ - 1) ^ 2)‖ = Real.exp ((ξ.re - 1) ^ 2 - ξ.im ^ 2) := by
    intro ξ; rw [norm_exp]; congr 1; simp [sq]
  have hg : Differentiable ℂ fun ξ : ℂ => exp ((ξ - 1) ^ 2) :=
    ((differentiable_id.sub_const 1).pow 2).cexp
  have hfd : DiffContOnCl ℂ f (verticalStrip 0 lam) :=
    ⟨hg.differentiableOn.mul hd.differentiableOn, hg.continuous.continuousOn.mul hd.continuousOn⟩
  have hfB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 lam) := by
    refine ⟨Real.exp (lam ^ 2) * 2, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have hξ' : ξ.re ∈ Set.Icc (0 : ℝ) lam := hξ
    simp only [Function.comp_apply, f, norm_mul, hnormg]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) (hb ξ hξ) (norm_nonneg _) (Real.exp_pos _).le
    nlinarith [hξ'.1, hξ'.2, sq_nonneg ξ.im]
  have hmem : (1 : ℂ) ∈ verticalClosedStrip 0 lam := by
    show (1 : ℂ).re ∈ Set.Icc (0 : ℝ) lam
    simp only [one_re]; exact ⟨zero_le_one, hlam.le⟩
  have ha : ∀ ξ ∈ re ⁻¹' {(0 : ℝ)},
      ‖f ξ‖ ≤ max (2 * Real.exp (1 - Y ^ 2)) (Real.exp 1 * ε) := by
    intro ξ hξ
    have hξ0 : ξ.re = 0 := hξ
    have hξeq : ξ = (ξ.im : ℂ) * I := by
      apply Complex.ext <;> simp [hξ0]
    have hmemξ : ξ ∈ verticalClosedStrip 0 lam := by
      show ξ.re ∈ Set.Icc (0 : ℝ) lam
      rw [hξ0]; exact ⟨le_rfl, hlam0.le⟩
    simp only [f, norm_mul, hnormg, hξ0]
    by_cases hy : |ξ.im| ≤ Y
    · refine le_max_of_le_right ?_
      have hF := h0 ξ.im hy
      rw [← hξeq] at hF
      refine mul_le_mul (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ξ.im])) hF (norm_nonneg _)
        (Real.exp_pos _).le
    · refine le_max_of_le_left ?_
      push_neg at hy
      have hY2 : Y ^ 2 ≤ ξ.im ^ 2 := by
        nlinarith [sq_abs ξ.im, abs_nonneg ξ.im]
      rw [mul_comm]
      refine mul_le_mul (hb ξ hmemξ) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
        (by norm_num)
  have hb' : ∀ ξ ∈ re ⁻¹' {lam}, ‖f ξ‖ ≤ 2 * Real.exp ((lam - 1) ^ 2) := by
    intro ξ hξ
    have hξl : ξ.re = lam := hξ
    have hmemξ : ξ ∈ verticalClosedStrip 0 lam := by
      show ξ.re ∈ Set.Icc (0 : ℝ) lam
      rw [hξl]; exact ⟨hlam0.le, le_rfl⟩
    simp only [f, norm_mul, hnormg, hξl]
    rw [mul_comm]
    exact mul_le_mul (hb ξ hmemξ) (Real.exp_le_exp.2 (by nlinarith [sq_nonneg ξ.im]))
      (Real.exp_pos _).le (by norm_num)
  have key := norm_le_interp_of_mem_verticalClosedStrip' hlam0 hmem hfd hfB ha hb'
  have hf1 : f 1 = F 1 := by simp [f]
  rw [hf1] at key
  simpa using key

/-! ### The imaginary line: localisation and clustering -/

section ImagLine

variable {𝔄 : Type*} [NormedRing 𝔄] [NormOneClass 𝔄]

lemma norm_list_prod_le_one (l : List 𝔄) (h : ∀ a ∈ l, ‖a‖ ≤ 1) : ‖l.prod‖ ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    calc ‖a * l.prod‖ ≤ ‖a‖ * ‖l.prod‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (h a List.mem_cons_self)
          (ih fun b hb => h b (List.mem_cons_of_mem _ hb)) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _

/-- Replacing each factor by its localised version: `‖∏G - ∏G'‖ ≤ nθ`. -/
lemma prod_sub_prod_le {α : Type*} (G G' : α → 𝔄) (θ : ℝ) :
    ∀ l : List α, (∀ x ∈ l, ‖G x‖ ≤ 1) → (∀ x ∈ l, ‖G' x‖ ≤ 1) →
      (∀ x ∈ l, ‖G x - G' x‖ ≤ θ) →
      ‖(l.map G).prod - (l.map G').prod‖ ≤ l.length * θ
  | [], _, _, _ => by simp
  | x :: l, h1, h2, h3 => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have ih := prod_sub_prod_le G G' θ l (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => h2 y (List.mem_cons_of_mem _ hy)) (fun y hy => h3 y (List.mem_cons_of_mem _ hy))
    have hP : ‖(l.map G).prod‖ ≤ 1 := norm_list_prod_le_one _ fun a ha => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact h1 y (List.mem_cons_of_mem _ hy)
    have e : G x * (l.map G).prod - G' x * (l.map G').prod =
        (G x - G' x) * (l.map G).prod + G' x * ((l.map G).prod - (l.map G').prod) := by
      noncomm_ring
    rw [e]
    calc ‖(G x - G' x) * (l.map G).prod + G' x * ((l.map G).prod - (l.map G').prod)‖
        ≤ ‖G x - G' x‖ * ‖(l.map G).prod‖ + ‖G' x‖ * ‖(l.map G).prod - (l.map G').prod‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ θ * 1 + 1 * (l.length * θ) :=
          add_le_add (mul_le_mul (h3 x List.mem_cons_self) hP (norm_nonneg _)
              ((norm_nonneg _).trans (h3 x List.mem_cons_self)))
            (mul_le_mul (h2 x List.mem_cons_self) ih (norm_nonneg _) zero_le_one)
      _ = ((l.length + 1 : ℕ) : ℝ) * θ := by push_cast; ring

/-- An interleaved product of mutually commuting left and right factors splits. -/
lemma prod_split {α : Type*} (tag : α → Bool) (G : α → 𝔄) :
    ∀ l : List α, (∀ x ∈ l, ∀ y ∈ l, tag x = true → tag y = false → Commute (G x) (G y)) →
      (l.map G).prod = ((l.filter tag).map G).prod * ((l.filter fun x => !tag x).map G).prod
  | [], _ => by simp
  | x :: l, h => by
    have ih := prod_split tag G l fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)
    cases hx : tag x
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hx, Bool.not_false,
        if_true, Bool.false_eq_true, if_false]
      rw [ih, ← mul_assoc, ← mul_assoc]
      congr 1
      refine (Commute.list_prod_left _ _ fun a ha => ?_).eq.symm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      have hy' := List.mem_filter.1 hy
      exact h y (List.mem_cons_of_mem _ hy'.1) x List.mem_cons_self hy'.2 hx
    · simp only [List.map_cons, List.prod_cons, List.filter_cons, hx, Bool.not_true,
        if_true, Bool.false_eq_true, if_false]
      rw [ih, mul_assoc]

/-- **The coefficient on the imaginary line** (the bound before Eq. (345)).
Each factor `G x` (time-evolved, `‖G x‖ ≤ 1`) is replaced by its conditional expectation
`G' x` on a ball of radius `r`, with error `θ`.  This is the Lieb–Robinson input (ii).  The
localised factors lie in a left algebra `𝔄L` or a right algebra `𝔄R`, which commute.
Clustering (input (i)) bounds the covariance between them by `Δ`.  Then
`|ω(∏G) - ω(∏_← G) ω(∏_→ G)| ≤ 2nθ + Δ`. -/
theorem imag_line_bound (ω : 𝔄 →+ ℂ) (hω : ∀ a, ‖ω a‖ ≤ ‖a‖) {α : Type*} (tag : α → Bool)
    (G G' : α → 𝔄) (θ Δ : ℝ) (𝔄L 𝔄R : Submonoid 𝔄) (l : List α)
    (hG : ∀ x ∈ l, ‖G x‖ ≤ 1) (hG' : ∀ x ∈ l, ‖G' x‖ ≤ 1) (hθ : ∀ x ∈ l, ‖G x - G' x‖ ≤ θ)
    (hL : ∀ x ∈ l, tag x = true → G' x ∈ 𝔄L) (hR : ∀ x ∈ l, tag x = false → G' x ∈ 𝔄R)
    (hcomm : ∀ X ∈ 𝔄L, ∀ Y ∈ 𝔄R, Commute X Y) (hΔ0 : 0 ≤ Δ)
    (hclust : ∀ X ∈ 𝔄L, ∀ Y ∈ 𝔄R, ‖ω (X * Y) - ω X * ω Y‖ ≤ Δ * ‖X‖ * ‖Y‖) :
    ‖ω (l.map G).prod - ω ((l.filter tag).map G).prod *
        ω ((l.filter fun x => !tag x).map G).prod‖ ≤ 2 * l.length * θ + Δ := by
  set lL := l.filter tag
  set lR := l.filter fun x => !tag x
  have hsubL : ∀ x ∈ lL, x ∈ l ∧ tag x = true := fun x hx => by
    simpa [lL] using List.mem_filter.1 hx
  have hsubR : ∀ x ∈ lR, x ∈ l ∧ tag x = false := fun x hx => by
    simpa [lR] using List.mem_filter.1 hx
  set XL := (lL.map G').prod
  set XR := (lR.map G').prod
  set AL := (lL.map G).prod
  set AR := (lR.map G).prod
  have hXL : XL ∈ 𝔄L := Submonoid.list_prod_mem _ fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact hL y (hsubL y hy).1 (hsubL y hy).2
  have hXR : XR ∈ 𝔄R := Submonoid.list_prod_mem _ fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact hR y (hsubR y hy).1 (hsubR y hy).2
  have hsplit : (l.map G').prod = XL * XR :=
    prod_split tag G' l fun x hx y hy htx hty => hcomm _ (hL x hx htx) _ (hR y hy hty)
  have hn : (lL.length : ℝ) + lR.length = l.length := by
    have := List.length_eq_length_filter_add (l := l) tag
    simp only [lL, lR]; exact_mod_cast this.symm
  have e1 : ‖ω (l.map G).prod - ω (XL * XR)‖ ≤ l.length * θ := by
    rw [← hsplit, ← map_sub]
    exact (hω _).trans (prod_sub_prod_le G G' θ l hG hG' hθ)
  have eL : ‖ω AL - ω XL‖ ≤ lL.length * θ := by
    rw [← map_sub]
    exact (hω _).trans (prod_sub_prod_le G G' θ lL (fun x hx => hG x (hsubL x hx).1)
      (fun x hx => hG' x (hsubL x hx).1) (fun x hx => hθ x (hsubL x hx).1))
  have eR : ‖ω AR - ω XR‖ ≤ lR.length * θ := by
    rw [← map_sub]
    exact (hω _).trans (prod_sub_prod_le G G' θ lR (fun x hx => hG x (hsubR x hx).1)
      (fun x hx => hG' x (hsubR x hx).1) (fun x hx => hθ x (hsubR x hx).1))
  have nAR : ‖ω AR‖ ≤ 1 := (hω _).trans (norm_list_prod_le_one _ fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact hG y (hsubR y hy).1)
  have nXL : ‖ω XL‖ ≤ 1 := (hω _).trans (norm_list_prod_le_one _ fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact hG' y (hsubL y hy).1)
  have nXL' : ‖XL‖ ≤ 1 := norm_list_prod_le_one _ fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact hG' y (hsubL y hy).1
  have nXR' : ‖XR‖ ≤ 1 := norm_list_prod_le_one _ fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha; exact hG' y (hsubR y hy).1
  have e2 : ‖ω (XL * XR) - ω XL * ω XR‖ ≤ Δ := by
    have h := hclust XL hXL XR hXR
    calc ‖ω (XL * XR) - ω XL * ω XR‖ ≤ Δ * ‖XL‖ * ‖XR‖ := h
      _ ≤ Δ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left nXL' hΔ0) nXR' (norm_nonneg _)
          (by positivity)
      _ = Δ := by ring
  have e3 : ‖ω XL * ω XR - ω AL * ω AR‖ ≤ (lL.length + lR.length) * θ := by
    have e : ω XL * ω XR - ω AL * ω AR = ω XL * (ω XR - ω AR) + (ω XL - ω AL) * ω AR := by ring
    rw [e]
    calc ‖ω XL * (ω XR - ω AR) + (ω XL - ω AL) * ω AR‖
        ≤ ‖ω XL‖ * ‖ω XR - ω AR‖ + ‖ω XL - ω AL‖ * ‖ω AR‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ 1 * (lR.length * θ) + lL.length * θ * 1 := by
          refine add_le_add (mul_le_mul nXL (by rw [norm_sub_rev]; exact eR) (norm_nonneg _)
            zero_le_one) (mul_le_mul (by rw [norm_sub_rev]; exact eL) nAR (norm_nonneg _)
            ((norm_nonneg _).trans eL))
      _ = (lL.length + lR.length) * θ := by ring
  calc ‖ω (l.map G).prod - ω AL * ω AR‖
      = ‖(ω (l.map G).prod - ω (XL * XR)) + (ω (XL * XR) - ω XL * ω XR) +
          (ω XL * ω XR - ω AL * ω AR)‖ := by ring_nf
    _ ≤ ‖ω (l.map G).prod - ω (XL * XR)‖ + ‖ω (XL * XR) - ω XL * ω XR‖ +
          ‖ω XL * ω XR - ω AL * ω AR‖ := norm_add₃_le
    _ ≤ l.length * θ + Δ + (lL.length + lR.length) * θ := add_le_add (add_le_add e1 e2) e3
    _ = 2 * l.length * θ + Δ := by rw [hn]; ring

end ImagLine

/-! ### Series estimates and the master inequality -/

lemma hasSum_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / n.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- **Term bound.**  The `n`-th term of `d_{L,M}(β₀)` (Eq. (defectCdef)) is
`βⁿ ∑_w c_w ∫_{simplex} |C_w|`.  Split the simplex into `t₁ ≤ 1/λ` (integral `J₁`) and
`t₁ > 1/λ` (integral `J₂`).  The inputs are:
* `|C_w| ≤ 2` everywhere (Lemma holder), so `J₁ + J₂ ≤ 2/n!` and `J₂ ≤ 2(1-λ^{-n})/n!`;
* `|C_w| ≤ n K` for localised words on `t₁ ≤ 1/λ` (three lines), so `J₁ ≤ nK λ^{-n}/n!`;
* `∑_w c_w ≤ C₁ⁿ`, and the non-localised words weigh at most `C₁ⁿ - (C₁-C₂)ⁿ` (Eq. (333)).

The volume of `{1 ≥ t₁ ≥ ⋯ ≥ tₙ ≥ 0, t₁ ≤ s}` is `sⁿ/n!`. -/
theorem term_bound {ι : Type*} (W : Finset ι) (c J₁ J₂ : ι → ℝ) (loc : ι → Prop)
    [DecidablePred loc] (n : ℕ) {β C₁ C₂ K lam : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (hlam : 1 ≤ lam)
    (hc : ∀ w, 0 ≤ c w) (hJ₁ : ∀ w, 0 ≤ J₁ w) (hJ₂ : ∀ w, 0 ≤ J₂ w)
    (hall : ∀ w, J₁ w + J₂ w ≤ 2 / n.factorial)
    (hJ₂le : ∀ w, J₂ w ≤ 2 * (1 - (1 / lam) ^ n) / n.factorial)
    (hloc : ∀ w, loc w → J₁ w ≤ (1 / lam) ^ n * (n * K) / n.factorial)
    (hsum : ∑ w ∈ W, c w ≤ C₁ ^ n)
    (hnl : ∑ w ∈ W.filter (fun w => ¬ loc w), c w ≤ C₁ ^ n - (C₁ - C₂) ^ n)
    (hC₁ : 0 ≤ C₁) :
    β ^ n * ∑ w ∈ W, c w * (J₁ w + J₂ w) ≤
      β ^ n / n.factorial * (K * (2 * C₁) ^ n + 2 * (C₁ ^ n - (C₁ - C₂) ^ n) +
        2 * C₁ ^ n * (1 - (1 / lam) ^ n)) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hl1 : (1 / lam) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by
    rw [div_le_one (by linarith)]; exact hlam)
  have hl0 : 0 ≤ (1 / lam) ^ n := by positivity
  have hn2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [← sum_filter_add_sum_filter_not W loc]
  have hlocsum : ∑ w ∈ W.filter loc, c w ≤ C₁ ^ n :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun w _ _ => hc w) hsum
  have h1 : ∑ w ∈ W.filter loc, c w * (J₁ w + J₂ w) ≤
      (∑ w ∈ W.filter loc, c w) * ((n * K) / n.factorial + 2 * (1 - (1 / lam) ^ n) / n.factorial) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hc w)
    refine add_le_add ((hloc w (mem_filter.1 hw).2).trans ?_) (hJ₂le w)
    rw [div_le_div_iff_of_pos_right hf]
    calc (1 / lam) ^ n * (n * K) ≤ 1 * (n * K) :=
          mul_le_mul_of_nonneg_right hl1 (by positivity)
      _ = n * K := one_mul _
  have h2 : ∑ w ∈ W.filter (fun w => ¬ loc w), c w * (J₁ w + J₂ w) ≤
      (∑ w ∈ W.filter (fun w => ¬ loc w), c w) * (2 / n.factorial) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hall w) (hc w)
  have hA : 0 ≤ (n * K) / n.factorial + 2 * (1 - (1 / lam) ^ n) / n.factorial := by
    have : 0 ≤ 1 - (1 / lam) ^ n := by linarith
    positivity
  have h1' := h1.trans (mul_le_mul_of_nonneg_right hlocsum hA)
  have h2' := h2.trans (mul_le_mul_of_nonneg_right hnl (by positivity))
  have hβn : 0 ≤ β ^ n := pow_nonneg hβ n
  calc β ^ n * (∑ w ∈ W.filter loc, c w * (J₁ w + J₂ w) +
        ∑ w ∈ W.filter (fun w => ¬ loc w), c w * (J₁ w + J₂ w))
      ≤ β ^ n * (C₁ ^ n * ((n * K) / n.factorial + 2 * (1 - (1 / lam) ^ n) / n.factorial) +
          (C₁ ^ n - (C₁ - C₂) ^ n) * (2 / n.factorial)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1' h2') hβn
    _ ≤ β ^ n / n.factorial * (K * (2 * C₁) ^ n + 2 * (C₁ ^ n - (C₁ - C₂) ^ n) +
          2 * C₁ ^ n * (1 - (1 / lam) ^ n)) := by
        have hnK : C₁ ^ n * (n * K) ≤ K * (2 * C₁) ^ n := by
          rw [mul_pow]
          have := mul_le_mul_of_nonneg_left hn2 (mul_nonneg hK (pow_nonneg hC₁ n))
          nlinarith
        have hfi : 0 < (n.factorial : ℝ)⁻¹ := inv_pos.2 hf
        have e : β ^ n * (C₁ ^ n * ((n * K) / n.factorial + 2 * (1 - (1 / lam) ^ n) / n.factorial) +
            (C₁ ^ n - (C₁ - C₂) ^ n) * (2 / n.factorial)) =
            β ^ n * (n.factorial : ℝ)⁻¹ * (C₁ ^ n * (n * K) + 2 * (C₁ ^ n - (C₁ - C₂) ^ n) +
              2 * C₁ ^ n * (1 - (1 / lam) ^ n)) := by
          field_simp; ring
        rw [e, div_eq_mul_inv (β ^ n)]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hβn hfi.le)

/-- **Master inequality** for `d_{L,M}(β₀)`: summing the term bounds over `n`. -/
theorem master_bound (u : ℕ → ℝ) (hu0 : ∀ n, 0 ≤ u n) {β C₁ C₂ K lam : ℝ} (hβ : 0 ≤ β)
    (hC₂ : 0 ≤ C₂) (hC₂₁ : C₂ ≤ C₁) (hK : 0 ≤ K) (hlam : 1 ≤ lam)
    (hu : ∀ n, u n ≤ β ^ n / n.factorial * (K * (2 * C₁) ^ n + 2 * (C₁ ^ n - (C₁ - C₂) ^ n) +
        2 * C₁ ^ n * (1 - (1 / lam) ^ n))) :
    Summable u ∧ ∑' n, u n ≤ K * Real.exp (2 * β * C₁) +
      2 * (Real.exp (β * C₁) - Real.exp (β * (C₁ - C₂))) +
      2 * (Real.exp (β * C₁) - Real.exp (β * C₁ / lam)) := by
  have hb : HasSum (fun n : ℕ => β ^ n / n.factorial * (K * (2 * C₁) ^ n +
      2 * (C₁ ^ n - (C₁ - C₂) ^ n) + 2 * C₁ ^ n * (1 - (1 / lam) ^ n)))
      (K * Real.exp (2 * β * C₁) + 2 * (Real.exp (β * C₁) - Real.exp (β * (C₁ - C₂))) +
        2 * (Real.exp (β * C₁) - Real.exp (β * C₁ / lam))) := by
    have e1 := (hasSum_exp (2 * β * C₁)).mul_left K
    have e2 := ((hasSum_exp (β * C₁)).sub (hasSum_exp (β * (C₁ - C₂)))).mul_left 2
    have e3 := ((hasSum_exp (β * C₁)).sub (hasSum_exp (β * C₁ / lam))).mul_left 2
    convert (e1.add e2).add e3 using 1
    funext n
    simp only [mul_pow, div_pow]
    ring
  have hs : Summable u := hb.summable.of_nonneg_of_le hu0 hu
  exact ⟨hs, (hs.tsum_le_tsum hu hb.summable).trans_eq hb.tsum_eq⟩

/-- **Lemma oneSpacer** (`d_{L,M}(β₀) → 0`), from the master inequality.  The choices are
made in the order of the notes: `ℓ`, then `λ`, then `Y`, then `r`, then `M`. -/
theorem oneSpacer_limit (d : ℕ → ℝ) (hd0 : ∀ M, 0 ≤ d M) (β C₁ : ℝ) (C₂ : ℕ → ℝ)
    (θ : ℕ → ℕ → ℝ) (Δ : ℕ → ℝ) (hC₂ : Tendsto C₂ atTop (𝓝 0))
    (hθ : ∀ Y, Tendsto (θ Y) atTop (𝓝 0)) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hθ0 : ∀ Y r, 0 ≤ θ Y r) (hΔ0 : ∀ n, 0 ≤ Δ n)
    (hmaster : ∀ M ℓ r Y : ℕ, ∀ lam : ℝ, 1 < lam → 2 * (ℓ + r) ≤ M →
      d M ≤ (max (2 * Real.exp (1 - (Y : ℝ) ^ 2))
              (Real.exp 1 * (2 * θ Y r + Δ (M - 2 * (ℓ + r))))) ^ (1 - 1 / lam) *
            (2 * Real.exp ((lam - 1) ^ 2)) ^ (1 / lam) * Real.exp (2 * β * C₁) +
          2 * (Real.exp (β * C₁) - Real.exp (β * (C₁ - C₂ ℓ))) +
          2 * (Real.exp (β * C₁) - Real.exp (β * C₁ / lam))) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choice of `ℓ`
  have hℓ : Tendsto (fun ℓ => 2 * (Real.exp (β * C₁) - Real.exp (β * (C₁ - C₂ ℓ)))) atTop
      (𝓝 (2 * (Real.exp (β * C₁) - Real.exp (β * (C₁ - 0))))) :=
    ((((hC₂.const_sub C₁).const_mul β).rexp).const_sub _).const_mul 2
  simp only [sub_zero, sub_self, mul_zero] at hℓ
  obtain ⟨ℓ, hℓ'⟩ := (hℓ.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  -- choice of `λ`
  have hk : Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1)) atTop (𝓝 1) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using this.const_add 1
  have hlm : Tendsto (fun k : ℕ => 2 * (Real.exp (β * C₁) -
      Real.exp (β * C₁ / (1 + 1 / ((k : ℝ) + 1))))) atTop
      (𝓝 (2 * (Real.exp (β * C₁) - Real.exp (β * C₁ / 1)))) :=
    (((tendsto_const_nhds.div hk one_ne_zero).rexp).const_sub _).const_mul 2
  simp only [div_one, sub_self, mul_zero] at hlm
  obtain ⟨k, hk'⟩ := (hlm.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  set lam : ℝ := 1 + 1 / ((k : ℝ) + 1) with hlamdef
  have hlam : 1 < lam := by rw [hlamdef]; have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                            linarith
  set κ := 1 - 1 / lam
  have hκ : 0 < κ := by
    have : 1 / lam < 1 := by rw [div_lt_one (by linarith)]; exact hlam
    show 0 < 1 - 1 / lam; linarith
  set Bl := (2 * Real.exp ((lam - 1) ^ 2)) ^ (1 / lam) * Real.exp (2 * β * C₁)
  have hBl : 0 ≤ Bl := by positivity
  -- choice of `η`: `B ≤ η ⇒ B^κ Bl < ε/3`
  have hcont : Tendsto (fun B : ℝ => B ^ κ * Bl) (𝓝 0) (𝓝 (0 ^ κ * Bl)) :=
    ((Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto).mul_const Bl
  rw [Real.zero_rpow hκ.ne', zero_mul] at hcont
  obtain ⟨η, hη, hηε⟩ := Metric.mem_nhds_iff.1 (hcont (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
  -- choice of `Y`
  have hY : Tendsto (fun Y : ℕ => 2 * Real.exp (1 - (Y : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun Y : ℕ => (Y : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun Y : ℕ => 1 - (Y : ℝ) ^ 2) atTop atBot := by
      have := tendsto_atBot_add_const_left atTop 1 (tendsto_neg_atTop_atBot.comp h0)
      simpa [sub_eq_add_neg, Function.comp_def] using this
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  obtain ⟨Y, hY'⟩ := (hY.eventually (gt_mem_nhds hη)).exists
  -- choice of `r`
  have hr : Tendsto (fun r => Real.exp 1 * (2 * θ Y r)) atTop (𝓝 0) := by
    simpa using ((hθ Y).const_mul 2).const_mul (Real.exp 1)
  obtain ⟨r, hr'⟩ := (hr.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2))).exists
  -- choice of `M`
  have hM : Tendsto (fun M => Real.exp 1 * Δ (M - 2 * (ℓ + r))) atTop (𝓝 0) := by
    simpa using (hΔ.comp (tendsto_sub_atTop_nat (2 * (ℓ + r)))).const_mul (Real.exp 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hM.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < η / 2)))
  refine ⟨max N (2 * (ℓ + r)), fun M hM' => ?_⟩
  have hMN : N ≤ M := le_of_max_le_left hM'
  have hMl : 2 * (ℓ + r) ≤ M := le_of_max_le_right hM'
  set B₀ := max (2 * Real.exp (1 - (Y : ℝ) ^ 2)) (Real.exp 1 * (2 * θ Y r + Δ (M - 2 * (ℓ + r))))
  have hB₀ : 0 ≤ B₀ := le_max_of_le_left (by positivity)
  have hB₀η : B₀ < η := by
    refine max_lt hY' ?_
    have := hN M hMN
    rw [mul_add]; linarith
  have h3 : B₀ ^ κ * Bl < ε / 3 := by
    have := hηε (show B₀ ∈ Metric.ball 0 η by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hB₀]; exact hB₀η)
    exact this
  have hm := hmaster M ℓ r Y lam hlam hMl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd0 M)]
  have : d M ≤ B₀ ^ κ * Bl + 2 * (Real.exp (β * C₁) - Real.exp (β * (C₁ - C₂ ℓ))) +
      2 * (Real.exp (β * C₁) - Real.exp (β * C₁ / lam)) := by
    refine hm.trans (le_of_eq ?_); simp only [Bl, κ]; ring
  linarith

end Analytic.OneSpacer
