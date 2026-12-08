import Thm1.Operator

/-!
# Theorem 5 (corrected), main statements

Setting: `A` a complete normed `ℂ`-algebra with a quasi-local structure `𝔄`;
`Λ ⊂ ℤ` finite; `h x y ∈ 𝔄.L {x,y}`, `‖h x y‖ ≤ M`;
`H = ∑_{x<y ∈ Λ} F(y-x) h_{xy}` with `F(r) ≤ p^{r-1}`, `p = e^{-ξ} < 1`.

Constants: `σ = 1/(1-p)`, `q = 2σ` (the paper's `q_ξ`),
`c = qσ = q²/2`, and `B = Bfun c p` the entire solution of
`B' = c B(z) B(pz)²`, `B(0)=1`.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm1

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The majorant `Φ_S(x) = e^{σ(|S|-1)x} B(x e^{σx})^{2|S|}`. -/
def Φ (p : ℝ≥0) (s : ℕ) (x : ℝ≥0) : ℝ≥0 :=
  (Real.exp (σ p * (s - 1 : ℕ) * x)).toNNReal *
    Bfun (cc p) p (x * (Real.exp (σ p * x)).toNNReal) ^ (2 * s)

lemma T_egf_le_Φ {p : ℝ≥0} (hp : p < 1) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (S : Finset ℤ) (hS : S.Nonempty) (x : ℝ≥0) :
    ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ (fun r => (F r : ℝ≥0∞)) n S ≤
      (Φ p S.card x : ℝ≥0∞) := by
  have hF' : ∀ r, 1 ≤ r → (F r : ℝ≥0∞) ≤ (p : ℝ≥0∞) ^ (r - 1) := fun r hr => by
    exact_mod_cast hF r hr
  refine (T_egf_le hp Λ _ hF' S hS x).trans (le_of_eq ?_)
  have hy : (x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (σ p * x)) =
      ((x * (Real.exp (σ p * x)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_mul]; rfl
  rw [hy, Bsum_coe hp, Φ, ← pow_mul, ENNReal.coe_mul, ENNReal.coe_pow]
  rfl

/-- Norm of the `n`-th term of the series. -/
lemma term_enorm_le (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (n : ℕ) :
    ‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad (ham Λ F h) ^ n) Q)‖ₑ ≤
      (‖Q‖₊ : ℝ≥0∞) * (((n ! : ℕ) : ℝ≥0∞)⁻¹ * ((2 * M * ‖z‖₊ : ℝ≥0) : ℝ≥0∞) ^ n *
        T Λ (fun r => (F r : ℝ≥0∞)) n S) := by
  rw [enorm_smul]
  have hc : ‖(n ! : ℂ)⁻¹ * (Complex.I * z) ^ n‖ₑ =
      ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n := by
    rw [enorm_eq_nnnorm, nnnorm_mul, nnnorm_pow, nnnorm_mul, Complex.nnnorm_I, one_mul,
      nnnorm_inv, Complex.nnnorm_natCast, ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_inv (by exact_mod_cast (Nat.factorial_pos n).ne'), ENNReal.coe_natCast]
  rw [hc]
  calc ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n * ‖(ad (ham Λ F h) ^ n) Q‖ₑ
      ≤ ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n *
        ((‖Q‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * T Λ (fun r => (F r : ℝ≥0∞)) n S) :=
        mul_le_mul_right (ad_pow_le 𝔄 Λ F h hloc M hM n S Q hQ) _
    _ = _ := by push_cast; ring

/-- **Theorem 5, eq. (18), corrected form.**
For `Q` supported on a nonempty finite `S ⊂ ℤ` and `x = 2M|z|`:
`‖τ_z(Q)‖ ≤ ‖Q‖ e^{σ(|S|-1)x} B(x e^{σ x})^{2|S|}`,
uniformly in the volume `Λ`. -/
theorem thm1_bound (𝔄 : QuasiLocal A) {p : ℝ≥0} (hp : p < 1) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) :
    ‖tau (ham Λ F h) z Q‖₊ ≤ ‖Q‖₊ * Φ p S.card (2 * M * ‖z‖₊) := by
  rw [← ENNReal.coe_le_coe, ← enorm_eq_nnnorm]
  have hs := tau_hasSum (ham Λ F h) z Q
  rw [← hs.tsum_eq]
  refine (enorm_tsum_le_tsum_enorm (f := fun n =>
    ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad (ham Λ F h) ^ n) Q))).trans ?_
  refine (ENNReal.tsum_le_tsum fun n => term_enorm_le 𝔄 Λ F h hloc M hM S Q hQ z n).trans ?_
  rw [ENNReal.tsum_mul_left]
  push_cast
  exact mul_le_mul_right (T_egf_le_Φ hp Λ F hF S hS _) _

/-- **Theorem 5, eq. (18), single-site case in the paper's form**:
`‖τ_z(Q)‖ ≤ ‖Q‖ B(2M|z| e^{2M|z| q})²`, with `B' = (q²/2) B(z) B(pz)²`. -/
theorem thm1_bound_site (𝔄 : QuasiLocal A) {p : ℝ≥0} (hp : p < 1) (Λ : Finset ℤ)
    (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (s : ℤ) (Q : A) (hQ : Q ∈ 𝔄.L {s}) (z : ℂ) :
    ‖tau (ham Λ F h) z Q‖ ≤
      ‖Q‖ * (Bfun (cc p) p (2 * M * ‖z‖₊ * (Real.exp (2 * M * ‖z‖ * q p)).toNNReal) : ℝ) ^ 2 := by
  have := thm1_bound 𝔄 hp Λ F hF h hloc M hM {s} (Finset.singleton_nonempty s) Q hQ z
  rw [Finset.card_singleton] at this
  have hmono : Φ p 1 (2 * M * ‖z‖₊) ≤
      Bfun (cc p) p (2 * M * ‖z‖₊ * (Real.exp (2 * M * ‖z‖ * q p)).toNNReal) ^ 2 := by
    simp only [Φ, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
      Real.toNNReal_one, one_mul, mul_one]
    refine pow_le_pow_left₀ (zero_le) ?_ 2
    -- `B` is monotone on `[0,∞)`
    refine Summable.tsum_le_tsum (fun n => ?_) (b_summable hp _) (b_summable hp _)
    refine mul_le_mul_right (pow_le_pow_left₀ zero_le (mul_le_mul_right ?_ _) n) _
    refine Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 ?_)
    have hσq : (σ p : ℝ) ≤ q p := by
      simp only [q]; push_cast; linarith [NNReal.coe_nonneg (σ p)]
    have hx : ((2 * M * ‖z‖₊ : ℝ≥0) : ℝ) = 2 * M * ‖z‖ := by push_cast; rfl
    rw [hx]
    have : (0 : ℝ) ≤ 2 * M * ‖z‖ := by positivity
    nlinarith
  have h2 := this.trans (mul_le_mul_right hmono _)
  have h3 := NNReal.coe_le_coe.2 h2
  push_cast at h3
  simpa using h3

/-! ### Truncation of the commutator series (eq. (20)) -/

/-- The truncated series `D_m = ∑_{n ≤ m} (iz)^n/n! ad_H^n(Q)`. -/
def Dtrunc (H : A) (z : ℂ) (Q : A) (m : ℕ) : A :=
  ∑ n ∈ range (m + 1), ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad H ^ n) Q)

/-- **Eq. (20)**: `‖τ_z(Q) - D_m‖ ≤ ‖Q‖ e^{-(m+1)} Φ_S(e · 2M|z|)`. -/
theorem thm1_truncation (𝔄 : QuasiLocal A) {p : ℝ≥0} (hp : p < 1) (Λ : Finset ℤ)
    (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖₊ ≤
      ‖Q‖₊ * (Real.exp (-(m + 1 : ℝ))).toNNReal *
        Φ p S.card ((Real.exp 1).toNNReal * (2 * M * ‖z‖₊)) := by
  set f := fun n => ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad (ham Λ F h) ^ n) Q)
  have hs := tau_hasSum (ham Λ F h) z Q
  have htail : HasSum (fun n => f (n + (m + 1))) (tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m) :=
    (hasSum_nat_add_iff' (m + 1)).2 hs
  rw [← ENNReal.coe_le_coe, ← enorm_eq_nnnorm, ← htail.tsum_eq]
  refine (enorm_tsum_le_tsum_enorm (f := fun n => f (n + (m + 1)))).trans ?_
  set x : ℝ≥0 := 2 * M * ‖z‖₊
  set e : ℝ≥0 := (Real.exp 1).toNNReal
  have he : e * (Real.exp (-1)).toNNReal = 1 := by
    rw [← Real.toNNReal_mul (Real.exp_pos 1).le, ← Real.exp_add]; simp
  have hdecay : ∀ N, m + 1 ≤ N →
      (x : ℝ≥0∞) ^ N ≤ ((Real.exp (-(m + 1 : ℝ))).toNNReal : ℝ≥0∞) * ((e * x : ℝ≥0) : ℝ≥0∞) ^ N := by
    intro N hN
    have h1 : (Real.exp (-(m + 1 : ℝ))).toNNReal = (Real.exp (-1)).toNNReal ^ (m + 1) := by
      rw [← Real.toNNReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; push_cast; ring_nf
    have h2 : (Real.exp (-1)).toNNReal ^ N ≤ (Real.exp (-1)).toNNReal ^ (m + 1) := by
      refine pow_le_pow_of_le_one (zero_le) ?_ hN
      rw [Real.toNNReal_le_one]; exact (Real.exp_le_one_iff.2 (by norm_num))
    rw [h1]
    calc (x : ℝ≥0∞) ^ N = (((Real.exp (-1)).toNNReal : ℝ≥0∞) ^ N) * ((e * x : ℝ≥0) : ℝ≥0∞) ^ N := by
          rw [← mul_pow]; congr 1
          rw [← ENNReal.coe_mul, ← mul_assoc, mul_comm _ e, he, one_mul]
      _ ≤ _ := by gcongr; exact_mod_cast h2
  calc ∑' n, ‖f (n + (m + 1))‖ₑ
      ≤ ∑' n, (‖Q‖₊ : ℝ≥0∞) * (((Real.exp (-(m + 1 : ℝ))).toNNReal : ℝ≥0∞) *
          ((((n + (m + 1)) ! : ℕ) : ℝ≥0∞)⁻¹ * ((e * x : ℝ≥0) : ℝ≥0∞) ^ (n + (m + 1)) *
            T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (term_enorm_le 𝔄 Λ F h hloc M hM S Q hQ z _).trans ?_
        refine mul_le_mul_right ?_ _
        calc ((((n + (m + 1)) ! : ℕ) : ℝ≥0∞))⁻¹ * (x : ℝ≥0∞) ^ (n + (m + 1)) *
              T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S
            ≤ ((((n + (m + 1)) ! : ℕ) : ℝ≥0∞))⁻¹ *
              (((Real.exp (-(m + 1 : ℝ))).toNNReal : ℝ≥0∞) *
                ((e * x : ℝ≥0) : ℝ≥0∞) ^ (n + (m + 1))) *
              T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S := by
              gcongr; exact hdecay _ (by omega)
          _ = _ := by ring
    _ = (‖Q‖₊ : ℝ≥0∞) * ((Real.exp (-(m + 1 : ℝ))).toNNReal : ℝ≥0∞) *
          ∑' n, (((n + (m + 1)) ! : ℕ) : ℝ≥0∞)⁻¹ * ((e * x : ℝ≥0) : ℝ≥0∞) ^ (n + (m + 1)) *
            T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ (‖Q‖₊ : ℝ≥0∞) * ((Real.exp (-(m + 1 : ℝ))).toNNReal : ℝ≥0∞) *
          ∑' N, ((N ! : ℕ) : ℝ≥0∞)⁻¹ * ((e * x : ℝ≥0) : ℝ≥0∞) ^ N *
            T Λ (fun r => (F r : ℝ≥0∞)) N S := by
        exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective (m + 1))
          (fun N => ((N ! : ℕ) : ℝ≥0∞)⁻¹ * ((e * x : ℝ≥0) : ℝ≥0∞) ^ N *
            T Λ (fun r => (F r : ℝ≥0∞)) N S)) _
    _ ≤ (‖Q‖₊ : ℝ≥0∞) * ((Real.exp (-(m + 1 : ℝ))).toNNReal : ℝ≥0∞) *
          (Φ p S.card (e * x) : ℝ≥0∞) := by
        gcongr; exact T_egf_le_Φ hp Λ F hF S hS _
    _ = _ := by push_cast; ring

end

end Thm1
