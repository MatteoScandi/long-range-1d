import Thm1.LongRange
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Theorem `timeEvDeco` in the form of the final notes

* `F(r) ≤ e^{-ξ(r-1)}`, `p_ξ = e^{-ξ}`, `q_ξ = 2/(1-e^{-ξ})`, and `𝓑_ξ` solves
  `𝓑' = (q_ξ²/2) 𝓑(z) 𝓑(p_ξ z)²`, `𝓑(0) = 1`.
* (`eq:tauEstimate`)  `‖τ_z(Q)‖ ≤ ‖Q‖ 𝓑_ξ(2M|z| e^{2M|z| q_ξ})^{2|supp Q|}`.
* (`eq:DeltaBound`)   for `m > 2|supp Q| log 𝓑_ξ(2e²M|z| e^{2e²M|z| q_ξ})`,
  `‖Δ_m‖ ≤ |supp Q| ‖Q‖ e^{-m}` (i.e. `C₁ = 1`; in fact `‖Δ_m‖ ≤ ‖Q‖ e^{-(m+2)}`).
* (`eq:GammaDecay`)   `‖Γ_m^R‖ ≤ |supp Q| ‖Q‖ C₂ e^{-ξR/2}` with
  `C₂ = 𝓑_{ξ/2}(2M|z| e^{2M|z| q_{ξ/2}})^{2|supp Q|}`.

The multi-site bound is the factorisation (`eq:41`)
`T_n(A ∪ B) ≤ ∑_j C(n,j) T_j(A) T_{n-j}(B)`, proved directly on the cluster weights.
The notes' convention `M = 1` corresponds to replacing `2M|z|` by `2|z|` everywhere.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm1

noncomputable section

/-! ### Factorisation of the cluster weights over disjoint seeds (eq. (41)) -/

lemma T_zero (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (S : Finset ℤ) : T Λ F 0 S = 1 := rfl

lemma T_succ (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (n : ℕ) (S : Finset ℤ) :
    T Λ F (n + 1) S = ∑ x ∈ Λ, ∑ y ∈ Λ,
      if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs * T Λ F n (S ∪ {x, y}) else 0 := rfl

/-- Contribution of the bonds touching a given seed set, one step deeper. -/
lemma touch_le (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (n : ℕ) (A : Finset ℤ) (g : Finset ℤ → ℕ → ℝ≥0∞)
    (G : Finset ℤ → ℝ≥0∞)
    (hG : ∀ x y, G (A ∪ {x, y}) ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
      (T Λ F j (A ∪ {x, y}) * g A (n - j))) :
    (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ (x ∈ A ∨ y ∈ A) then F (y - x).natAbs * G (A ∪ {x, y}) else 0)
      ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) * (T Λ F (j + 1) A * g A (n - j)) := by
  calc (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ (x ∈ A ∨ y ∈ A) then F (y - x).natAbs * G (A ∪ {x, y}) else 0)
      ≤ ∑ x ∈ Λ, ∑ y ∈ Λ, ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
          ((if x < y ∧ (x ∈ A ∨ y ∈ A) then F (y - x).natAbs * T Λ F j (A ∪ {x, y}) else 0) *
            g A (n - j)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        split_ifs with hc
        · refine (mul_le_mul_right (hG x y) _).trans (le_of_eq ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        · simp
    _ = ∑ j ∈ range (n + 1), ∑ x ∈ Λ, ∑ y ∈ Λ, (n.choose j : ℝ≥0∞) *
          ((if x < y ∧ (x ∈ A ∨ y ∈ A) then F (y - x).natAbs * T Λ F j (A ∪ {x, y}) else 0) *
            g A (n - j)) := by
        exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [T_succ, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]

/-- **Eq. (41)**: clusters grown from `A ∪ B` split into a cluster grown from `A` and one
grown from `B`, interleaved in time (each bond is assigned to a seed set it touches). -/
theorem T_union_le (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) : ∀ (n : ℕ) (A B : Finset ℤ),
    T Λ F n (A ∪ B) ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) * (T Λ F j A * T Λ F (n - j) B) := by
  intro n
  induction n with
  | zero => intro A B; simp [T_zero]
  | succ n ih =>
    intro A B
    set h : ℕ → ℕ → ℝ≥0∞ := fun i l => T Λ F i A * T Λ F l B with hh
    -- bonds touching `A`
    have hA : (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ (x ∈ A ∨ y ∈ A) then
        F (y - x).natAbs * T Λ F n ((A ∪ {x, y}) ∪ B) else 0) ≤
        ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) * h (j + 1) (n - j) :=
      touch_le Λ F n A (fun _ l => T Λ F l B) (fun S => T Λ F n (S ∪ B))
        (fun x y => ih _ _)
    -- bonds touching `B`
    have hB : (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ (x ∈ B ∨ y ∈ B) then
        F (y - x).natAbs * T Λ F n (A ∪ (B ∪ {x, y})) else 0) ≤
        ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) * h j (n - j + 1) := by
      have := touch_le Λ F n B (fun _ l => T Λ F l A) (fun S => T Λ F n (S ∪ A))
        (fun x y => ih _ _)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.union_comm A]
      · rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.1 hj
        simp only [hh]
        rw [show n - (n + 1 - 1 - j) = j by omega, show n + 1 - 1 - j = n - j by omega,
          Nat.choose_symm (by omega : j ≤ n)]
        ring
    calc T Λ F (n + 1) (A ∪ B)
        ≤ (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ (x ∈ A ∨ y ∈ A) then
              F (y - x).natAbs * T Λ F n ((A ∪ {x, y}) ∪ B) else 0) +
          (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ (x ∈ B ∨ y ∈ B) then
              F (y - x).natAbs * T Λ F n (A ∪ (B ∪ {x, y})) else 0) := by
          rw [T_succ, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ => ?_
          have e1 : (A ∪ B) ∪ {x, y} = (A ∪ {x, y}) ∪ B := by
            ext t; simp only [Finset.mem_union]; tauto
          have e2 : (A ∪ B) ∪ {x, y} = A ∪ (B ∪ {x, y}) := Finset.union_assoc _ _ _
          simp only [Finset.mem_union]
          split_ifs <;> simp_all
      _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) * h (j + 1) (n - j) +
          ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) * h j (n - j + 1) := add_le_add hA hB
      _ = _ := pascal h n

/-- Exponential generating function of the cluster weights. -/
def Tegf (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (S : Finset ℤ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * y ^ n * T Λ F n S

lemma Tegf_empty (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (y : ℝ≥0∞) : Tegf Λ F ∅ y = 1 := by
  unfold Tegf
  rw [tsum_eq_single 0]
  · simp [T_zero]
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [T_succ]

lemma Tegf_union_le (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (A B : Finset ℤ) (y : ℝ≥0∞) :
    Tegf Λ F (A ∪ B) y ≤ Tegf Λ F A y * Tegf Λ F B y := by
  calc Tegf Λ F (A ∪ B) y
      ≤ ∑' k, ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
          ((y ^ j * T Λ F j A) * (y ^ (k - j) * T Λ F (k - j) B)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        refine (mul_le_mul_right (T_union_le Λ F k A B) _).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have : y ^ k = y ^ j * y ^ (k - j) := by
          rw [← pow_add]; congr 1; have := Finset.mem_range.1 hj; omega
        rw [this]; ring
    _ = ∑' j, ∑' l, ((j ! : ℕ) : ℝ≥0∞)⁻¹ * ((l ! : ℕ) : ℝ≥0∞)⁻¹ *
          ((y ^ j * T Λ F j A) * (y ^ l * T Λ F l B)) :=
        egf (fun j l => (y ^ j * T Λ F j A) * (y ^ l * T Λ F l B))
    _ = _ := by
        unfold Tegf
        rw [← ENNReal.tsum_mul_right]
        congr 1; funext j
        rw [← ENNReal.tsum_mul_left]
        congr 1; funext l
        ring

/-! ### The majorant of the notes -/

variable {p : ℝ≥0}

lemma Bfun_mono (hp : p < 1) {a b' : ℝ≥0} (hab : a ≤ b') : Bfun (cc p) p a ≤ Bfun (cc p) p b' :=
  Summable.tsum_le_tsum (fun n => mul_le_mul_right (pow_le_pow_left₀ zero_le hab n) _)
    (b_summable hp _) (b_summable hp _)

lemma one_le_Bfun (hp : p < 1) (a : ℝ≥0) : 1 ≤ Bfun (cc p) p a := by
  have := (b_summable (c := cc p) hp a).le_tsum 0 (fun _ _ => zero_le)
  simpa [Bfun] using this

/-- `𝓑(x e^{x q})`, the argument of the notes. -/
def Bq (p : ℝ≥0) (x : ℝ≥0) : ℝ≥0 := Bfun (cc p) p (x * (Real.exp (q p * x)).toNNReal)

/-- Single site: `∑ x^n T_n({t})/n! ≤ 𝓑(x e^{x q})²`. -/
lemma Tegf_singleton_le (hp : p < 1) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (t : ℤ) (x : ℝ≥0) :
    Tegf Λ (fun r => (F r : ℝ≥0∞)) {t} x ≤ ((Bq p x ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  refine (T_egf_le_Φ hp Λ F hF {t} (Finset.singleton_nonempty t) x).trans ?_
  rw [Finset.card_singleton, ENNReal.coe_le_coe]
  simp only [Φ, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
    Real.toNNReal_one, one_mul, mul_one, Bq]
  refine pow_le_pow_left₀ zero_le (Bfun_mono hp (mul_le_mul_right ?_ _)) 2
  refine Real.toNNReal_le_toNNReal (Real.exp_le_exp.2 ?_)
  have hσq : (σ p : ℝ) ≤ q p := by
    simp only [q]; push_cast; linarith [NNReal.coe_nonneg (σ p)]
  exact mul_le_mul_of_nonneg_right hσq (NNReal.coe_nonneg x)

/-- **Eq. (41) + (37)**: `∑ x^n T_n(S)/n! ≤ 𝓑(x e^{x q})^{2|S|}`. -/
theorem Tegf_le_Bq (hp : p < 1) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (S : Finset ℤ) (x : ℝ≥0) :
    Tegf Λ (fun r => (F r : ℝ≥0∞)) S x ≤ ((Bq p x ^ (2 * S.card) : ℝ≥0) : ℝ≥0∞) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Tegf_empty]
  | insert t S ht ih =>
    rw [Finset.card_insert_of_notMem ht, ← Finset.singleton_union]
    refine (Tegf_union_le Λ _ {t} S x).trans ?_
    rw [show 2 * (S.card + 1) = 2 + 2 * S.card by ring, pow_add, ENNReal.coe_mul]
    exact mul_le_mul' (Tegf_singleton_le hp Λ F hF t x) ih

/-! ### Truncation with an arbitrary exponential rate -/

/-- `‖τ_z(Q) - D_m‖ ≤ ‖Q‖ e^{-a(m+1)} ∑_n (e^a 2M|z|)^n T_n/n!`, for any `a ≥ 0`. -/
theorem truncation_rate {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ₑ ≤
      (‖Q‖₊ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * (m + 1)))) *
        Tegf Λ (fun r => (F r : ℝ≥0∞)) S (((Real.exp a).toNNReal * (2 * M * ‖z‖₊) : ℝ≥0)) := by
  set f := fun n => ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad (ham Λ F h) ^ n) Q)
  have hs := tau_hasSum (ham Λ F h) z Q
  have htail : HasSum (fun n => f (n + (m + 1))) (tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m) :=
    (hasSum_nat_add_iff' (m + 1)).2 hs
  rw [← htail.tsum_eq]
  refine (enorm_tsum_le_tsum_enorm (f := fun n => f (n + (m + 1)))).trans ?_
  set x : ℝ≥0 := 2 * M * ‖z‖₊
  set e : ℝ≥0 := (Real.exp a).toNNReal
  have hE : ENNReal.ofReal (Real.exp (-(a * (m + 1)))) = ENNReal.ofReal (Real.exp (-a)) ^ (m + 1) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  set E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(a * (m + 1))))
  have hdecay : ∀ N, m + 1 ≤ N → (x : ℝ≥0∞) ^ N ≤ E * ((e * x : ℝ≥0) : ℝ≥0∞) ^ N := by
    intro N hN
    have h1 : ENNReal.ofReal (Real.exp (-a)) ^ N ≤ ENNReal.ofReal (Real.exp (-a)) ^ (m + 1) := by
      refine pow_le_pow_right_of_le_one' ?_ hN
      rw [ENNReal.ofReal_le_one]; exact Real.exp_le_one_iff.2 (by linarith)
    have h2 : ENNReal.ofReal (Real.exp (-a)) * (e : ℝ≥0∞) = 1 := by
      rw [show (e : ℝ≥0∞) = ENNReal.ofReal (Real.exp a) from rfl,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    calc (x : ℝ≥0∞) ^ N = (ENNReal.ofReal (Real.exp (-a)) * (e : ℝ≥0∞)) ^ N * (x : ℝ≥0∞) ^ N := by
          rw [h2, one_pow, one_mul]
      _ = ENNReal.ofReal (Real.exp (-a)) ^ N * ((e * x : ℝ≥0) : ℝ≥0∞) ^ N := by
          rw [ENNReal.coe_mul, mul_pow, mul_pow, mul_assoc]; simp only [x]; push_cast; ring
      _ ≤ _ := by rw [hE]; gcongr
  calc ∑' n, ‖f (n + (m + 1))‖ₑ
      ≤ ∑' n, (‖Q‖₊ : ℝ≥0∞) * (E * ((((n + (m + 1)) ! : ℕ) : ℝ≥0∞)⁻¹ *
          ((e * x : ℝ≥0) : ℝ≥0∞) ^ (n + (m + 1)) * T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (term_enorm_le 𝔄 Λ F h hloc M hM S Q hQ z _).trans ?_
        refine mul_le_mul_right ?_ _
        calc ((((n + (m + 1)) ! : ℕ) : ℝ≥0∞))⁻¹ * (x : ℝ≥0∞) ^ (n + (m + 1)) *
              T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S
            ≤ ((((n + (m + 1)) ! : ℕ) : ℝ≥0∞))⁻¹ * (E * ((e * x : ℝ≥0) : ℝ≥0∞) ^ (n + (m + 1))) *
              T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S := by
              gcongr; exact hdecay _ (by omega)
          _ = _ := by ring
    _ = (‖Q‖₊ : ℝ≥0∞) * E * ∑' n, (((n + (m + 1)) ! : ℕ) : ℝ≥0∞)⁻¹ *
          ((e * x : ℝ≥0) : ℝ≥0∞) ^ (n + (m + 1)) * T Λ (fun r => (F r : ℝ≥0∞)) (n + (m + 1)) S := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ (‖Q‖₊ : ℝ≥0∞) * E * Tegf Λ (fun r => (F r : ℝ≥0∞)) S ((e * x : ℝ≥0) : ℝ≥0∞) :=
        mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective (m + 1))
          (fun N => ((N ! : ℕ) : ℝ≥0∞)⁻¹ * ((e * x : ℝ≥0) : ℝ≥0∞) ^ N *
            T Λ (fun r => (F r : ℝ≥0∞)) N S)) _

/-! ### Long bonds, with a general comparison rate -/

/-- `‖D_m - B_m^R‖ ≤ ‖Q‖ p'^R ∑_n x^n T'_n/n!`, where `T'` uses the profile `p'^{r-1}` and
`p ≤ p'²`.  (Every cluster with a bond longer than `R` is dominated by `p'^R` times a cluster for
the slower profile.) -/
theorem longrange_rate {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (𝔄 : QuasiLocal A) {p' : ℝ≥0} (hp' : p' ≤ 1) (hpp : p ≤ p' * p') (Λ : Finset ℤ)
    (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (R : ℕ) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) :
    ‖Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m‖ₑ ≤
      (‖Q‖₊ : ℝ≥0∞) * ((p' ^ R : ℝ≥0) : ℝ≥0∞) *
        Tegf Λ (fun r => ((p' ^ (r - 1) : ℝ≥0) : ℝ≥0∞)) S ((2 * M * ‖z‖₊ : ℝ≥0) : ℝ≥0∞) := by
  set F' : ℕ → ℝ≥0 := fun r => p' ^ (r - 1)
  have hpp' : p ≤ p' := hpp.trans (by simpa using mul_le_mul_right hp' p')
  have hFF' : ∀ r, 1 ≤ r → ((F r : ℝ≥0∞)) ≤ (F' r : ℝ≥0∞) := fun r hr =>
    ENNReal.coe_le_coe.2 ((hF r hr).trans (pow_le_pow_left₀ zero_le hpp' _))
  have hθ : ∀ r, R < r → ((F r : ℝ≥0∞)) ≤ ((p' ^ R : ℝ≥0) : ℝ≥0∞) * (F' r : ℝ≥0∞) := by
    intro r hr
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 ((hF r (by omega)).trans ?_)
    calc p ^ (r - 1) ≤ (p' * p') ^ (r - 1) := pow_le_pow_left₀ zero_le hpp _
      _ = p' ^ (r - 1) * p' ^ (r - 1) := mul_pow _ _ _
      _ ≤ p' ^ R * p' ^ (r - 1) :=
          mul_le_mul_left (pow_le_pow_of_le_one zero_le hp' (by omega : R ≤ r - 1)) _
  have hdiff : Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m =
      ∑ n ∈ range (m + 1), ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) •
        ((ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q) := by
    simp only [Dtrunc, ← Finset.sum_sub_distrib, smul_sub]
  rw [hdiff]
  refine (enorm_sum_le _ _).trans ?_
  set x : ℝ≥0 := 2 * M * ‖z‖₊
  calc ∑ n ∈ range (m + 1), ‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) •
          ((ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q)‖ₑ
      ≤ ∑ n ∈ range (m + 1), (‖Q‖₊ : ℝ≥0∞) * ((p' ^ R : ℝ≥0) : ℝ≥0∞) *
          (((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ (fun r => (F' r : ℝ≥0∞)) n S) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [enorm_smul, enorm_eq_nnnorm, enorm_eq_nnnorm]
        have hc : ((‖(n ! : ℂ)⁻¹ * (Complex.I * z) ^ n‖₊ : ℝ≥0) : ℝ≥0∞) =
            ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n := by
          rw [nnnorm_mul, nnnorm_pow, nnnorm_mul, Complex.nnnorm_I, one_mul,
            nnnorm_inv, Complex.nnnorm_natCast, ENNReal.coe_mul, ENNReal.coe_pow,
            ENNReal.coe_inv (by exact_mod_cast (Nat.factorial_pos n).ne'), ENNReal.coe_natCast]
        rw [hc]
        calc ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n *
              (‖(ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q‖₊ : ℝ≥0∞)
            ≤ ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n *
              ((‖Q‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
                (((p' ^ R : ℝ≥0) : ℝ≥0∞) * T Λ (fun r => (F' r : ℝ≥0∞)) n S)) := by
              gcongr
              refine (ad_pow_sub_le 𝔄 Λ F R h hloc M hM n S Q hQ).trans ?_
              gcongr
              exact G_le Λ R _ hFF' hθ n S
          _ = _ := by simp only [x]; push_cast; ring
    _ ≤ (‖Q‖₊ : ℝ≥0∞) * ((p' ^ R : ℝ≥0) : ℝ≥0∞) *
          ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ (fun r => (F' r : ℝ≥0∞)) n S := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (ENNReal.sum_le_tsum _) _
    _ = _ := rfl

/-! ### The statements of the notes, with `p_ξ = e^{-ξ}` -/

/-- `p_ξ = e^{-ξ}`. -/
def pξ (ξ : ℝ) : ℝ≥0 := (Real.exp (-ξ)).toNNReal

lemma pξ_lt_one {ξ : ℝ} (hξ : 0 < ξ) : pξ ξ < 1 := by
  rw [pξ, Real.toNNReal_lt_one]; exact Real.exp_lt_one_iff.2 (by linarith)

lemma pξ_half_sq (ξ : ℝ) : pξ ξ = pξ (ξ / 2) * pξ (ξ / 2) := by
  rw [pξ, pξ, ← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

lemma coe_pξ_pow (ξ : ℝ) (n : ℕ) : ((pξ ξ ^ n : ℝ≥0) : ℝ) = Real.exp (-(ξ * n)) := by
  rw [NNReal.coe_pow, pξ, Real.coe_toNNReal _ (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1; ring

/-- `q_ξ = 2/(1-e^{-ξ})`. -/
lemma coe_q_pξ {ξ : ℝ} (hξ : 0 < ξ) : ((q (pξ ξ) : ℝ≥0) : ℝ) = 2 / (1 - Real.exp (-ξ)) := by
  have h1 : Real.exp (-ξ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [q, σ, pξ]
  rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub (by
      rw [Real.toNNReal_le_one]; exact h1.le), Real.coe_toNNReal _ (Real.exp_pos _).le]
  push_cast; ring

/-- `𝓑_ξ`, the entire solution of `𝓑' = (q_ξ²/2) 𝓑(z) 𝓑(e^{-ξ} z)²`, `𝓑(0) = 1`. -/
def Bξ (ξ : ℝ) (x : ℝ≥0) : ℝ≥0 := Bfun (cc (pξ ξ)) (pξ ξ) x

/-- The ODE (`eq:BdiffEq`) at the level of coefficients, with `q_ξ²/2 = cc`. -/
lemma cc_pξ (ξ : ℝ) : cc (pξ ξ) = q (pξ ξ) ^ 2 / 2 := by
  simp only [cc, q]; ring

lemma hF_pξ {ξ : ℝ} (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-(ξ * ((r : ℝ) - 1)))) :
    ∀ r, 1 ≤ r → F r ≤ pξ ξ ^ (r - 1) := by
  intro r hr
  rw [← NNReal.coe_le_coe, coe_pξ_pow, Nat.cast_sub hr]
  simpa using hF r hr

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Theorem `timeEvDeco`, eq. (`tauEstimate`).**
`‖τ_z(Q)‖ ≤ ‖Q‖ 𝓑_ξ(2M|z| e^{2M|z| q_ξ})^{2|supp Q|}`, uniformly in the volume `Λ`. -/
theorem timeEvDeco_tau (𝔄 : QuasiLocal A) {ξ : ℝ} (hξ : 0 < ξ) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-(ξ * ((r : ℝ) - 1)))) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) :
    ‖tau (ham Λ F h) z Q‖ ≤
      ‖Q‖ * (Bξ ξ ((2 * M * ‖z‖₊) * (Real.exp (q (pξ ξ) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^
        (2 * S.card) := by
  have key : ‖tau (ham Λ F h) z Q‖ₑ ≤ (‖Q‖₊ : ℝ≥0∞) *
      ((Bq (pξ ξ) (2 * M * ‖z‖₊) ^ (2 * S.card) : ℝ≥0) : ℝ≥0∞) := by
    have hs := tau_hasSum (ham Λ F h) z Q
    rw [← hs.tsum_eq]
    refine (enorm_tsum_le_tsum_enorm (f := fun n =>
      ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad (ham Λ F h) ^ n) Q))).trans ?_
    refine (ENNReal.tsum_le_tsum fun n => term_enorm_le 𝔄 Λ F h hloc M hM S Q hQ z n).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (Tegf_le_Bq (pξ_lt_one hξ) Λ F (hF_pξ F hF) S _) _
  rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at key
  simpa [Bq, Bξ] using key

/-- **Theorem `timeEvDeco`, eq. (`DeltaBound`).**  If
`m > 2|supp Q| log 𝓑_ξ(2e²M|z| e^{2e²M|z| q_ξ})`, then `‖Δ_m‖ = ‖τ_z(Q) - D_m‖ ≤ ‖Q‖ e^{-(m+2)}`. -/
theorem timeEvDeco_Delta (𝔄 : QuasiLocal A) {ξ : ℝ} (hξ : 0 < ξ) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-(ξ * ((r : ℝ) - 1)))) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ)
    (hm : 2 * S.card * Real.log (Bξ ξ (((Real.exp 2).toNNReal * (2 * M * ‖z‖₊)) *
      (Real.exp (q (pξ ξ) * ((Real.exp 2).toNNReal * (2 * M * ‖z‖₊)))).toNNReal)) < m) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ ≤ ‖Q‖ * Real.exp (-(m + 2 : ℝ)) := by
  set X : ℝ≥0 := (Real.exp 2).toNNReal * (2 * M * ‖z‖₊)
  set K : ℝ≥0 := Bq (pξ ξ) X ^ (2 * S.card)
  have hB1 : 1 ≤ Bq (pξ ξ) X := one_le_Bfun (pξ_lt_one hξ) _
  have hpos : (0 : ℝ) < Bq (pξ ξ) X := by
    have : (1 : ℝ) ≤ Bq (pξ ξ) X := by exact_mod_cast hB1
    linarith
  have hK : (K : ℝ) < Real.exp m := by
    rw [← Real.exp_log (show (0 : ℝ) < K by simp only [K]; push_cast; positivity)]
    refine Real.exp_lt_exp.2 ?_
    simp only [K]; push_cast
    rw [Real.log_pow]; push_cast
    simpa [Bq, Bξ, X] using hm
  have hkey := (truncation_rate 𝔄 Λ F h hloc M hM S Q hQ z m 2 (by norm_num)).trans
    (mul_le_mul_right (Tegf_le_Bq (pξ_lt_one hξ) Λ F (hF_pξ F hF) S _) _)
  have hreal : ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ ≤
      ‖Q‖ * Real.exp (-(2 * (m + 1))) * K := by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal (p := ‖Q‖₊),
      ← ENNReal.ofReal_coe_nnreal (p := K), ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)] at hkey
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hkey
    simpa [X, K] using this
  refine hreal.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc Real.exp (-(2 * (m + 1))) * K ≤ Real.exp (-(2 * (m + 1))) * Real.exp m := by gcongr
    _ = Real.exp (-(m + 2 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-- **Eq. (`DeltaBound`) in the form of the notes**: `‖Δ_m‖ ≤ |supp Q| ‖Q‖ C₁ e^{-m}`, `C₁ = 1`. -/
theorem timeEvDeco_Delta' (𝔄 : QuasiLocal A) {ξ : ℝ} (hξ : 0 < ξ) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-(ξ * ((r : ℝ) - 1)))) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ)
    (hm : 2 * S.card * Real.log (Bξ ξ (((Real.exp 2).toNNReal * (2 * M * ‖z‖₊)) *
      (Real.exp (q (pξ ξ) * ((Real.exp 2).toNNReal * (2 * M * ‖z‖₊)))).toNNReal)) < m) :
    ‖tau (ham Λ F h) z Q - Dtrunc (ham Λ F h) z Q m‖ ≤ S.card * ‖Q‖ * 1 * Real.exp (-(m : ℝ)) := by
  refine (timeEvDeco_Delta 𝔄 hξ Λ F hF h hloc M hM S Q hQ z m hm).trans ?_
  have hs : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 hS
  have he : Real.exp (-(m + 2 : ℝ)) ≤ Real.exp (-(m : ℝ)) := Real.exp_le_exp.2 (by linarith)
  calc ‖Q‖ * Real.exp (-(m + 2 : ℝ)) ≤ 1 * ‖Q‖ * Real.exp (-(m : ℝ)) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ S.card * ‖Q‖ * Real.exp (-(m : ℝ)) := by gcongr
    _ = _ := by ring

omit [CompleteSpace A] in
/-- **Theorem `timeEvDeco`, eq. (`GammaDecay`).**
`‖Γ_m^R‖ = ‖D_m - B_m^R‖ ≤ ‖Q‖ e^{-ξR/2} C₂`, with
`C₂ = 𝓑_{ξ/2}(2M|z| e^{2M|z| q_{ξ/2}})^{2|supp Q|}` (so a fortiori `≤ |supp Q| ‖Q‖ C₂ e^{-ξR/2}`
for nonempty support). -/
theorem timeEvDeco_Gamma (𝔄 : QuasiLocal A) {ξ : ℝ} (hξ : 0 < ξ) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-(ξ * ((r : ℝ) - 1)))) (R : ℕ) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) :
    ‖Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m‖ ≤
      ‖Q‖ * (Bξ (ξ / 2) ((2 * M * ‖z‖₊) * (Real.exp (q (pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal)
        : ℝ) ^ (2 * S.card) * Real.exp (-(ξ * R / 2)) := by
  have hξ2 : 0 < ξ / 2 := by linarith
  have key := longrange_rate 𝔄 (pξ_lt_one hξ2).le (le_of_eq (pξ_half_sq ξ)) Λ F (hF_pξ F hF) R h
    hloc M hM S Q hQ z m
  have hT := Tegf_le_Bq (pξ_lt_one hξ2) Λ (fun r => pξ (ξ / 2) ^ (r - 1)) (fun _ _ => le_rfl) S
    (2 * M * ‖z‖₊)
  have key2 := key.trans (mul_le_mul_right hT _)
  rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
    ← NNReal.coe_le_coe] at key2
  refine key2.trans (le_of_eq ?_)
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow (Bq _ _), coe_pξ_pow, coe_nnnorm]
  simp only [Bq, Bξ]
  rw [show -(ξ / 2 * (R : ℝ)) = -(ξ * R / 2) by ring]
  push_cast
  ring

omit [CompleteSpace A] in
/-- **Eq. (`GammaDecay`) in the form of the notes**:
`‖Γ_m^R‖ ≤ |supp Q| ‖Q‖ C₂ e^{-ξR/2}` for nonempty support `S`. -/
theorem timeEvDeco_Gamma' (𝔄 : QuasiLocal A) {ξ : ℝ} (hξ : 0 < ξ) (Λ : Finset ℤ) (F : ℕ → ℝ≥0)
    (hF : ∀ r, 1 ≤ r → (F r : ℝ) ≤ Real.exp (-(ξ * ((r : ℝ) - 1)))) (R : ℕ) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) :
    ‖Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m‖ ≤
      S.card * ‖Q‖ * (Bξ (ξ / 2) ((2 * M * ‖z‖₊) *
        (Real.exp (q (pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^ (2 * S.card) *
        Real.exp (-(ξ * R / 2)) := by
  refine (timeEvDeco_Gamma 𝔄 hξ Λ F hF R h hloc M hM S Q hQ z m).trans ?_
  have hs : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 hS
  have hpos : 0 ≤ ‖Q‖ * (Bξ (ξ / 2) ((2 * M * ‖z‖₊) *
      (Real.exp (q (pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^ (2 * S.card) *
      Real.exp (-(ξ * R / 2)) := by positivity
  calc ‖Q‖ * (Bξ (ξ / 2) ((2 * M * ‖z‖₊) *
          (Real.exp (q (pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^ (2 * S.card) *
          Real.exp (-(ξ * R / 2))
      = 1 * (‖Q‖ * (Bξ (ξ / 2) ((2 * M * ‖z‖₊) *
          (Real.exp (q (pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^ (2 * S.card) *
          Real.exp (-(ξ * R / 2))) := (one_mul _).symm
    _ ≤ S.card * (‖Q‖ * (Bξ (ξ / 2) ((2 * M * ‖z‖₊) *
          (Real.exp (q (pξ (ξ / 2)) * (2 * M * ‖z‖₊))).toNNReal) : ℝ) ^ (2 * S.card) *
          Real.exp (-(ξ * R / 2))) := mul_le_mul_of_nonneg_right hs hpos
    _ = _ := by ring

/-- Complex majorant `𝓑_ξ(z) = ∑_{n ≥ 0} b_n(q_ξ²/2, e^{-ξ}) z^n` on `ℂ`. -/
def Bξℂ (ξ : ℝ) (z : ℂ) : ℂ := Bfunℂ (cc (pξ ξ)) (pξ ξ) z

/-- `𝓑_ξ : ℂ → ℂ` is complex analytic at every point `z ∈ ℂ` whenever `ξ > 0`. -/
theorem Bξℂ_analyticAt {ξ : ℝ} (hξ : 0 < ξ) (z : ℂ) : AnalyticAt ℂ (Bξℂ ξ) z :=
  Bfunℂ_analyticAt (pξ_lt_one hξ) z

/-- `𝓑_ξ(0) = 1`. -/
@[simp] theorem Bξℂ_zero (ξ : ℝ) : Bξℂ ξ 0 = 1 := Bfunℂ_zero

end

end Thm1
