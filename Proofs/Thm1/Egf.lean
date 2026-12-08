import Thm1.Dominate
import Thm1.Entire

/-!
# Theorem 5, part IV: generating functions

We sum the dominating process against `x^n / n!` and compare with `B`.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm1

noncomputable section

variable {p : ℝ≥0}

/-! ### Factorial bookkeeping in `ℝ≥0∞` -/

lemma choose_mul_inv_fact {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ≥0∞) * ((n ! : ℕ) : ℝ≥0∞)⁻¹ =
      ((k ! : ℕ) : ℝ≥0∞)⁻¹ * (((n - k) ! : ℕ) : ℝ≥0∞)⁻¹ := by
  have h := Nat.choose_mul_factorial_mul_factorial hk
  rw [← h]
  push_cast
  have hC0 : (n.choose k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hCt : (n.choose k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hk0 : ((k ! : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hkt : ((k ! : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl (mul_ne_zero hC0 hk0)) (Or.inl (ENNReal.mul_ne_top hCt hkt)),
    ENNReal.mul_inv (Or.inl hC0) (Or.inl hCt), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hC0 hCt, one_mul]

lemma succ_mul_inv_fact (j : ℕ) :
    ((j : ℝ≥0∞) + 1) * (((j + 1) ! : ℕ) : ℝ≥0∞)⁻¹ = ((j ! : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [Nat.factorial_succ]
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-- Exponential generating function of a binomial convolution. -/
lemma egf (f : ℕ → ℕ → ℝ≥0∞) :
    ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * f k (n - k) =
      ∑' k, ∑' l, ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ((l ! : ℕ) : ℝ≥0∞)⁻¹ * f k l := by
  have h1 : ∀ n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * f k (n - k) =
      ∑ kl ∈ antidiagonal n, ((kl.1 ! : ℕ) : ℝ≥0∞)⁻¹ * ((kl.2 ! : ℕ) : ℝ≥0∞)⁻¹ * f kl.1 kl.2 := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [← mul_assoc, mul_comm _ (n.choose k : ℝ≥0∞), choose_mul_inv_fact hk]
  simp_rw [h1]
  rw [← ENNReal.tsum_prod (f := fun k l => ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ((l ! : ℕ) : ℝ≥0∞)⁻¹ * f k l)]
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq, ENNReal.tsum_sigma']
  congr 1; funext n
  exact (Finset.tsum_subtype (antidiagonal n)
    (fun kl : ℕ × ℕ => ((kl.1 ! : ℕ) : ℝ≥0∞)⁻¹ * ((kl.2 ! : ℕ) : ℝ≥0∞)⁻¹ * f kl.1 kl.2)).symm

/-- `∑ t^l / l! = e^t` in `ℝ≥0∞`. -/
lemma tsum_exp (t : ℝ≥0) :
    ∑' l, ((l ! : ℕ) : ℝ≥0∞)⁻¹ * (t : ℝ≥0∞) ^ l = ENNReal.ofReal (Real.exp t) := by
  have hs : HasSum (fun l : ℕ => (t : ℝ) ^ l / (l ! : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (t : ℝ)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1; funext l
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos l),
    ENNReal.ofReal_pow (NNReal.coe_nonneg t), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, mul_comm]

/-! ### Normalised half-line coefficients and comparison with `b` -/

/-- `â_j = a_j / j!`. -/
def ah (p : ℝ≥0) (j : ℕ) : ℝ≥0∞ := a p j * ((j ! : ℕ) : ℝ≥0∞)⁻¹

/-- The constant `c = q σ = q²/2`. -/
def cc (p : ℝ≥0) : ℝ≥0 := q p * σ p

lemma ah_rec (hp : p < 1) (j : ℕ) :
    ((j : ℝ≥0∞) + 1) * ah p (j + 1) ≤ (cc p : ℝ≥0∞) * ∑ m ∈ range (j + 1),
      ah p (j - m) * (p : ℝ≥0∞) ^ m * ∑ l ∈ range (m + 1), ah p l * ah p (m - l) := by
  have e0 : ((j : ℝ≥0∞) + 1) * ah p (j + 1) = ((j ! : ℕ) : ℝ≥0∞)⁻¹ * a p (j + 1) := by
    unfold ah
    rw [mul_comm (a p (j + 1)), ← mul_assoc, succ_mul_inv_fact]
  rw [e0]
  refine (mul_le_mul_right (a_succ_le hp j) _).trans (le_of_eq ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hW : ((m ! : ℕ) : ℝ≥0∞)⁻¹ * W p m = ∑ l ∈ range (m + 1), ah p l * ah p (m - l) := by
    unfold W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl : l ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    unfold ah
    rw [← mul_assoc, mul_comm _ (m.choose l : ℝ≥0∞), choose_mul_inv_fact hl]
    ring
  have hc := choose_mul_inv_fact hm
  calc ((j ! : ℕ) : ℝ≥0∞)⁻¹ * ((j.choose m : ℝ≥0∞) *
        (a p (j - m) * (((q p * σ p : ℝ≥0) : ℝ≥0∞) * (p : ℝ≥0∞) ^ m * W p m)))
      = ((j.choose m : ℝ≥0∞) * ((j ! : ℕ) : ℝ≥0∞)⁻¹) * a p (j - m) *
          ((cc p : ℝ≥0∞) * (p : ℝ≥0∞) ^ m * W p m) := by simp only [cc]; ring
    _ = (cc p : ℝ≥0∞) * (a p (j - m) * (((j - m) ! : ℕ) : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞) ^ m *
          (((m ! : ℕ) : ℝ≥0∞)⁻¹ * W p m)) := by rw [hc]; ring
    _ = _ := by rw [hW]; rfl

lemma ah_le_b (hp : p < 1) (j : ℕ) : ah p j ≤ (b (cc p) p j : ℝ≥0∞) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp [ah, a]
    | succ j =>
      have hj0 : ((j : ℝ≥0∞) + 1) ≠ 0 := by simp
      have hjt : ((j : ℝ≥0∞) + 1) ≠ ⊤ := by simp
      refine (ENNReal.mul_le_mul_iff_right hj0 hjt).1 ?_
      refine (ah_rec hp j).trans ?_
      have hb : ((((j : ℝ≥0) + 1) * b (cc p) p (j + 1) : ℝ≥0) : ℝ≥0∞) =
          (cc p : ℝ≥0∞) * ∑ m ∈ range (j + 1), (b (cc p) p (j - m) : ℝ≥0∞) * (p : ℝ≥0∞) ^ m *
            ∑ l ∈ range (m + 1), (b (cc p) p l : ℝ≥0∞) * (b (cc p) p (m - l) : ℝ≥0∞) := by
        rw [b_ode]; push_cast; rfl
      have hb' : ((j : ℝ≥0∞) + 1) * (b (cc p) p (j + 1) : ℝ≥0∞) =
          ((((j : ℝ≥0) + 1) * b (cc p) p (j + 1) : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      rw [hb', hb]
      refine mul_le_mul_right (Finset.sum_le_sum fun m hm => ?_) _
      have hm := Finset.mem_range.1 hm
      refine mul_le_mul' (mul_le_mul_left (ih _ (by omega)) _)
        (Finset.sum_le_sum fun l hl => ?_)
      have hl := Finset.mem_range.1 hl
      exact mul_le_mul' (ih _ (by omega)) (ih _ (by omega))

/-! ### The generating function of activations -/

/-- `𝒜_S(y) = ∑_k Act(ℤ, k, S) y^k / k!`. -/
def Egf (p : ℝ≥0) (S : Finset ℤ) (y : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k, ((k ! : ℕ) : ℝ≥0∞)⁻¹ * y ^ k * Act p Set.univ k S

/-- `B(y) = ∑ b_n y^n` in `ℝ≥0∞`. -/
def Bsum (p : ℝ≥0) (y : ℝ≥0∞) : ℝ≥0∞ := ∑' n, (b (cc p) p n : ℝ≥0∞) * y ^ n

lemma Egf_singleton_le (hp : p < 1) (t : ℤ) (y : ℝ≥0∞) : Egf p {t} y ≤ Bsum p y ^ 2 := by
  calc Egf p {t} y
      ≤ ∑' k, ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
          ((y ^ j * a p j) * (y ^ (k - j) * a p (k - j))) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        refine (mul_le_mul_right (A_le hp.le t k) _).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have : y ^ k = y ^ j * y ^ (k - j) := by
          rw [← pow_add]; congr 1; have := Finset.mem_range.1 hj; omega
        rw [this]; ring
    _ = ∑' j, ∑' l, ((j ! : ℕ) : ℝ≥0∞)⁻¹ * ((l ! : ℕ) : ℝ≥0∞)⁻¹ *
          ((y ^ j * a p j) * (y ^ l * a p l)) := egf (fun j l => (y ^ j * a p j) * (y ^ l * a p l))
    _ = (∑' j, ah p j * y ^ j) * (∑' l, ah p l * y ^ l) := by
        rw [← ENNReal.tsum_mul_right]
        congr 1; funext j
        rw [← ENNReal.tsum_mul_left]
        congr 1; funext l
        simp only [ah]; ring
    _ ≤ Bsum p y * Bsum p y := by
        gcongr <;> exact ENNReal.tsum_le_tsum fun j => mul_le_mul_left (ah_le_b hp j) _
    _ = Bsum p y ^ 2 := (sq _).symm

lemma Act_empty (k : ℕ) : Act p Set.univ (k + 1) ∅ = 0 := by
  rw [Act_succ]
  unfold step
  simp [v]

lemma Egf_empty (y : ℝ≥0∞) : Egf p ∅ y = 1 := by
  unfold Egf
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [Act_empty]

lemma Egf_insert_le (t : ℤ) (S : Finset ℤ) (y : ℝ≥0∞) :
    Egf p (insert t S) y ≤ Egf p {t} y * Egf p S y := by
  calc Egf p (insert t S) y
      ≤ ∑' k, ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
          ((y ^ j * Act p Set.univ j {t}) * (y ^ (k - j) * Act p Set.univ (k - j) S)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        rw [← Finset.singleton_union]
        refine (mul_le_mul_right (union_le Set.univ k {t} S) _).trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have : y ^ k = y ^ j * y ^ (k - j) := by
          rw [← pow_add]; congr 1; have := Finset.mem_range.1 hj; omega
        rw [this]; ring
    _ = ∑' j, ∑' l, ((j ! : ℕ) : ℝ≥0∞)⁻¹ * ((l ! : ℕ) : ℝ≥0∞)⁻¹ *
          ((y ^ j * Act p Set.univ j {t}) * (y ^ l * Act p Set.univ l S)) :=
        egf (fun j l => (y ^ j * Act p Set.univ j {t}) * (y ^ l * Act p Set.univ l S))
    _ = Egf p {t} y * Egf p S y := by
        unfold Egf
        rw [← ENNReal.tsum_mul_right]
        congr 1; funext j
        rw [← ENNReal.tsum_mul_left]
        congr 1; funext l
        ring

lemma Egf_le (hp : p < 1) (S : Finset ℤ) (y : ℝ≥0∞) : Egf p S y ≤ (Bsum p y ^ 2) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Egf_empty]
  | insert t S ht ih =>
    rw [Finset.card_insert_of_notMem ht, pow_succ, mul_comm]
    exact (Egf_insert_le t S y).trans (mul_le_mul' (Egf_singleton_le hp t y) ih)

/-! ### The generating function of the dominating process -/

lemma egf_stay (s : ℕ) (A : ℕ → ℝ≥0∞) (x σ' : ℝ≥0) :
    ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) *
        (((σ' : ℝ≥0∞) * ((s + k : ℕ) : ℝ≥0∞)) ^ (n - k) * A k) =
      ENNReal.ofReal (Real.exp (σ' * s * x)) *
        ∑' k, ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (σ' * x))) ^ k * A k := by
  have e1 : ∀ n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * ∑ k ∈ range (n + 1),
      (n.choose k : ℝ≥0∞) * (((σ' : ℝ≥0∞) * ((s + k : ℕ) : ℝ≥0∞)) ^ (n - k) * A k) =
      ((n ! : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) *
        (((x : ℝ≥0∞) ^ k * A k) * ((σ' * (s + k : ℕ) * x : ℝ≥0) : ℝ≥0∞) ^ (n - k)) := by
    intro n
    rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hx : (x : ℝ≥0∞) ^ n = (x : ℝ≥0∞) ^ k * (x : ℝ≥0∞) ^ (n - k) := by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hk; omega
    have hc : ((σ' * (s + k : ℕ) * x : ℝ≥0) : ℝ≥0∞) =
        (σ' : ℝ≥0∞) * ((s + k : ℕ) : ℝ≥0∞) * (x : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
    rw [hx, hc, mul_pow]
    ring
  simp_rw [e1]
  rw [egf (fun k l => ((x : ℝ≥0∞) ^ k * A k) * ((σ' * (s + k : ℕ) * x : ℝ≥0) : ℝ≥0∞) ^ l)]
  rw [← ENNReal.tsum_mul_left]
  congr 1; funext k
  have e2 : ∑' l, ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ((l ! : ℕ) : ℝ≥0∞)⁻¹ *
      (((x : ℝ≥0∞) ^ k * A k) * ((σ' * (s + k : ℕ) * x : ℝ≥0) : ℝ≥0∞) ^ l) =
      ((k ! : ℕ) : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) ^ k * A k) *
        ENNReal.ofReal (Real.exp ((σ' * (s + k : ℕ) * x : ℝ≥0) : ℝ)) := by
    rw [← tsum_exp, ← ENNReal.tsum_mul_left]
    congr 1; funext l; ring
  rw [e2]
  have e3 : Real.exp ((σ' * (s + k : ℕ) * x : ℝ≥0) : ℝ) =
      Real.exp (σ' * s * x) * Real.exp (σ' * x) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast; ring
  rw [e3, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le, mul_pow]
  ring

lemma V_egf_le (S : Finset ℤ) (hS : S.Nonempty) (x : ℝ≥0) :
    ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * V p n S ≤
      ENNReal.ofReal (Real.exp (σ p * (S.card - 1 : ℕ) * x)) *
        Egf p S ((x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (σ p * x))) := by
  refine (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (V_le n S hS) _).trans (le_of_eq ?_)
  exact egf_stay (S.card - 1) (fun k => Act p Set.univ k S) x (σ p)

/-- **Main combinatorial estimate.**  For a finite volume `Λ`, a decay
profile `F(r) ≤ p^{r-1}` and an initial support `S`,
`∑_n x^n T_n(S)/n! ≤ e^{σ(|S|-1)x} B(x e^{σ x})^{2|S|}`. -/
theorem T_egf_le (hp : p < 1) (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞)
    (hF : ∀ r, 1 ≤ r → F r ≤ (p : ℝ≥0∞) ^ (r - 1)) (S : Finset ℤ) (hS : S.Nonempty)
    (x : ℝ≥0) :
    ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ F n S ≤
      ENNReal.ofReal (Real.exp (σ p * (S.card - 1 : ℕ) * x)) *
        (Bsum p ((x : ℝ≥0∞) * ENNReal.ofReal (Real.exp (σ p * x))) ^ 2) ^ S.card := by
  refine le_trans (ENNReal.tsum_le_tsum fun n => mul_le_mul_right (T_le_V hp Λ F hF n S hS) _) ?_
  exact (V_egf_le S hS x).trans (mul_le_mul_right (Egf_le hp S _) _)

/-- `Bsum` agrees with the (finite) real function `Bfun`. -/
lemma Bsum_coe (hp : p < 1) (y : ℝ≥0) :
    Bsum p (y : ℝ≥0∞) = (Bfun (cc p) p y : ℝ≥0∞) := by
  unfold Bsum Bfun
  rw [ENNReal.coe_tsum (b_summable hp y)]
  push_cast; rfl

end

end Thm1
