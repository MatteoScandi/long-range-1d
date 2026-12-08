import LRNotes.GFun
import LRNotes.Filter

/-! Small real-analysis lemmas shared by the three rows. -/

open Real
open scoped ENNReal

noncomputable section

namespace LRNotes

/-- `min{a,b} ≤ a^{1-θ} b^θ`. -/
lemma min_le_rpow (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min a b ≤ a ^ (1 - θ) * b ^ θ := by
  set m := min a b
  have hm0 : 0 ≤ m := le_min ha hb
  rcases hm0.eq_or_lt with h | h
  · rw [← h]; positivity
  · calc m = m ^ (1 - θ) * m ^ θ := by
          rw [← Real.rpow_add h]; simp
      _ ≤ a ^ (1 - θ) * b ^ θ := by
          have h1 : m ^ (1 - θ) ≤ a ^ (1 - θ) :=
            Real.rpow_le_rpow hm0 (min_le_left _ _) (by linarith)
          have h2 : m ^ θ ≤ b ^ θ := Real.rpow_le_rpow hm0 (min_le_right _ _) hθ0
          exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma toReal_le_of_le {X M : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b) (hM : M < ⊤)
    (h : X ≤ ENNReal.ofReal b * M) : X.toReal ≤ b * M.toReal := by
  have hne : ENNReal.ofReal b * M ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM.ne
  have := ENNReal.toReal_mono hne h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at this

/-- `Σ_{n ∈ s, n > r} e^{-μn} ≤ e^{-μ(r+1)}/(1 - e^{-μ})`. -/
lemma exp_tail_sum {μ : ℝ} (hμ : 0 < μ) (r : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, (if r < n then exp (-(μ * n)) else 0) ≤
      exp (-(μ * (r + 1))) * (1 - exp (-μ))⁻¹ := by
  rw [← Finset.sum_filter]
  set q := exp (-μ)
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := exp_lt_one_iff.mpr (by linarith)
  calc ∑ n ∈ s.filter (fun n => r < n), exp (-(μ * n))
      = ∑ n ∈ s.filter (fun n => r < n), exp (-(μ * (r + 1))) * q ^ (n - (r + 1)) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hrn : r < n := (Finset.mem_filter.mp hn).2
        rw [← Real.exp_nat_mul, ← exp_add]
        congr 1
        rw [Nat.cast_sub (by omega)]; push_cast; ring
    _ = exp (-(μ * (r + 1))) * ∑ n ∈ s.filter (fun n => r < n), q ^ (n - (r + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ exp (-(μ * (r + 1))) * (1 - q)⁻¹ := by
        gcongr
        apply LiebRobinson.sum_pow_inj_le _ _ _ hq0 hq1
        intro a ha b hb hab
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
        simp only at hab; omega

/-- `Σ_{n ∈ s, n > r} n^{-α} ≤ 2^α (1+r)^{1-α}/(α-1)`, for `α > 1`. -/
lemma pow_tail_sum {α : ℝ} (hα : 1 < α) (r : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, (if r < n then (n : ℝ) ^ (-α) else 0) ≤
      2 ^ α * (pl (α - 1) r / (α - 1)) := by
  rw [← Finset.sum_filter]
  have hpt : ∀ n ∈ s.filter (fun n => r < n),
      (n : ℝ) ^ (-α) ≤ 2 ^ α * ((n + 1 : ℕ) : ℝ) ^ (-((α - 1) + 1)) := by
    intro n hn
    have hrn : r < n := (Finset.mem_filter.mp hn).2
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have e : (2 : ℝ) ^ α * ((n + 1 : ℕ) : ℝ) ^ (-((α - 1) + 1)) = (((n : ℝ) + 1) / 2) ^ (-α) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      push_cast
      rw [show -((α - 1) + 1) = -α by ring]
      field_simp
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  calc ∑ n ∈ s.filter (fun n => r < n), (n : ℝ) ^ (-α)
      ≤ ∑ n ∈ s.filter (fun n => r < n), 2 ^ α * ((n + 1 : ℕ) : ℝ) ^ (-((α - 1) + 1)) :=
        Finset.sum_le_sum hpt
    _ = 2 ^ α * ∑ m ∈ (s.filter (fun n => r < n)).image (· + 1), ((m : ℕ) : ℝ) ^ (-((α - 1) + 1)) := by
        rw [Finset.sum_image (by intro a _ b _ h; simpa using h), Finset.mul_sum]
    _ ≤ 2 ^ α * (((r + 1 : ℕ) : ℝ) ^ (-(α - 1)) / (α - 1)) := by
        gcongr
        apply PowerLaw.Params.tail_le (by linarith) (r + 1) (by omega)
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have := (Finset.mem_filter.mp hn).2; omega
    _ = 2 ^ α * (pl (α - 1) r / (α - 1)) := by
        simp only [pl]; push_cast; ring_nf

/-- The log profile of the notes, with `log(e+ℓ)` in place of `log(1+ℓ)`. -/
def psi (α : ℝ) (ℓ : ℕ) : ℝ := Real.log (exp 1 + ℓ) ^ (α - 1) / (1 + (ℓ : ℝ)) ^ (α - 1)

lemma pl_le_psi {α : ℝ} (hα : 1 ≤ α) (ℓ : ℕ) : pl (α - 1) ℓ ≤ psi α ℓ := by
  unfold pl psi
  rw [Real.rpow_neg (by positivity), ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.one_le_rpow _ (by linarith)
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  linarith

end LRNotes
