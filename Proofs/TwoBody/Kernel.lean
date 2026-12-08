import TwoBody.IP

/-!
# The power-law kernel and its slowly varying properties

`Fd(d) = 1` for `d ≤ L₀`, and `(L₀/d)^α` for `d > L₀`, with `L₀ = N₀` (the light-cone scale).
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

namespace Scale

variable (P : Scale)

def L0 : ℝ := P.N0

lemma χ_le_L0 : P.χ ≤ P.L0 := by
  unfold L0
  have h := P.N0_ge
  have hv := P.v_pos; have ht := P.ht; have hχ := P.χ_pos
  have : P.χ * 1 ≤ P.χ * (P.v * P.t + 1) := by
    apply mul_le_mul_of_nonneg_left _ hχ.le
    have : 0 ≤ P.v * P.t := mul_nonneg hv.le ht
    linarith
  linarith

lemma one_le_L0 : 1 ≤ P.L0 := le_trans P.one_le_χ P.χ_le_L0

lemma L0_pos : 0 < P.L0 := by linarith [P.one_le_L0]

/-- The kernel. -/
def Fd (d : ℝ) : ℝ := if d ≤ P.L0 then 1 else (P.L0 / d) ^ P.α

lemma Fd_nonneg (d : ℝ) : 0 ≤ P.Fd d := by
  unfold Fd; split_ifs with h
  · norm_num
  · have : 0 < d := by linarith [P.L0_pos]
    have := P.L0_pos
    positivity

lemma Fd_le_one (d : ℝ) : P.Fd d ≤ 1 := by
  unfold Fd; split_ifs with h
  · exact le_rfl
  · push Not at h
    have hd : 0 < d := by linarith [P.L0_pos]
    apply Real.rpow_le_one (by have := P.L0_pos; positivity)
    · rw [div_le_one hd]; exact h.le
    · linarith [P.hα]

lemma Fd_anti {d e : ℝ} (h : d ≤ e) : P.Fd e ≤ P.Fd d := by
  by_cases h2 : d ≤ P.L0
  · rw [show P.Fd d = 1 by unfold Fd; simp [h2]]; exact P.Fd_le_one e
  · push Not at h2
    have h1 : P.L0 < e := lt_of_lt_of_le h2 h
    have hd : 0 < d := by linarith [P.L0_pos]
    unfold Fd
    rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)]
    apply Real.rpow_le_rpow (div_nonneg P.L0_pos.le (by linarith))
    · exact div_le_div_of_nonneg_left P.L0_pos.le hd h
    · linarith [P.hα]

lemma Fd_of_gt {d : ℝ} (h : P.L0 < d) : P.Fd d = (P.L0 / d) ^ P.α := by
  unfold Fd; simp [not_le.mpr h]

/-- Slow variation: `Fd(d - s) ≤ (1 + 2s/L₀)^α Fd(d)` for `s ≥ 0`. -/
lemma Fd_shift (d : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    P.Fd (d - s) ≤ (1 + 2 * s / P.L0) ^ P.α * P.Fd d := by
  have hL := P.L0_pos
  have hα : 0 ≤ P.α := by linarith [P.hα]
  have hbase : 1 ≤ 1 + 2 * s / P.L0 := by
    have : 0 ≤ 2 * s / P.L0 := by positivity
    linarith
  by_cases h1 : d ≤ P.L0
  · rw [show P.Fd d = 1 by unfold Fd; simp [h1], mul_one]
    exact le_trans (P.Fd_le_one _) (Real.one_le_rpow hbase hα)
  · push Not at h1
    have hd : 0 < d := by linarith
    rw [P.Fd_of_gt h1]
    by_cases h2 : d - s ≤ P.L0
    · rw [show P.Fd (d - s) = 1 by unfold Fd; simp [h2]]
      rw [← mul_rpow (by linarith) (by positivity)]
      apply Real.one_le_rpow _ hα
      rw [mul_div_assoc', le_div_iff₀ hd, one_mul]
      have : (1 + 2 * s / P.L0) * P.L0 = P.L0 + 2 * s := by field_simp
      rw [this]; linarith
    · push Not at h2
      have hds : 0 < d - s := by linarith
      rw [P.Fd_of_gt h2, ← mul_rpow (by linarith) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ hα
      rw [div_le_iff₀ hds]
      have : (1 + 2 * s / P.L0) * (P.L0 / d) * (d - s) =
          P.L0 * ((1 + 2 * s / P.L0) * (d - s) / d) := by field_simp
      rw [this]
      have key : d ≤ (1 + 2 * s / P.L0) * (d - s) := by
        have : (1 + 2 * s / P.L0) * (d - s) = d - s + 2 * s * (d - s) / P.L0 := by
          field_simp
        rw [this]
        have : s ≤ 2 * s * (d - s) / P.L0 := by
          rw [le_div_iff₀ hL]
          nlinarith
        linarith
      have : 1 ≤ (1 + 2 * s / P.L0) * (d - s) / d := by rw [le_div_iff₀ hd]; linarith
      nlinarith

/-- Halving: `Fd(d/2) ≤ 2^α Fd(d)`. -/
lemma Fd_half (d : ℝ) : P.Fd (d / 2) ≤ 2 ^ P.α * P.Fd d := by
  have hL := P.L0_pos
  have hα : 0 ≤ P.α := by linarith [P.hα]
  by_cases h1 : d ≤ P.L0
  · rw [show P.Fd d = 1 by unfold Fd; simp [h1], mul_one]
    exact le_trans (P.Fd_le_one _) (Real.one_le_rpow (by norm_num) hα)
  · push Not at h1
    have hd : 0 < d := by linarith
    rw [P.Fd_of_gt h1]
    by_cases h2 : d / 2 ≤ P.L0
    · rw [show P.Fd (d / 2) = 1 by unfold Fd; simp [h2], ← mul_rpow (by norm_num) (by positivity)]
      apply Real.one_le_rpow _ hα
      rw [mul_div_assoc', le_div_iff₀ hd]; linarith
    · push Not at h2
      rw [P.Fd_of_gt h2, ← mul_rpow (by norm_num) (by positivity)]
      apply le_of_eq; congr 1; field_simp

/-- Lower bound: if `d ≤ D` with `D ≥ L₀`, then `(L₀/D)^α ≤ Fd(d)`. -/
lemma Fd_lower {d D : ℝ} (hdD : d ≤ D) (hD : P.L0 ≤ D) : (P.L0 / D) ^ P.α ≤ P.Fd d := by
  have hL := P.L0_pos
  calc (P.L0 / D) ^ P.α ≤ P.Fd D := by
        unfold Fd; split_ifs with h
        · apply Real.rpow_le_one (div_nonneg hL.le (by linarith))
          · rw [div_le_one (by linarith)]; exact hD
          · linarith [P.hα]
        · exact le_rfl
    _ ≤ P.Fd d := P.Fd_anti hdD

/-- Sum of the kernel over distances. -/
lemma sum_Fd_nat (n : ℕ) (s : Finset ℕ) :
    ∑ k ∈ s, P.Fd ((k : ℝ) - n) ≤ n + P.L0 + 1 + P.L0 / (P.α - 1) := by
  have hα1 : 1 < P.α := by linarith [P.hα]
  have hL := P.L0_pos
  have hN0 : 1 ≤ P.N0 := by
    have := P.one_le_L0; unfold L0 at this; exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => k ≤ n + P.N0)]
  have h1 : ∑ k ∈ s.filter (fun k => k ≤ n + P.N0), P.Fd ((k : ℝ) - n) ≤ n + P.L0 + 1 := by
    calc _ ≤ ∑ _k ∈ s.filter (fun k => k ≤ n + P.N0), (1 : ℝ) :=
          Finset.sum_le_sum (fun k _ => P.Fd_le_one _)
      _ = (s.filter (fun k => k ≤ n + P.N0)).card := by simp
      _ ≤ (Finset.range (n + P.N0 + 1)).card := by
          gcongr
          intro k hk; simp only [Finset.mem_filter] at hk; simp only [Finset.mem_range]; omega
      _ = n + P.L0 + 1 := by simp [L0]
  have h2 : ∑ k ∈ s.filter (fun k => ¬ k ≤ n + P.N0), P.Fd ((k : ℝ) - n) ≤ P.L0 / (P.α - 1) := by
    have hterm : ∀ k ∈ s.filter (fun k => ¬ k ≤ n + P.N0),
        P.Fd ((k : ℝ) - n) = P.L0 ^ P.α * (((k - n : ℕ) : ℝ) ^ (-P.α)) := by
      intro k hk
      simp only [Finset.mem_filter, not_le] at hk
      have hkn : n ≤ k := by omega
      have hcast : (((k - n : ℕ) : ℝ)) = (k : ℝ) - n := by push_cast [hkn]; ring
      have hgt : P.L0 < (k : ℝ) - n := by
        unfold L0; rw [← hcast]; exact_mod_cast (by omega : P.N0 < k - n)
      rw [P.Fd_of_gt hgt, hcast, div_rpow hL.le (by linarith), rpow_neg (by linarith)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [← Finset.sum_image (f := fun j : ℕ => ((j : ℕ) : ℝ) ^ (-P.α)) (g := fun k => k - n)]
    · have ht := Model.nat_tail hα1 P.N0 hN0
        ((s.filter (fun k => ¬ k ≤ n + P.N0)).image (fun k => k - n))
      have hsame : ∑ j ∈ (s.filter (fun k => ¬ k ≤ n + P.N0)).image (fun k => k - n),
          ((j : ℕ) : ℝ) ^ (-P.α) = ∑ j ∈ (s.filter (fun k => ¬ k ≤ n + P.N0)).image
            (fun k => k - n), (if P.N0 < j then (j : ℝ) ^ (-P.α) else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        simp only [Finset.mem_filter, not_le] at hk
        have : P.N0 < k - n := by omega
        simp [this]
      rw [hsame]
      calc P.L0 ^ P.α * _ ≤ P.L0 ^ P.α * ((P.N0 : ℝ) ^ (1 - P.α) / (P.α - 1)) := by
            gcongr
        _ = P.L0 / (P.α - 1) := by
            unfold L0
            rw [mul_div_assoc', ← rpow_add (by exact_mod_cast hN0)]
            simp
    · intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, not_le] at ha hb
      simp only at hab; omega
  linarith

/-- Sum of the kernel over sites. -/
lemma sum_Fd_sites (y : ℤ) (n : ℕ) (W : Finset ℤ) :
    ∑ w ∈ W, P.Fd (|(w : ℝ) - y| - n) ≤ 2 * (n + P.L0 + 1 + P.L0 / (P.α - 1)) := by
  have h := sum_sites_le (fun k => P.Fd ((k : ℝ) - n)) _ (fun s => P.sum_Fd_nat n s) y W
  simpa [nd_cast] using h

end Scale

end TwoBody
