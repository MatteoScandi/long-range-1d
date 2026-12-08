/-
# Theorem `thm:analyticity`, first step: the real free energy exists (Fekete)

The notes show, with the QBP operator, that `a_k = log Z_k(β₀, λ)` satisfies
`a_{m+n} ≤ a_m + a_n + 2 log K_λ`.  Fekete's lemma then gives the limit of `a_k / k`.
A linear lower bound `a_k ≥ -c k` is also needed.  Physically
`Z_k ≥ d^k e^{-β₀ ‖H_k + Ψ_k‖}`, and the norm is linear in `k` because `F₁ < ∞` and
`∑ r ‖ψ_{0,r}‖ < ∞`.

`free_energy_real` uses Mathlib's `Subadditive.tendsto_lim`.  `limit_along_blocks` passes to
the subsequence of volumes `|Λ_n| = n(L+M) + M` used in the block decomposition.
-/
import Mathlib.Analysis.Subadditive

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Filter Topology

namespace Analytic.Fekete

theorem free_energy_real (a : ℕ → ℝ) (K c : ℝ) (hsub : ∀ m n, a (m + n) ≤ a m + a n + K)
    (hlow : ∀ n, -c * n ≤ a n) : ∃ φ, Tendsto (fun n => a n / n) atTop (𝓝 φ) := by
  set b : ℕ → ℝ := fun n => a n + K
  have hb : Subadditive b := fun m n => by simp only [b]; linarith [hsub m n]
  have hbdd : BddBelow (Set.range fun n => b n / n) := by
    refine ⟨-|c| - |K|, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; linarith [abs_nonneg c, abs_nonneg K]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      simp only [b]
      have h1 := hlow n
      have : -c * n ≥ -|c| * n := by nlinarith [le_abs_self c]
      have : K ≥ -|K| * n := by nlinarith [neg_abs_le K, abs_nonneg K]
      nlinarith
  refine ⟨hb.lim, ?_⟩
  have h1 := hb.tendsto_lim hbdd
  have h2 : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  simp only [b, add_div]; ring

/-- Along the block volumes `k_n = n p + q` (with `p = L + M`, `q = M`):
`a(k_n)/n → p φ`. -/
theorem limit_along_blocks (a : ℕ → ℝ) (φ : ℝ) (h : Tendsto (fun n => a n / n) atTop (𝓝 φ))
    (p q : ℕ) (hp : 0 < p) :
    Tendsto (fun n : ℕ => a (n * p + q) / n) atTop (𝓝 (p * φ)) := by
  have hk : Tendsto (fun n : ℕ => n * p + q) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right_of_le (Nat.le_mul_of_pos_right n hp)) tendsto_id
  have h1 := h.comp hk
  have h2 : Tendsto (fun n : ℕ => ((n * p + q : ℕ) : ℝ) / n) atTop (𝓝 (p : ℝ)) := by
    have : Tendsto (fun n : ℕ => (p : ℝ) + q / (n : ℝ)) atTop (𝓝 ((p : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    push_cast; field_simp
  have := h1.mul h2
  rw [mul_comm] at this
  refine this.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have h0 : ((n * p + q : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n * p + q := by have := Nat.mul_pos (show 0 < n by omega) hp; omega
    exact_mod_cast this.ne'
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [Function.comp_apply]
  field_simp

end Analytic.Fekete
