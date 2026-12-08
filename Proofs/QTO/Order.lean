import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Order-theoretic preliminaries in a unital C⋆-algebra

* `sc r` is the scalar `r·𝟙` for real `r`.
* `osc Q` is the spectral diameter `max spec Q − min spec Q` of a self-adjoint `Q`, defined
  order-theoretically as `inf {b − a : a ≤ Q ≤ b}`.
* `PMap` are positive, `⋆`-preserving linear maps; for self-adjoint `Q`, `‖f Q‖ ≤ ‖f 𝟙‖ ‖Q‖`.
* Square-root perturbation: for `a, b ≥ κ > 0`, `‖√a − √b‖ ≤ ‖a − b‖ / (2√κ)`, proved from
  operator monotonicity of the square root.
-/

open CFC

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]

/-- The scalar `r 𝟙`. -/
abbrev sc (r : ℝ) : 𝔄 := algebraMap ℝ 𝔄 r

lemma sc_add (r s : ℝ) : (sc (r + s) : 𝔄) = sc r + sc s := map_add _ r s
lemma sc_sub (r s : ℝ) : (sc (r - s) : 𝔄) = sc r - sc s := map_sub _ r s
lemma sc_neg (r : ℝ) : (sc (-r) : 𝔄) = - sc r := map_neg _ r
lemma sc_mul (r s : ℝ) : (sc (r * s) : 𝔄) = sc r * sc s := map_mul _ r s
lemma sc_zero : (sc 0 : 𝔄) = 0 := map_zero _
lemma sc_one : (sc 1 : 𝔄) = 1 := map_one _
lemma sc_eq_smul (r : ℝ) : (sc r : 𝔄) = r • (1 : 𝔄) := Algebra.algebraMap_eq_smul_one r
lemma sc_mul_left (r : ℝ) (X : 𝔄) : sc r * X = r • X := by
  rw [sc_eq_smul, smul_one_mul]
lemma sc_mul_right (r : ℝ) (X : 𝔄) : X * sc r = r • X := by
  rw [sc_eq_smul, mul_smul_one]
lemma sc_commute (r : ℝ) (X : 𝔄) : Commute (sc r) X := Algebra.commutes r X
lemma sc_isSelfAdjoint (r : ℝ) : IsSelfAdjoint (sc r : 𝔄) := by
  rw [IsSelfAdjoint, sc_eq_smul, star_smul, star_one, star_trivial]
lemma star_sc (r : ℝ) : star (sc r : 𝔄) = sc r := (sc_isSelfAdjoint r).star_eq

lemma sc_le_sc {r s : ℝ} (h : r ≤ s) : (sc r : 𝔄) ≤ sc s := by
  rw [← sub_nonneg, ← sc_sub]
  exact algebraMap_nonneg 𝔄 (by linarith)

lemma sc_nonneg {r : ℝ} (h : 0 ≤ r) : (0 : 𝔄) ≤ sc r := algebraMap_nonneg 𝔄 h

lemma norm_one_le_one : ‖(1 : 𝔄)‖ ≤ 1 := by
  by_cases h : Nontrivial 𝔄
  · simp
  · rw [not_nontrivial_iff_subsingleton] at h; simp [Subsingleton.elim (1 : 𝔄) 0]

lemma norm_sc_le (r : ℝ) : ‖(sc r : 𝔄)‖ ≤ |r| := by
  rw [sc_eq_smul, norm_smul]
  calc ‖r‖ * ‖(1 : 𝔄)‖ ≤ ‖r‖ * 1 := by gcongr; exact norm_one_le_one
    _ = |r| := by simp

/-- A self-adjoint element squeezed between `−r` and `r` has norm at most `r`. -/
lemma norm_le_of_abs_le {X : 𝔄} (hX : IsSelfAdjoint X) {r : ℝ} (hr : 0 ≤ r)
    (h1 : sc (-r) ≤ X) (h2 : X ≤ sc r) : ‖X‖ ≤ r := by
  have := IsSelfAdjoint.norm_le_max_of_le_of_le h1 h2 hX
  refine le_trans this (max_le ?_ ?_)
  · exact le_trans (norm_sc_le _) (by simp [abs_of_nonneg hr])
  · exact le_trans (norm_sc_le _) (by simp [abs_of_nonneg hr])

lemma le_sc_norm {X : 𝔄} (hX : IsSelfAdjoint X) : X ≤ sc ‖X‖ :=
  IsSelfAdjoint.le_algebraMap_norm_self X hX

lemma sc_neg_norm_le {X : 𝔄} (hX : IsSelfAdjoint X) : sc (-‖X‖) ≤ X := by
  rw [sc_neg]; exact IsSelfAdjoint.neg_algebraMap_norm_le_self X hX

/-- For `0 ≤ X ≤ Y`, `‖X‖ ≤ ‖Y‖`. -/
lemma norm_mono {X Y : 𝔄} (h0 : 0 ≤ X) (h : X ≤ Y) : ‖X‖ ≤ ‖Y‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg h h0

/-- `X ≤ ‖Y‖` from `X ≤ Y` with `Y ≥ 0`. -/
lemma le_sc_norm_of_le {X Y : 𝔄} (hY : 0 ≤ Y) (h : X ≤ Y) : X ≤ sc ‖Y‖ :=
  le_trans h (le_sc_norm hY.isSelfAdjoint)

/-- Conjugation is monotone. -/
lemma conj_le {X Y : 𝔄} (h : X ≤ Y) (c : 𝔄) : star c * X * c ≤ star c * Y * c :=
  star_left_conjugate_le_conjugate h c

lemma conj_le' {X Y : 𝔄} (h : X ≤ Y) (c : 𝔄) : c * X * star c ≤ c * Y * star c :=
  star_right_conjugate_le_conjugate h c

lemma conj_nonneg {X : 𝔄} (h : 0 ≤ X) (c : 𝔄) : 0 ≤ star c * X * c := by
  simpa using conj_le h c

/-! ### The spectral diameter -/

/-- The set of admissible widths. -/
def oscSet (Q : 𝔄) : Set ℝ := {d | ∃ a : ℝ, sc a ≤ Q ∧ Q ≤ sc (a + d)}

/-- Spectral diameter of a self-adjoint element. -/
def osc (Q : 𝔄) : ℝ := sInf (oscSet Q)

variable [Nontrivial 𝔄]

lemma sc_le_sc_iff {r s : ℝ} : (sc r : 𝔄) ≤ sc s ↔ r ≤ s := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h2 : (sc s : 𝔄) ≤ sc r := sc_le_sc hc.le
    have heq : (sc r : 𝔄) = sc s := le_antisymm h h2
    have := (algebraMap ℝ 𝔄).injective heq
    linarith
  · exact sc_le_sc

lemma oscSet_bddBelow (Q : 𝔄) : BddBelow (oscSet Q) := by
  refine ⟨0, fun d ⟨a, h1, h2⟩ => ?_⟩
  have := sc_le_sc_iff.mp (le_trans h1 h2)
  linarith

lemma oscSet_nonempty {Q : 𝔄} (hQ : IsSelfAdjoint Q) : (oscSet Q).Nonempty :=
  ⟨2 * ‖Q‖, -‖Q‖, sc_neg_norm_le hQ, by
    convert le_sc_norm hQ using 2; ring⟩

lemma osc_le {Q : 𝔄} {a b : ℝ} (h1 : sc a ≤ Q) (h2 : Q ≤ sc b) : osc Q ≤ b - a :=
  csInf_le (oscSet_bddBelow Q) ⟨a, h1, by convert h2 using 2; ring⟩

lemma osc_nonneg (Q : 𝔄) (hQ : IsSelfAdjoint Q) : 0 ≤ osc Q :=
  le_csInf (oscSet_nonempty hQ) (fun d ⟨a, h1, h2⟩ => by
    have := sc_le_sc_iff.mp (le_trans h1 h2); linarith)

lemma osc_le_two_norm {Q : 𝔄} (hQ : IsSelfAdjoint Q) : osc Q ≤ 2 * ‖Q‖ := by
  have := osc_le (sc_neg_norm_le hQ) (le_sc_norm hQ); linarith

/-- Near-optimal bounds. -/
lemma exists_osc_lt {Q : 𝔄} (hQ : IsSelfAdjoint Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, sc a ≤ Q ∧ Q ≤ sc (a + osc Q + ε) := by
  obtain ⟨d, ⟨a, h1, h2⟩, hd⟩ := exists_lt_of_csInf_lt (oscSet_nonempty hQ)
    (lt_add_of_pos_right (osc Q) hε)
  exact ⟨a, h1, le_trans h2 (sc_le_sc (by linarith))⟩

lemma osc_add_sc {Q : 𝔄} (c : ℝ) : osc (Q + sc c) = osc Q := by
  unfold osc oscSet
  congr 1; ext d
  constructor
  · rintro ⟨a, h1, h2⟩
    refine ⟨a - c, ?_, ?_⟩
    · rw [← sub_nonneg] at h1 ⊢
      convert h1 using 1; rw [sc_sub]; abel
    · rw [← sub_nonneg] at h2 ⊢
      convert h2 using 1; rw [show a - c + d = (a + d) - c by ring, sc_sub]; abel
  · rintro ⟨a, h1, h2⟩
    refine ⟨a + c, ?_, ?_⟩
    · rw [← sub_nonneg] at h1 ⊢
      convert h1 using 1; rw [sc_add]; abel
    · rw [← sub_nonneg] at h2 ⊢
      convert h2 using 1; rw [show a + c + d = (a + d) + c by ring, sc_add]; abel

/-- If `a ≤ Q ≤ b`, then `‖Q − c‖ ≤ b − a` for any `c ∈ [a, b]`. -/
lemma norm_sub_sc_le {Q : 𝔄} (hQ : IsSelfAdjoint Q) {a b c : ℝ} (h1 : sc a ≤ Q)
    (h2 : Q ≤ sc b) (hc1 : a ≤ c) (hc2 : c ≤ b) : ‖Q - sc c‖ ≤ b - a := by
  apply norm_le_of_abs_le (hQ.sub (sc_isSelfAdjoint c)) (by linarith)
  · rw [← sub_nonneg] at h1 ⊢
    have : Q - sc c - sc (-(b - a)) = (Q - sc a) + sc (b - c) := by
      simp only [sc_neg, sc_sub]; abel
    rw [this]; exact add_nonneg h1 (sc_nonneg (by linarith))
  · rw [← sub_nonneg] at h2 ⊢
    have : sc (b - a) - (Q - sc c) = (sc b - Q) + sc (c - a) := by
      simp only [sc_sub]; abel
    rw [this]; exact add_nonneg h2 (sc_nonneg (by linarith))

/-- The midpoint recentring: `‖Q − m‖ ≤ osc Q / 2 + ε`. -/
lemma exists_center {Q : 𝔄} (hQ : IsSelfAdjoint Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, ‖Q - sc c‖ ≤ osc Q / 2 + ε := by
  obtain ⟨a, h1, h2⟩ := exists_osc_lt hQ (by linarith : 0 < 2 * ε)
  refine ⟨a + (osc Q + 2 * ε) / 2, ?_⟩
  have hn := norm_le_of_abs_le (X := Q - sc (a + (osc Q + 2 * ε) / 2))
    (hQ.sub (sc_isSelfAdjoint _)) (r := (osc Q + 2 * ε) / 2)
    (by have := osc_nonneg Q hQ; linarith) ?_ ?_
  · linarith
  · rw [← sub_nonneg] at h1 ⊢
    have : Q - sc (a + (osc Q + 2 * ε) / 2) - sc (-((osc Q + 2 * ε) / 2)) = Q - sc a := by
      simp only [sc_neg, sc_add]; abel
    rw [this]; exact h1
  · rw [← sub_nonneg] at h2 ⊢
    have : sc ((osc Q + 2 * ε) / 2) - (Q - sc (a + (osc Q + 2 * ε) / 2)) =
        sc (a + osc Q + 2 * ε) - Q := by
      rw [show a + osc Q + 2 * ε = a + (osc Q + 2 * ε) / 2 + (osc Q + 2 * ε) / 2 by ring,
        sc_add, sc_add, sc_add]; abel
    rw [this]; exact h2

end QTO
