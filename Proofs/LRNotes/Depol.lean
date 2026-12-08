import LiebRobinson

/-!
# Depolarizing maps and the telescoping estimate

`E y` plays the role of the single-site depolarizing map `𝔼_y[C] = ∫ U_y C U_y^† dU_y`.
Only the following properties are used; `LRNotes/Haar.lean` shows that any average over
unitaries localized at `y` has them.
-/

open LiebRobinson

noncomputable section

namespace LRNotes

variable {𝔄 : Type*} [CStarAlgebra 𝔄]

/-- A family of single-site depolarizing maps, for single-site sets `L y`. -/
structure Depol (L : ℤ → Set 𝔄) where
  E : ℤ → 𝔄 → 𝔄
  map_sub : ∀ y C D, E y (C - D) = E y C - E y D
  contr : ∀ y C, ‖E y C‖ ≤ ‖C‖
  close : ∀ y C (ε : ℝ), 0 ≤ ε → (∀ u ∈ L y, ‖comm u C‖ ≤ ε * ‖u‖) → ‖E y C - C‖ ≤ ε
  left : ∀ y y' u C, y ≠ y' → u ∈ L y' → E y (u * C) = u * E y C
  right : ∀ y y' u C, y ≠ y' → u ∈ L y' → E y (C * u) = E y C * u

namespace Depol

variable {L : ℤ → Set 𝔄} (D : Depol L)

/-- `seq [y_k, …, y_1] = 𝔼_{y_k} ∘ ⋯ ∘ 𝔼_{y_1}`. -/
def seq : List ℤ → 𝔄 → 𝔄
  | [], C => C
  | y :: ys, C => D.E y (seq ys C)

lemma seq_contr (ys : List ℤ) (C : 𝔄) : ‖D.seq ys C‖ ≤ ‖C‖ := by
  induction ys with
  | nil => simp [seq]
  | cons y ys ih => exact le_trans (D.contr _ _) ih

lemma comm_E {y y' : ℤ} (h : y ≠ y') {u : 𝔄} (hu : u ∈ L y') (C : 𝔄) :
    comm u (D.E y C) = D.E y (comm u C) := by
  unfold LiebRobinson.comm; rw [D.map_sub, D.left y y' u C h hu, D.right y y' u C h hu]

lemma comm_seq (ys : List ℤ) {y' : ℤ} (h : y' ∉ ys) {u : 𝔄} (hu : u ∈ L y') (C : 𝔄) :
    comm u (D.seq ys C) = D.seq ys (comm u C) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [seq]
    rw [D.comm_E (Ne.symm h.1) hu, ih h.2]

/-- **Telescoping.** If `C` almost commutes with every site of `ys`, then
`‖𝔼_{y_k} ∘ ⋯ ∘ 𝔼_{y_1} C − C‖ ≤ Σ_n ε_{y_n}`. -/
theorem telescope (ys : List ℤ) (hnd : ys.Nodup) (C : 𝔄) (ε : ℤ → ℝ) (hε : ∀ y, 0 ≤ ε y)
    (hC : ∀ y ∈ ys, ∀ u ∈ L y, ‖comm u C‖ ≤ ε y * ‖u‖) :
    ‖D.seq ys C - C‖ ≤ (ys.map ε).sum := by
  induction ys with
  | nil => simp [seq]
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun z hz => hC z (List.mem_cons_of_mem _ hz))
    have h1 : ‖D.E y (D.seq ys C) - D.seq ys C‖ ≤ ε y := by
      apply D.close _ _ _ (hε y)
      intro u hu
      rw [D.comm_seq ys hnd.1 hu]
      exact le_trans (D.seq_contr _ _) (hC y (by simp) u hu)
    simp only [seq, List.map_cons, List.sum_cons]
    calc ‖D.E y (D.seq ys C) - C‖
        = ‖(D.E y (D.seq ys C) - D.seq ys C) + (D.seq ys C - C)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 ih'

lemma seq_sub_le_two (ys : List ℤ) (C : 𝔄) : ‖D.seq ys C - C‖ ≤ 2 * ‖C‖ := by
  calc ‖D.seq ys C - C‖ ≤ ‖D.seq ys C‖ + ‖C‖ := norm_sub_le _ _
    _ ≤ 2 * ‖C‖ := by linarith [D.seq_contr ys C]

/-- Distance on `ℤ`, as a natural number. -/
def nd (x z : ℤ) : ℕ := (x - z).natAbs

lemma nd_symm (x z : ℤ) : nd x z = nd z x := by unfold nd; omega

lemma nd_cast (x z : ℤ) : ((nd x z : ℕ) : ℝ) = |(z : ℝ) - x| := by
  unfold nd
  rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact abs_sub_comm _ _

/-- The conditional expectation `𝔼_{B_r(x)}` in the finite volume `Λ`: depolarize, one site at a
time, every site of `Λ` at distance `> r` from `x`. -/
def EB (Λ : Finset ℤ) (x : ℤ) (r : ℕ) : 𝔄 → 𝔄 :=
  D.seq (Λ.filter (fun y => r < nd x y)).toList

/-- `‖𝔼_{B_r(x)} C − C‖ ≤ Σ_{y ∈ Λ, d(x,y) > r} ε_y`. -/
theorem EB_sub_le (Λ : Finset ℤ) (x : ℤ) (r : ℕ) (C : 𝔄) (ε : ℤ → ℝ) (hε : ∀ y, 0 ≤ ε y)
    (hC : ∀ y, r < nd x y → ∀ u ∈ L y, ‖comm u C‖ ≤ ε y * ‖u‖) :
    ‖D.EB Λ x r C - C‖ ≤ ∑ y ∈ Λ.filter (fun y => r < nd x y), ε y := by
  unfold EB
  rw [← Finset.sum_map_toList]
  apply D.telescope _ (Finset.nodup_toList _) C ε hε
  intro y hy u hu
  rw [Finset.mem_toList, Finset.mem_filter] at hy
  exact hC y hy.2 u hu

end Depol

end LRNotes
