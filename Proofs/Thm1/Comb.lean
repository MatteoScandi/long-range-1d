import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theorem 5, part I: the dominating activation process

All weights live in `ℝ≥0∞`, so every `tsum` exists and Fubini-type
rearrangements are free.  The parameter `p = e^{-ξ} ∈ [0,1)` is fixed;
`σ = 1/(1-p)`, `q = 2σ` (the paper's `q_ξ`), `c = q σ = q²/2`.
-/

open scoped ENNReal NNReal BigOperators
open Finset

namespace Thm1

noncomputable section

variable (p : ℝ≥0)

/-- `σ = 1/(1-p) = ∑_{n ≥ 0} p^n`. -/
def σ : ℝ≥0 := (1 - p)⁻¹

/-- The paper's `q_ξ = 2/(1-p)`. -/
def q : ℝ≥0 := 2 * σ p

/-- The activation weight `v(x,S) = q p^{d(x,S)-1}`, written as a supremum
(which equals the value at the nearest point since `p ≤ 1`). -/
def v (x : ℤ) (S : Finset ℤ) : ℝ≥0∞ :=
  S.sup (fun y => ((q p * p ^ ((x - y).natAbs - 1) : ℝ≥0) : ℝ≥0∞))

/-- One activation step inside the region `Ω`. -/
def step (Ω : Set ℤ) (S : Finset ℤ) (f : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, (Ω \ (S : Set ℤ)).indicator (fun x => v p x S * f x) x

/-- Weighted sum of activation-only trajectories of `k` steps, starting
from the active set `S`, inserting only points of `Ω`. -/
def Act (Ω : Set ℤ) : ℕ → Finset ℤ → ℝ≥0∞
  | 0, _ => 1
  | k + 1, S => step p Ω S (fun x => Act Ω k (insert x S))

@[simp] lemma Act_zero (Ω : Set ℤ) (S : Finset ℤ) : Act p Ω 0 S = 1 := rfl

lemma Act_succ (Ω : Set ℤ) (k : ℕ) (S : Finset ℤ) :
    Act p Ω (k + 1) S = step p Ω S (fun x => Act p Ω k (insert x S)) := rfl

/-! ### Elementary properties of `step` -/

section step

variable {p}

lemma step_mono {Ω : Set ℤ} {S : Finset ℤ} {f g : ℤ → ℝ≥0∞}
    (h : ∀ x ∈ Ω, x ∉ S → f x ≤ g x) : step p Ω S f ≤ step p Ω S g := by
  unfold step
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ Ω \ (S : Set ℤ)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact mul_le_mul_right (h x hx.1 hx.2) _
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

lemma step_add (Ω : Set ℤ) (S : Finset ℤ) (f g : ℤ → ℝ≥0∞) :
    step p Ω S (fun x => f x + g x) = step p Ω S f + step p Ω S g := by
  unfold step
  rw [← ENNReal.tsum_add]
  congr 1; funext x
  by_cases hx : x ∈ Ω \ (S : Set ℤ)
  · simp only [Set.indicator_of_mem hx, mul_add]
  · simp only [Set.indicator_of_notMem hx, add_zero]

lemma step_zero (Ω : Set ℤ) (S : Finset ℤ) : step p Ω S (fun _ => 0) = 0 := by
  unfold step
  simp

lemma step_sum {ι : Type*} (s : Finset ι) (Ω : Set ℤ) (S : Finset ℤ) (f : ι → ℤ → ℝ≥0∞) :
    step p Ω S (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, step p Ω S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using step_zero (p := p) Ω S
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [step_add, ih]

lemma step_mul_right (Ω : Set ℤ) (S : Finset ℤ) (f : ℤ → ℝ≥0∞) (c : ℝ≥0∞) :
    step p Ω S (fun x => f x * c) = step p Ω S f * c := by
  unfold step
  rw [← ENNReal.tsum_mul_right]
  congr 1; funext x
  by_cases hx : x ∈ Ω \ (S : Set ℤ)
  · simp only [Set.indicator_of_mem hx, mul_assoc]
  · simp only [Set.indicator_of_notMem hx, zero_mul]

lemma step_mul_left (Ω : Set ℤ) (S : Finset ℤ) (f : ℤ → ℝ≥0∞) (c : ℝ≥0∞) :
    step p Ω S (fun x => c * f x) = c * step p Ω S f := by
  simp_rw [mul_comm c]
  exact step_mul_right Ω S f c

lemma step_congr_region {Ω Ω' : Set ℤ} {S : Finset ℤ}
    (h : ∀ x, x ∉ S → (x ∈ Ω ↔ x ∈ Ω')) (f : ℤ → ℝ≥0∞) :
    step p Ω S f = step p Ω' S f := by
  unfold step
  congr 1; funext x
  have : x ∈ Ω \ (S : Set ℤ) ↔ x ∈ Ω' \ (S : Set ℤ) := by
    simp only [Set.mem_sdiff, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(h x h2).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h x h2).2 h1, h2⟩
  by_cases hx : x ∈ Ω \ (S : Set ℤ)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (this.1 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (this.2 h'))]

lemma step_region_mono {Ω Ω' : Set ℤ} (h : Ω ⊆ Ω') (S : Finset ℤ) (f : ℤ → ℝ≥0∞) :
    step p Ω S f ≤ step p Ω' S f := by
  unfold step
  refine ENNReal.tsum_le_tsum fun x => ?_
  exact Set.indicator_le_indicator_of_subset (Set.sdiff_subset_sdiff_left h) (fun _ => zero_le) x

end step

/-! ### Elementary properties of `Act` -/

section Act

variable {p}

lemma Act_congr_region' {Ω Ω' : Set ℤ} :
    ∀ (k : ℕ) (S : Finset ℤ), (∀ x, x ∉ S → (x ∈ Ω ↔ x ∈ Ω')) →
      Act p Ω k S = Act p Ω' k S := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro S h
    rw [Act_succ, Act_succ, step_congr_region h]
    congr 1; funext x
    exact ih _ (fun y hy => h y (fun hyS => hy (Finset.mem_insert_of_mem hyS)))

lemma Act_region_mono {Ω Ω' : Set ℤ} (hΩ : Ω ⊆ Ω') :
    ∀ (k : ℕ) (S : Finset ℤ), Act p Ω k S ≤ Act p Ω' k S := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro S
    rw [Act_succ, Act_succ]
    exact (step_mono (fun x _ _ => ih _)).trans (step_region_mono hΩ _ _)

/-- Invariance of everything under isometries of `ℤ`. -/
lemma v_iso (φ : ℤ ≃ ℤ) (hφ : ∀ x y, (φ x - φ y).natAbs = (x - y).natAbs)
    (x : ℤ) (S : Finset ℤ) : v p (φ x) (S.map φ.toEmbedding) = v p x S := by
  unfold v
  rw [Finset.sup_map]
  congr 1; funext y
  simp [hφ]

lemma Act_iso (φ : ℤ ≃ ℤ) (hφ : ∀ x y, (φ x - φ y).natAbs = (x - y).natAbs) (Ω : Set ℤ) :
    ∀ (k : ℕ) (S : Finset ℤ), Act p (φ '' Ω) k (S.map φ.toEmbedding) = Act p Ω k S := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro S
    rw [Act_succ, Act_succ]
    unfold step
    rw [← φ.tsum_eq]
    congr 1; funext x
    have hmem : φ x ∈ φ '' Ω \ ((S.map φ.toEmbedding : Finset ℤ) : Set ℤ) ↔
        x ∈ Ω \ (S : Set ℤ) := by
      simp [Set.mem_sdiff]
    by_cases hx : x ∈ Ω \ (S : Set ℤ)
    · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
      simp only
      rw [v_iso φ hφ, ← ih (insert x S), Finset.map_insert]
      rfl
    · rw [Set.indicator_of_notMem (fun h => hx (hmem.1 h)), Set.indicator_of_notMem hx]

/-- On a finite region, at most `|Ω \ S|` activations are possible. -/
lemma Act_eq_zero {Ω : Set ℤ} (hΩ : Ω.Finite) :
    ∀ (k : ℕ) (S : Finset ℤ), (Ω \ (S : Set ℤ)).ncard < k → Act p Ω k S = 0 := by
  intro k
  induction k with
  | zero => intro S h; omega
  | succ k ih =>
    intro S h
    rw [Act_succ]
    unfold step
    refine ENNReal.tsum_eq_zero.2 fun x => ?_
    by_cases hx : x ∈ Ω \ (S : Set ℤ)
    · rw [Set.indicator_of_mem hx]
      have hfin : (Ω \ (S : Set ℤ)).Finite := hΩ.sdiff
      have : (Ω \ ((insert x S : Finset ℤ) : Set ℤ)) = (Ω \ (S : Set ℤ)) \ {x} := by
        ext y; simp [Finset.coe_insert]; tauto
      have hc : (Ω \ ((insert x S : Finset ℤ) : Set ℤ)).ncard < k := by
        have hpos : 0 < (Ω \ (S : Set ℤ)).ncard := (Set.ncard_pos hfin).2 ⟨x, hx⟩
        rw [this, Set.ncard_sdiff_singleton_of_mem hx]
        omega
      simp [ih _ hc]
    · rw [Set.indicator_of_notMem hx]

end Act

/-! ### A Pascal-type recombination -/

lemma pascal (h : ℕ → ℕ → ℝ≥0∞) (k : ℕ) :
    ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * h (j + 1) (k - j) +
      ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * h j (k - j + 1) =
    ∑ j ∈ range (k + 2), ((k + 1).choose j : ℝ≥0∞) * h j (k + 1 - j) := by
  rw [Finset.sum_range_succ' _ (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  have h1 : ∀ i ∈ range (k + 1), ((k.choose i : ℝ≥0∞)) * h (i + 1) (k + 1 - (i + 1)) =
      (k.choose i : ℝ≥0∞) * h (i + 1) (k - i) := by
    intro i _; congr 2; omega
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_range_succ' (fun j => (k.choose j : ℝ≥0∞) * h j (k - j + 1))]
  rw [Finset.sum_range_succ (fun i => ((k.choose (i + 1) : ℕ) : ℝ≥0∞) * h (i + 1) (k + 1 - (i + 1)))]
  simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero, Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.sub_zero]
  have h2 : ∀ i ∈ range k, ((k.choose (i + 1) : ℕ) : ℝ≥0∞) * h (i + 1) (k - (i + 1) + 1) =
      ((k.choose (i + 1) : ℕ) : ℝ≥0∞) * h (i + 1) (k + 1 - (i + 1)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    congr 2; omega
  rw [Finset.sum_congr rfl h2]
  ring

/-! ### The splitting lemma -/

section split

variable {p}

/-- Generic splitting of the activation process into two independent
sub-processes, under an invariant `P` and a pointwise domination of the
activation weights. -/
theorem split_le (Ω Ω₁ Ω₂ : Set ℤ) (P : Finset ℤ → Finset ℤ → Prop)
    (hP₁ : ∀ S₁ S₂ x, P S₁ S₂ → x ∈ Ω₁ → x ∉ S₁ → P (insert x S₁) S₂)
    (hP₂ : ∀ S₁ S₂ x, P S₁ S₂ → x ∈ Ω₂ → x ∉ S₂ → P S₁ (insert x S₂))
    (hv : ∀ S₁ S₂ x, P S₁ S₂ → x ∈ Ω → x ∉ S₁ → x ∉ S₂ →
      v p x (S₁ ∪ S₂) ≤ (Ω₁ \ (S₁ : Set ℤ)).indicator (fun x => v p x S₁) x +
        (Ω₂ \ (S₂ : Set ℤ)).indicator (fun x => v p x S₂) x) :
    ∀ (k : ℕ) (S₁ S₂ : Finset ℤ), P S₁ S₂ →
      Act p Ω k (S₁ ∪ S₂) ≤
        ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * (Act p Ω₁ j S₁ * Act p Ω₂ (k - j) S₂) := by
  classical
  intro k
  induction k with
  | zero => intro S₁ S₂ _; simp
  | succ k ih =>
    intro S₁ S₂ hP
    rw [Act_succ]
    -- the bound on each summand
    have key : ∀ x, (Ω \ ((S₁ ∪ S₂ : Finset ℤ) : Set ℤ)).indicator
        (fun x => v p x (S₁ ∪ S₂) * Act p Ω k (insert x (S₁ ∪ S₂))) x ≤
        (Ω₁ \ (S₁ : Set ℤ)).indicator (fun x => v p x S₁ *
            ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
              (Act p Ω₁ j (insert x S₁) * Act p Ω₂ (k - j) S₂)) x +
        (Ω₂ \ (S₂ : Set ℤ)).indicator (fun x => v p x S₂ *
            ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
              (Act p Ω₁ j S₁ * Act p Ω₂ (k - j) (insert x S₂))) x := by
      intro x
      by_cases hx : x ∈ Ω \ ((S₁ ∪ S₂ : Finset ℤ) : Set ℤ)
      · rw [Set.indicator_of_mem hx]
        simp only [Set.mem_sdiff, Finset.coe_union, Set.mem_union, Finset.mem_coe,
          not_or] at hx
        obtain ⟨hxΩ, hx1, hx2⟩ := hx
        have hvx := hv S₁ S₂ x hP hxΩ hx1 hx2
        calc v p x (S₁ ∪ S₂) * Act p Ω k (insert x (S₁ ∪ S₂))
            ≤ ((Ω₁ \ (S₁ : Set ℤ)).indicator (fun x => v p x S₁) x +
                (Ω₂ \ (S₂ : Set ℤ)).indicator (fun x => v p x S₂) x) *
                Act p Ω k (insert x (S₁ ∪ S₂)) := mul_le_mul_left hvx _
          _ = (Ω₁ \ (S₁ : Set ℤ)).indicator (fun x => v p x S₁) x *
                Act p Ω k (insert x S₁ ∪ S₂) +
              (Ω₂ \ (S₂ : Set ℤ)).indicator (fun x => v p x S₂) x *
                Act p Ω k (S₁ ∪ insert x S₂) := by
              rw [add_mul, Finset.insert_union, Finset.union_insert]
          _ ≤ _ := by
              gcongr
              · by_cases h1 : x ∈ Ω₁ \ (S₁ : Set ℤ)
                · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1]
                  exact mul_le_mul_right (ih _ _ (hP₁ S₁ S₂ x hP h1.1 h1.2)) _
                · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, zero_mul]
              · by_cases h2 : x ∈ Ω₂ \ (S₂ : Set ℤ)
                · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]
                  exact mul_le_mul_right (ih _ _ (hP₂ S₁ S₂ x hP h2.1 h2.2)) _
                · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2, zero_mul]
      · rw [Set.indicator_of_notMem hx]; exact zero_le
    calc step p Ω (S₁ ∪ S₂) (fun x => Act p Ω k (insert x (S₁ ∪ S₂)))
        ≤ ∑' x, ((Ω₁ \ (S₁ : Set ℤ)).indicator (fun x => v p x S₁ *
            ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
              (Act p Ω₁ j (insert x S₁) * Act p Ω₂ (k - j) S₂)) x +
          (Ω₂ \ (S₂ : Set ℤ)).indicator (fun x => v p x S₂ *
            ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
              (Act p Ω₁ j S₁ * Act p Ω₂ (k - j) (insert x S₂))) x) :=
          ENNReal.tsum_le_tsum key
      _ = step p Ω₁ S₁ (fun x => ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
              (Act p Ω₁ j (insert x S₁) * Act p Ω₂ (k - j) S₂)) +
          step p Ω₂ S₂ (fun x => ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) *
              (Act p Ω₁ j S₁ * Act p Ω₂ (k - j) (insert x S₂))) := by
          rw [ENNReal.tsum_add]; rfl
      _ = ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * (Act p Ω₁ (j + 1) S₁ * Act p Ω₂ (k - j) S₂) +
          ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * (Act p Ω₁ j S₁ * Act p Ω₂ (k - j + 1) S₂) := by
          rw [step_sum, step_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [step_mul_left, step_mul_right, Act_succ]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [step_mul_left, step_mul_left, Act_succ]
      _ = _ := pascal (fun i l => Act p Ω₁ i S₁ * Act p Ω₂ l S₂) k

end split

end

end Thm1
