import Thm1.LongRange
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Theorem `nonAnalyticityT`, item 1: counting bounds

Pure counting bounds for the cluster weights `T` (from `Thm1`) and for the
weights `G` of clusters containing a long bond.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm2

open Thm1

noncomputable section

/-! ### Bonds touching a set -/

lemma side_le (Λ : Finset ℤ) (s : ℤ) (W : ℕ → ℝ≥0∞) (P : ℤ → Prop) [DecidablePred P]
    (hP : ∀ y, P y → y ≠ s) (hinj : ∀ y y', P y → P y' → (y - s).natAbs = (y' - s).natAbs → y = y') :
    ∑ y ∈ Λ, (if P y then W (y - s).natAbs else 0) ≤ ∑' r, W (r + 1) := by
  rw [← Finset.sum_filter]
  have e : ∀ y ∈ Λ.filter P, W (y - s).natAbs = W ((y - s).natAbs - 1 + 1) := by
    intro y hy
    have := hP y (Finset.mem_filter.1 hy).2
    congr 1; omega
  rw [Finset.sum_congr rfl e, ← Finset.sum_image (f := fun r => W (r + 1))
    (g := fun y => (y - s).natAbs - 1)]
  · exact ENNReal.sum_le_tsum _
  · intro y hy y' hy' h
    have h1 := hP y (Finset.mem_filter.1 hy).2
    have h2 := hP y' (Finset.mem_filter.1 hy').2
    exact hinj y y' (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hy').2 (by simp at h; omega)

/-- The bonds of `Λ` touching `S`, weighted by any `W` of the length, weigh at most
`2 |S| ∑_{r ≥ 1} W(r)`. -/
lemma bonds_le (Λ S : Finset ℤ) (W : ℕ → ℝ≥0∞) :
    ∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ (x ∈ S ∨ y ∈ S) then W (y - x).natAbs else 0) ≤
      2 * S.card * ∑' r, W (r + 1) := by
  classical
  have hpt : ∀ x y, (if x < y ∧ (x ∈ S ∨ y ∈ S) then W (y - x).natAbs else 0) ≤
      ∑ s ∈ S, ((if x = s ∧ x < y then W (y - x).natAbs else 0) +
        (if y = s ∧ x < y then W (y - x).natAbs else 0)) := by
    intro x y
    split_ifs with h
    · rcases h with ⟨hxy, hx | hy⟩
      · refine le_trans ?_ (Finset.single_le_sum (f := fun s => ((if x = s ∧ x < y then
          W (y - x).natAbs else 0) + (if y = s ∧ x < y then W (y - x).natAbs else 0)))
          (fun _ _ => zero_le) hx)
        simp [hxy]
      · refine le_trans ?_ (Finset.single_le_sum (f := fun s => ((if x = s ∧ x < y then
          W (y - x).natAbs else 0) + (if y = s ∧ x < y then W (y - x).natAbs else 0)))
          (fun _ _ => zero_le) hy)
        simp [hxy]
    · exact zero_le
  calc ∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ (x ∈ S ∨ y ∈ S) then W (y - x).natAbs else 0)
      ≤ ∑ x ∈ Λ, ∑ y ∈ Λ, ∑ s ∈ S, ((if x = s ∧ x < y then W (y - x).natAbs else 0) +
          (if y = s ∧ x < y then W (y - x).natAbs else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
    _ = ∑ s ∈ S, ∑ x ∈ Λ, ∑ y ∈ Λ, ((if x = s ∧ x < y then W (y - x).natAbs else 0) +
          (if y = s ∧ x < y then W (y - x).natAbs else 0)) := by
        symm
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ ≤ ∑ s ∈ S, (∑' r, W (r + 1) + ∑' r, W (r + 1)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        simp only [Finset.sum_add_distrib]
        refine add_le_add ?_ ?_
        · calc (∑ x ∈ Λ, ∑ y ∈ Λ, if x = s ∧ x < y then W (y - x).natAbs else 0)
              ≤ ∑ y ∈ Λ, (if s < y then W (y - s).natAbs else 0) := by
                rw [Finset.sum_comm]
                refine Finset.sum_le_sum fun y _ => ?_
                simp_rw [ite_and]
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp_all
            _ ≤ _ := side_le Λ s W _ (fun y h => by omega) (fun y y' h h' e => by omega)
        · calc (∑ x ∈ Λ, ∑ y ∈ Λ, if y = s ∧ x < y then W (y - x).natAbs else 0)
              ≤ ∑ x ∈ Λ, (if x < s then W (x - s).natAbs else 0) := by
                refine Finset.sum_le_sum fun x _ => ?_
                simp_rw [ite_and]
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp_all <;> rw [show (s - x).natAbs = (x - s).natAbs by omega]
            _ ≤ _ := side_le Λ s W _ (fun y h => by omega) (fun y y' h h' e => by omega)
    _ = 2 * S.card * ∑' r, W (r + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring


/-! ### Counting bound for the cluster weights -/

lemma card_union_pair_le {S : Finset ℤ} {x y : ℤ} (h : x ∈ S ∨ y ∈ S) :
    (S ∪ {x, y}).card ≤ S.card + 1 := by
  classical
  rcases h with hx | hy
  · calc (S ∪ {x, y}).card = (insert y S).card := by
          congr 1; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | rfl | rfl)
            · exact Or.inr h
            · exact Or.inr hx
            · exact Or.inl rfl
          · rintro (rfl | h)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl h
      _ ≤ S.card + 1 := Finset.card_insert_le _ _
  · calc (S ∪ {x, y}).card = (insert x S).card := by
          congr 1; ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | rfl | rfl)
            · exact Or.inr h
            · exact Or.inl rfl
            · exact Or.inr hy
          · rintro (rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h
      _ ≤ S.card + 1 := Finset.card_insert_le _ _

/-- `s · C(n+s, n) = (n+1) · C(n+s, n+1)`. -/
lemma choose_identity (n s : ℕ) :
    ((n + s).choose (n + 1) : ℝ≥0∞) * (n + 1) = ((n + s).choose n : ℝ≥0∞) * s := by
  have := Nat.choose_succ_right_eq (n + s) n
  rw [show n + s - n = s by omega] at this
  exact_mod_cast this

/-- **The factorial bound** `T_n(S) ≤ (2Z)^n n! C(n+|S|-1, n)`; for a single site this is the
paper's `T_n ≤ (2ζ(α))^n n!`. -/
theorem T_le_count (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (Z : ℝ≥0∞) (hZ : ∑' r, F (r + 1) ≤ Z) :
    ∀ (n : ℕ) (S : Finset ℤ), S.Nonempty →
      T Λ F n S ≤ (2 * Z) ^ n * (n ! : ℝ≥0∞) * ((n + S.card - 1).choose n : ℝ≥0∞) := by
  classical
  intro n
  induction n with
  | zero => intro S _; simp [T]
  | succ n ih =>
    intro S hS
    have hs : 1 ≤ S.card := Finset.card_pos.2 hS
    set B : ℝ≥0∞ := (2 * Z) ^ n * (n ! : ℝ≥0∞) * ((n + S.card).choose n : ℝ≥0∞)
    have hpt : ∀ x ∈ Λ, ∀ y ∈ Λ,
        (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs * T Λ F n (S ∪ {x, y}) else 0) ≤
        (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs else 0) * B := by
      intro x _ y _
      split_ifs with h
      · refine mul_le_mul_right ((ih _ (hS.mono Finset.subset_union_left)).trans ?_) _
        have hc := card_union_pair_le h.2
        refine mul_le_mul_right ?_ _
        exact_mod_cast Nat.choose_le_choose n (by omega)
      · simp
    calc T Λ F (n + 1) S
        ≤ ∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs else 0) * B :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
      _ = (∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs else 0)) * B := by
          simp only [Finset.sum_mul]
      _ ≤ (2 * S.card * Z) * B := by
          gcongr
          exact (bonds_le Λ S F).trans (mul_le_mul_right hZ _)
      _ = (2 * Z) ^ (n + 1) * ((n + 1) ! : ℝ≥0∞) * ((n + 1 + S.card - 1).choose (n + 1) : ℝ≥0∞) := by
          rw [show n + 1 + S.card - 1 = n + S.card by omega]
          have hid := choose_identity n S.card
          simp only [B, Nat.factorial_succ, Nat.cast_mul, pow_succ]
          calc 2 * (S.card : ℝ≥0∞) * Z * ((2 * Z) ^ n * (n ! : ℝ≥0∞) * ((n + S.card).choose n : ℝ≥0∞))
              = (2 * Z) ^ n * 2 * Z * (n ! : ℝ≥0∞) * (((n + S.card).choose n : ℝ≥0∞) * S.card) := by
                ring
            _ = _ := by rw [← hid]; push_cast; ring

/-- Clusters with at least one long bond: `G_{n+1}(S) ≤ 2ε|S| (2Z)^n (n+1)! C(n+|S|, n)`. -/
theorem G_le_count (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (R : ℕ) (Z ε : ℝ≥0∞)
    (hZ : ∑' r, F (r + 1) ≤ Z) (hε : ∑' r, F (r + R + 1) ≤ ε) :
    ∀ (n : ℕ) (S : Finset ℤ), S.Nonempty →
      G Λ F R (n + 1) S ≤
        2 * ε * S.card * (2 * Z) ^ n * ((n + 1) ! : ℝ≥0∞) * ((n + S.card).choose n : ℝ≥0∞) := by
  classical
  -- weight of the long bonds
  set Wl : ℕ → ℝ≥0∞ := fun r => if r ≤ R then 0 else F r
  have hWl : ∑' r, Wl (r + 1) ≤ ε := by
    refine le_trans (le_of_eq ?_) hε
    have hg : Function.Injective (fun k : ℕ => k + R) := add_left_injective R
    rw [← hg.tsum_eq]
    · congr 1; funext k; simp only [Wl]; rw [if_neg (by omega)]
    · intro r hr
      simp only [Function.mem_support, Wl, ne_eq, ite_eq_left_iff, not_forall] at hr
      obtain ⟨h, _⟩ := hr
      exact ⟨r - R, by simp only; omega⟩
  have hlong : ∀ S : Finset ℤ, ∑ x ∈ Λ, ∑ y ∈ Λ,
      (if x < y ∧ (x ∈ S ∨ y ∈ S) then Wl (y - x).natAbs else 0) ≤ 2 * S.card * ε :=
    fun S => (bonds_le Λ S Wl).trans (mul_le_mul_right hWl _)
  have hall : ∀ S : Finset ℤ, ∑ x ∈ Λ, ∑ y ∈ Λ,
      (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs else 0) ≤ 2 * S.card * Z :=
    fun S => (bonds_le Λ S F).trans (mul_le_mul_right hZ _)
  intro n
  induction n with
  | zero =>
    intro S hS
    calc G Λ F R (0 + 1) S
        = ∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ (x ∈ S ∨ y ∈ S) then Wl (y - x).natAbs else 0) := by
          simp only [G, T]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h : x < y ∧ (x ∈ S ∨ y ∈ S)
          · by_cases hR : (y - x).natAbs ≤ R <;> simp [h, hR, Wl]
          · simp [h]
      _ ≤ 2 * S.card * ε := hlong S
      _ = _ := by simp; ring
  | succ n ih =>
    intro S hS
    have hs : 1 ≤ S.card := Finset.card_pos.2 hS
    set Ag : ℝ≥0∞ := 2 * ε * (S.card + 1 : ℕ) * (2 * Z) ^ n * ((n + 1) ! : ℝ≥0∞) *
      ((n + (S.card + 1)).choose n : ℝ≥0∞)
    set At : ℝ≥0∞ := (2 * Z) ^ (n + 1) * ((n + 1) ! : ℝ≥0∞) *
      ((n + 1 + S.card).choose (n + 1) : ℝ≥0∞)
    have hpt : ∀ x ∈ Λ, ∀ y ∈ Λ,
        (if x < y ∧ (x ∈ S ∨ y ∈ S) then
          (if (y - x).natAbs ≤ R then F (y - x).natAbs * G Λ F R (n + 1) (S ∪ {x, y})
            else F (y - x).natAbs * T Λ F (n + 1) (S ∪ {x, y})) else 0) ≤
        (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs else 0) * Ag +
        (if x < y ∧ (x ∈ S ∨ y ∈ S) then Wl (y - x).natAbs else 0) * At := by
      intro x _ y _
      by_cases h : x < y ∧ (x ∈ S ∨ y ∈ S)
      · have hc := card_union_pair_le h.2
        have hne : (S ∪ {x, y}).Nonempty := hS.mono Finset.subset_union_left
        simp only [h, and_self, if_true]
        by_cases hR : (y - x).natAbs ≤ R
        · simp only [hR, if_true, Wl, zero_mul, add_zero]
          refine mul_le_mul_right ((ih _ hne).trans ?_) _
          simp only [Ag]
          gcongr
          all_goals first | exact_mod_cast hc | omega | exact Nat.choose_le_choose _ (by omega)
        · simp only [hR, if_false, Wl]
          refine le_trans ?_ le_add_self
          refine mul_le_mul_right ((T_le_count Λ F Z hZ (n + 1) _ hne).trans ?_) _
          simp only [At]
          gcongr
          all_goals first | omega | exact Nat.choose_le_choose _ (by omega)
      · simp [h]
    calc G Λ F R (n + 1 + 1) S
        ≤ ∑ x ∈ Λ, ∑ y ∈ Λ, ((if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs else 0) * Ag +
          (if x < y ∧ (x ∈ S ∨ y ∈ S) then Wl (y - x).natAbs else 0) * At) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
      _ = (∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs else 0)) * Ag +
          (∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ (x ∈ S ∨ y ∈ S) then Wl (y - x).natAbs else 0)) * At := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (2 * S.card * Z) * Ag + (2 * S.card * ε) * At := by
          gcongr
          · exact hall S
          · exact hlong S
      _ = 2 * ε * S.card * (2 * Z) ^ (n + 1) * ((n + 1) ! : ℝ≥0∞) *
            (((S.card + 1 : ℕ) : ℝ≥0∞) * ((n + (S.card + 1)).choose n : ℝ≥0∞) +
              ((n + 1 + S.card).choose (n + 1) : ℝ≥0∞)) := by
          simp only [Ag, At]; ring
      _ = 2 * ε * S.card * (2 * Z) ^ (n + 1) * ((n + 1 + 1) ! : ℝ≥0∞) *
            ((n + 1 + S.card).choose (n + 1) : ℝ≥0∞) := by
          have hid := choose_identity (n) (S.card + 1)
          rw [show n + (S.card + 1) = n + 1 + S.card by ring] at hid ⊢
          rw [mul_comm (((S.card + 1 : ℕ) : ℝ≥0∞)), ← hid, Nat.factorial_succ (n + 1)]
          push_cast; ring

/-! ### Generating functions -/

lemma tsum_choose_geom (k : ℕ) (y : ℝ≥0) (hy : y < 1) :
    ∑' n, (((n + k).choose k : ℕ) : ℝ≥0∞) * (y : ℝ≥0∞) ^ n =
      ENNReal.ofReal (1 / (1 - (y : ℝ)) ^ (k + 1)) := by
  have hy' : ‖(y : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg (NNReal.coe_nonneg y)]; exact_mod_cast hy
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) k hy'
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  congr 1; funext n
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (NNReal.coe_nonneg y), ENNReal.ofReal_coe_nnreal]

end

end Thm2
