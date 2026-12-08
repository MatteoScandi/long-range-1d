import Thm1.Comb

/-!
# Theorem 5, part II: from the cluster expansion to the half-line process

* `T Λ F n S` : weighted number of connected clusters (the paper's `T_n`),
  written as a dynamic programme on the active set `S`;
* `V n S` : the dominating process (activation + stay moves);
* `a k` : the half-line activation process (`A^>_k` with *uniform* weights).
-/

open scoped ENNReal NNReal BigOperators
open Finset

namespace Thm1

noncomputable section

variable {p : ℝ≥0}

/-! ### Basic facts on the weights -/

lemma σ_coe (hp : p < 1) : ∑' n : ℕ, (p : ℝ≥0∞) ^ n = (σ p : ℝ≥0∞) := by
  rw [ENNReal.tsum_geometric, σ, ENNReal.coe_inv (by simpa [tsub_eq_zero_iff_le] using hp.not_ge),
    ENNReal.coe_sub, ENNReal.coe_one]

lemma v_singleton (x y : ℤ) :
    v p x {y} = ((q p * p ^ ((x - y).natAbs - 1) : ℝ≥0) : ℝ≥0∞) := by
  simp [v]

lemma v_union (x : ℤ) (S T : Finset ℤ) : v p x (S ∪ T) = v p x S ⊔ v p x T := by
  classical
  simp [v, Finset.sup_union]

lemma v_le_of_near (hp : p ≤ 1) {x : ℤ} {S T : Finset ℤ}
    (h : ∀ y ∈ T, ∃ y' ∈ S, (x - y').natAbs ≤ (x - y).natAbs) : v p x T ≤ v p x S := by
  unfold v
  refine Finset.sup_le fun y hy => ?_
  obtain ⟨y', hy', hle⟩ := h y hy
  refine le_trans ?_ (Finset.le_sup hy')
  refine ENNReal.coe_le_coe.2 (mul_le_mul_right ?_ _)
  exact pow_le_pow_of_le_one (zero_le) hp (by omega)

/-! ### The pivot splitting -/

theorem pivot_le (hp : p ≤ 1) (c : ℤ) (Ω₁ Ω₂ : Set ℤ)
    (h₁ : ∀ x ∈ Ω₁, x < c) (h₂ : ∀ x ∈ Ω₂, c < x) (k : ℕ) (S₁ S₂ : Finset ℤ)
    (hc₁ : c ∈ S₁) (hc₂ : c ∈ S₂) (hS₁ : ∀ y ∈ S₁, y ≤ c) (hS₂ : ∀ y ∈ S₂, c ≤ y) :
    Act p (Ω₁ ∪ Ω₂) k (S₁ ∪ S₂) ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * (Act p Ω₁ j S₁ * Act p Ω₂ (k - j) S₂) := by
  classical
  refine split_le (Ω₁ ∪ Ω₂) Ω₁ Ω₂
    (fun S₁ S₂ => c ∈ S₁ ∧ c ∈ S₂ ∧ (∀ y ∈ S₁, y ≤ c) ∧ (∀ y ∈ S₂, c ≤ y))
    ?_ ?_ ?_ k S₁ S₂ ⟨hc₁, hc₂, hS₁, hS₂⟩
  · rintro S₁ S₂ x ⟨a1, a2, a3, a4⟩ hx _
    refine ⟨Finset.mem_insert_of_mem a1, a2, ?_, a4⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (h₁ _ hx).le
    · exact a3 y hy
  · rintro S₁ S₂ x ⟨a1, a2, a3, a4⟩ hx _
    refine ⟨a1, Finset.mem_insert_of_mem a2, a3, ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (h₂ _ hx).le
    · exact a4 y hy
  · rintro S₁ S₂ x ⟨a1, a2, a3, a4⟩ hx hx1 hx2
    rw [v_union]
    rcases hx with hx | hx
    · have hlt := h₁ x hx
      have : v p x S₂ ≤ v p x S₁ := v_le_of_near hp fun y hy =>
        ⟨c, a1, by have := a4 y hy; omega⟩
      rw [sup_eq_left.2 this, Set.indicator_of_mem (show x ∈ Ω₁ \ (S₁ : Set ℤ) from ⟨hx, hx1⟩)]
      exact le_self_add
    · have hlt := h₂ x hx
      have : v p x S₁ ≤ v p x S₂ := v_le_of_near hp fun y hy =>
        ⟨c, a2, by have := a3 y hy; omega⟩
      rw [sup_eq_right.2 this, Set.indicator_of_mem (show x ∈ Ω₂ \ (S₂ : Set ℤ) from ⟨hx, hx2⟩)]
      exact le_add_self

/-- The union bound: activations of two sets can be split as if independent. -/
theorem union_le (Ω : Set ℤ) (k : ℕ) (S₁ S₂ : Finset ℤ) :
    Act p Ω k (S₁ ∪ S₂) ≤
      ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * (Act p Ω j S₁ * Act p Ω (k - j) S₂) := by
  classical
  refine split_le Ω Ω Ω (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) ?_ k S₁ S₂ trivial
  intro S₁ S₂ x _ hx hx1 hx2
  rw [v_union, Set.indicator_of_mem (show x ∈ Ω \ (S₁ : Set ℤ) from ⟨hx, hx1⟩),
    Set.indicator_of_mem (show x ∈ Ω \ (S₂ : Set ℤ) from ⟨hx, hx2⟩)]
  exact sup_le le_self_add le_add_self

/-! ### Isometries -/

lemma Act_translate (Ω : Set ℤ) (t : ℤ) (k : ℕ) (S : Finset ℤ) :
    Act p ((fun x => x + t) '' Ω) k (S.map (Equiv.addRight t).toEmbedding) = Act p Ω k S :=
  Act_iso (Equiv.addRight t) (fun x y => by simp) Ω k S

lemma Act_reflect (Ω : Set ℤ) (t : ℤ) (k : ℕ) (S : Finset ℤ) :
    Act p ((fun x => t - x) '' Ω) k (S.map (Equiv.subLeft t).toEmbedding) = Act p Ω k S :=
  Act_iso (Equiv.subLeft t) (fun x y => by simp; omega) Ω k S

/-- The half-line activation process `a_k` (the paper's `A^>_k`, with the
same weight `q p^{d-1}` for *every* step). -/
def a (p : ℝ≥0) (k : ℕ) : ℝ≥0∞ := Act p (Set.Ioi 0) k {0}

lemma Act_Ioi (t : ℤ) (k : ℕ) : Act p (Set.Ioi t) k {t} = a p k := by
  have h1 : Set.Ioi t = (fun x => x + t) '' Set.Ioi 0 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_image]
    exact ⟨fun h => ⟨x - t, by omega, by omega⟩, fun ⟨y, hy, e⟩ => by omega⟩
  have h2 : ({t} : Finset ℤ) = ({0} : Finset ℤ).map (Equiv.addRight t).toEmbedding := by simp
  rw [h1, h2, Act_translate]; rfl

lemma Act_Iio (t : ℤ) (k : ℕ) : Act p (Set.Iio t) k {t} = a p k := by
  have h1 : Set.Iio t = (fun x => t - x) '' Set.Ioi 0 := by
    ext x; simp only [Set.mem_Iio, Set.mem_Ioi, Set.mem_image]
    exact ⟨fun h => ⟨t - x, by omega, by omega⟩, fun ⟨y, hy, e⟩ => by omega⟩
  have h2 : ({t} : Finset ℤ) = ({0} : Finset ℤ).map (Equiv.subLeft t).toEmbedding := by simp
  rw [h1, h2, Act_reflect]; rfl

lemma Act_univ_singleton (t : ℤ) (k : ℕ) : Act p Set.univ k {t} = Act p Set.univ k {0} := by
  have h1 : (Set.univ : Set ℤ) = (fun x => x + t) '' Set.univ := by
    ext x; simp only [Set.mem_univ, Set.image_univ, Set.mem_range, true_iff]
    exact ⟨x - t, by omega⟩
  have h2 : ({t} : Finset ℤ) = ({0} : Finset ℤ).map (Equiv.addRight t).toEmbedding := by simp
  rw [h2]
  calc Act p Set.univ k (({0} : Finset ℤ).map (Equiv.addRight t).toEmbedding)
      = Act p ((fun x => x + t) '' Set.univ) k (({0} : Finset ℤ).map (Equiv.addRight t).toEmbedding) := by
        rw [← h1]
    _ = Act p Set.univ k {0} := Act_translate _ _ _ _

/-! ### Step 1: the full process from a point splits into two half-lines (eq. (29)) -/

theorem A_le (hp : p ≤ 1) (t : ℤ) (k : ℕ) :
    Act p Set.univ k {t} ≤ ∑ j ∈ range (k + 1), (k.choose j : ℝ≥0∞) * (a p j * a p (k - j)) := by
  have e1 : Act p Set.univ k {t} = Act p (Set.Iio t ∪ Set.Ioi t) k ({t} ∪ {t}) := by
    rw [Finset.union_self]
    refine Act_congr_region' k {t} fun x hx => ?_
    simp only [Finset.mem_singleton] at hx
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, true_iff]
    omega
  rw [e1]
  refine (pivot_le hp t _ _ (fun x hx => hx) (fun x hx => hx) k {t} {t} (by simp) (by simp)
    (by simp) (by simp)).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Act_Iio, Act_Ioi]

/-! ### Step 2: the recursion for `a` (eqs. (30)–(33)) -/

/-- `W m = ∑_ℓ C(m,ℓ) a_ℓ a_{m-ℓ}`. -/
def W (p : ℝ≥0) (m : ℕ) : ℝ≥0∞ :=
  ∑ l ∈ range (m + 1), (m.choose l : ℝ≥0∞) * (a p l * a p (m - l))

lemma inner_le (r : ℤ) (hr : 0 < r) (m : ℕ) :
    Act p (Set.Ioo 0 r) m (insert r {0}) ≤ if (m : ℤ) < r then W p m else 0 := by
  split_ifs with hm
  · have : (insert r {0} : Finset ℤ) = {0} ∪ {r} := by
      ext; simp [or_comm]
    rw [this]
    refine (union_le _ m {0} {r}).trans (Finset.sum_le_sum fun l _ => ?_)
    gcongr
    · exact (Act_region_mono (Ω := Set.Ioo 0 r) (Ω' := Set.Ioi 0) (fun x hx => hx.1) l {0}).trans le_rfl
    · rw [← Act_Iio r (m - l)]
      exact Act_region_mono (Ω := Set.Ioo 0 r) (Ω' := Set.Iio r) (fun x hx => hx.2) _ _
  · refine le_of_eq (Act_eq_zero (Set.finite_Ioo 0 r) m _ ?_)
    have hfin : (Set.Ioo (0 : ℤ) r).ncard = (r - 1).toNat := by
      rw [← Finset.coe_Ioo, Set.ncard_coe_finset, Int.card_Ioo]
      congr 1; ring
    have := Set.ncard_le_ncard (Set.sdiff_subset (s := Set.Ioo (0 : ℤ) r)
      (t := ((insert r {0} : Finset ℤ) : Set ℤ))) (Set.finite_Ioo 0 r)
    omega

lemma tsum_geom_shift (hp : p < 1) (m : ℕ) :
    ∑' r : ℤ, (if (m : ℤ) < r then ((q p * p ^ (r.natAbs - 1) : ℝ≥0) : ℝ≥0∞) else 0) =
      (q p : ℝ≥0∞) * (p : ℝ≥0∞) ^ m * (σ p : ℝ≥0∞) := by
  let g : ℕ → ℤ := fun n => (m : ℤ) + 1 + n
  have hg : Function.Injective g := fun a b h => by simp only [g] at h; omega
  rw [← hg.tsum_eq]
  · have : ∀ n : ℕ, (if (m : ℤ) < g n then ((q p * p ^ ((g n).natAbs - 1) : ℝ≥0) : ℝ≥0∞) else 0) =
        (q p : ℝ≥0∞) * (p : ℝ≥0∞) ^ m * (p : ℝ≥0∞) ^ n := by
      intro n
      rw [ite_eq_left (by simp only [g]; omega)]
      have : (g n).natAbs - 1 = m + n := by simp only [g]; omega
      rw [this, pow_add]; push_cast; ring
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, σ_coe hp]
  · intro r hr
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hr
    exact ⟨(r - m - 1).toNat, by simp only [g]; omega⟩

theorem a_succ_le (hp : p < 1) (j : ℕ) :
    a p (j + 1) ≤ ∑ m ∈ range (j + 1), (j.choose m : ℝ≥0∞) *
      (a p (j - m) * (((q p * σ p : ℝ≥0) : ℝ≥0∞) * (p : ℝ≥0∞) ^ m * W p m)) := by
  classical
  have hp1 : p ≤ 1 := hp.le
  -- bound the inner process for each first activation `r`
  have hin : ∀ r ∈ Set.Ioi (0 : ℤ), r ∉ ({0} : Finset ℤ) →
      Act p (Set.Ioi 0) j (insert r {0}) ≤ ∑ m ∈ range (j + 1), (j.choose m : ℝ≥0∞) *
        ((if (m : ℤ) < r then W p m else 0) * a p (j - m)) := by
    intro r hr _
    have hr : (0 : ℤ) < r := hr
    have e1 : Act p (Set.Ioi 0) j (insert r {0}) =
        Act p (Set.Ioo 0 r ∪ Set.Ioi r) j (insert r {0} ∪ {r}) := by
      rw [show insert r {0} ∪ {r} = (insert r {0} : Finset ℤ) by ext; simp; tauto]
      refine Act_congr_region' j _ fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo]
      omega
    rw [e1]
    refine (pivot_le hp1 r (Set.Ioo 0 r) (Set.Ioi r) (fun x hx => hx.2) (fun x hx => hx) j _ {r} (by simp) (by simp)
      (by intro y hy; simp at hy; omega) (by simp)).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [Act_Ioi]
    exact mul_le_mul_right (mul_le_mul_left (inner_le r hr m) _) _
  calc a p (j + 1) = step p (Set.Ioi 0) {0} (fun r => Act p (Set.Ioi 0) j (insert r {0})) := rfl
    _ ≤ step p (Set.Ioi 0) {0} (fun r => ∑ m ∈ range (j + 1), (j.choose m : ℝ≥0∞) *
          ((if (m : ℤ) < r then W p m else 0) * a p (j - m))) := step_mono hin
    _ = ∑ m ∈ range (j + 1), (j.choose m : ℝ≥0∞) *
          (a p (j - m) * (((q p * σ p : ℝ≥0) : ℝ≥0∞) * (p : ℝ≥0∞) ^ m * W p m)) := by
        rw [step_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [step_mul_left]
        congr 1
        have : (fun r : ℤ => (if (m : ℤ) < r then W p m else 0) * a p (j - m)) =
            fun r => (if (m : ℤ) < r then (1 : ℝ≥0∞) else 0) * (W p m * a p (j - m)) := by
          funext r; split_ifs <;> simp
        rw [this, step_mul_right]
        have hs : step p (Set.Ioi 0) {0} (fun r => if (m : ℤ) < r then (1 : ℝ≥0∞) else 0) =
            (q p : ℝ≥0∞) * (p : ℝ≥0∞) ^ m * (σ p : ℝ≥0∞) := by
          rw [← tsum_geom_shift hp m]
          unfold step
          congr 1; funext r
          by_cases hr : r ∈ Set.Ioi (0 : ℤ) \ (({0} : Finset ℤ) : Set ℤ)
          · rw [Set.indicator_of_mem hr, v_singleton]
            simp only [sub_zero, mul_ite, mul_one, mul_zero]
          · rw [Set.indicator_of_notMem hr]
            simp only [Set.mem_sdiff, Set.mem_Ioi, Finset.coe_singleton,
              Set.mem_singleton_iff, not_and, not_not] at hr
            rw [ite_eq_right]
            intro hm
            have := hr (by omega)
            omega
        rw [hs]
        push_cast
        ring

/-! ### Step 3: stay moves (eq. (28)) -/

/-- The dominating process: stay moves of weight `σ (|S|-1)` and activation
moves of weight `v(x,S)`. -/
def V (p : ℝ≥0) : ℕ → Finset ℤ → ℝ≥0∞
  | 0, _ => 1
  | n + 1, S => (σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞) * V p n S +
      step p Set.univ S (fun x => V p n (insert x S))

theorem V_le : ∀ (n : ℕ) (S : Finset ℤ), S.Nonempty →
    V p n S ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) *
      (((σ p : ℝ≥0∞) * ((S.card - 1 + k : ℕ) : ℝ≥0∞)) ^ (n - k) * Act p Set.univ k S) := by
  classical
  intro n
  induction n with
  | zero => intro S _; simp [V]
  | succ n ih =>
    intro S hS
    have hc : 1 ≤ S.card := Finset.card_pos.2 hS
    let h : ℕ → ℕ → ℝ≥0∞ := fun i l =>
      ((σ p : ℝ≥0∞) * ((S.card - 1 + i : ℕ) : ℝ≥0∞)) ^ l * Act p Set.univ i S
    have hstep : step p Set.univ S (fun x => V p n (insert x S)) ≤
        ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * h (k + 1) (n - k) := by
      calc step p Set.univ S (fun x => V p n (insert x S))
          ≤ step p Set.univ S (fun x => ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) *
              (((σ p : ℝ≥0∞) * ((S.card - 1 + (k + 1) : ℕ) : ℝ≥0∞)) ^ (n - k) *
                Act p Set.univ k (insert x S))) := by
            refine step_mono fun x _ hx => ?_
            refine (ih _ (Finset.insert_nonempty _ _)).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun k _ => ?_
            have : (insert x S).card - 1 + k = S.card - 1 + (k + 1) := by
              rw [Finset.card_insert_of_notMem hx]; omega
            rw [this]
        _ = _ := by
            rw [step_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [step_mul_left, step_mul_left]
            simp only [h, Act_succ]
    have hstay : (σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞) * V p n S ≤
        ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * h k (n - k + 1) := by
      refine (mul_le_mul_right (ih S hS) _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [h]
      rw [pow_succ]
      have : (σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞) ≤
          (σ p : ℝ≥0∞) * ((S.card - 1 + k : ℕ) : ℝ≥0∞) := by
        gcongr; omega
      calc (σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞) * ((n.choose k : ℝ≥0∞) *
            (((σ p : ℝ≥0∞) * ((S.card - 1 + k : ℕ) : ℝ≥0∞)) ^ (n - k) * Act p Set.univ k S))
          = (n.choose k : ℝ≥0∞) * (((σ p : ℝ≥0∞) * ((S.card - 1 + k : ℕ) : ℝ≥0∞)) ^ (n - k) *
            ((σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞)) * Act p Set.univ k S) := by ring
        _ ≤ _ := by gcongr
    calc V p (n + 1) S = (σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞) * V p n S +
          step p Set.univ S (fun x => V p n (insert x S)) := rfl
      _ ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * h k (n - k + 1) +
          ∑ k ∈ range (n + 1), (n.choose k : ℝ≥0∞) * h (k + 1) (n - k) := add_le_add hstay hstep
      _ = _ := by rw [add_comm]; exact pascal h n

/-! ### Step 4: the cluster weights are dominated (eqs. (25)–(26)) -/

/-- Weighted sum of connected clusters of `n` bonds inside `Λ` growing from
`S` (the paper's `T_n`), as a dynamic programme. -/
def T (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) : ℕ → Finset ℤ → ℝ≥0∞
  | 0, _ => 1
  | n + 1, S => ∑ x ∈ Λ, ∑ y ∈ Λ,
      if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs * T Λ F n (S ∪ {x, y}) else 0

/-- Activation weight bound (eq. (25)). -/
lemma w_le_v (hp : p < 1) (F : ℕ → ℝ≥0∞) (hF : ∀ r, 1 ≤ r → F r ≤ (p : ℝ≥0∞) ^ (r - 1))
    (u : ℤ) (S : Finset ℤ) (hS : S.Nonempty) (hu : u ∉ S) :
    ∑ s ∈ S, F (u - s).natAbs ≤ v p u S := by
  classical
  obtain ⟨s₀, hs₀, hmin⟩ := S.exists_min_image (fun s => (u - s).natAbs) hS
  set d := (u - s₀).natAbs with hd
  have hd1 : 1 ≤ d := by
    have : u ≠ s₀ := fun h => hu (h ▸ hs₀)
    omega
  have hv : ((q p * p ^ (d - 1) : ℝ≥0) : ℝ≥0∞) ≤ v p u S := by
    unfold v; exact Finset.le_sup (f := fun y => ((q p * p ^ ((u - y).natAbs - 1) : ℝ≥0) : ℝ≥0∞)) hs₀
  -- one side
  have side : ∀ (P : ℤ → Prop) [DecidablePred P],
      (∀ s s', P s → P s' → (u - s).natAbs = (u - s').natAbs → s = s') →
      ∑ s ∈ S.filter P, (p : ℝ≥0∞) ^ ((u - s).natAbs - 1) ≤ (p : ℝ≥0∞) ^ (d - 1) * σ p := by
    intro P _ hinj
    have e : ∀ s ∈ S.filter P, (p : ℝ≥0∞) ^ ((u - s).natAbs - 1) =
        (p : ℝ≥0∞) ^ (d - 1) * (p : ℝ≥0∞) ^ ((u - s).natAbs - d) := by
      intro s hs
      have := hmin s (Finset.mem_filter.1 hs).1
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← σ_coe hp]
    refine mul_le_mul_right ?_ _
    rw [← Finset.sum_image (f := fun n => (p : ℝ≥0∞) ^ n) (g := fun s => (u - s).natAbs - d)]
    · exact ENNReal.sum_le_tsum _
    · intro s hs s' hs' h
      have h1 := hmin s (Finset.mem_filter.1 hs).1
      have h2 := hmin s' (Finset.mem_filter.1 hs').1
      exact hinj s s' (Finset.mem_filter.1 hs).2 (Finset.mem_filter.1 hs').2 (by simp at h; omega)
  calc ∑ s ∈ S, F (u - s).natAbs
      ≤ ∑ s ∈ S, (p : ℝ≥0∞) ^ ((u - s).natAbs - 1) := by
        refine Finset.sum_le_sum fun s hs => hF _ ?_
        have : u ≠ s := fun h => hu (h ▸ hs)
        omega
    _ = ∑ s ∈ S.filter (fun s => u < s), (p : ℝ≥0∞) ^ ((u - s).natAbs - 1) +
        ∑ s ∈ S.filter (fun s => ¬ u < s), (p : ℝ≥0∞) ^ ((u - s).natAbs - 1) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (p : ℝ≥0∞) ^ (d - 1) * σ p + (p : ℝ≥0∞) ^ (d - 1) * σ p :=
        add_le_add (side (fun s => u < s) fun s s' h h' e => by omega)
          (side (fun s => ¬ u < s) fun s s' h h' e => by omega)
    _ = ((q p * p ^ (d - 1) : ℝ≥0) : ℝ≥0∞) := by
        simp only [q]; push_cast; ring
    _ ≤ v p u S := hv

/-- Stay weight bound (eq. (26)), for unordered bonds. -/
lemma stay_le (hp : p < 1) (F : ℕ → ℝ≥0∞) (hF : ∀ r, 1 ≤ r → F r ≤ (p : ℝ≥0∞) ^ (r - 1))
    (Λ S : Finset ℤ) :
    ∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ x ∈ S ∧ y ∈ S then F (y - x).natAbs else 0) ≤
      (σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  -- drop `Λ`
  have h1 : ∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ x ∈ S ∧ y ∈ S then F (y - x).natAbs else 0) ≤
      ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), F (y - x).natAbs := by
    calc (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ x ∈ S ∧ y ∈ S then F (y - x).natAbs else 0)
        = ∑ q ∈ Λ ×ˢ Λ, if q.1 < q.2 ∧ q.1 ∈ S ∧ q.2 ∈ S then F (q.2 - q.1).natAbs else 0 :=
          (Finset.sum_product' _ _ _).symm
      _ = ∑ q ∈ (Λ ×ˢ Λ).filter (fun q => q.1 < q.2 ∧ q.1 ∈ S ∧ q.2 ∈ S),
            F (q.2 - q.1).natAbs := (Finset.sum_filter _ _).symm
      _ ≤ ∑ q ∈ (S ×ˢ S).filter (fun q => q.1 < q.2), F (q.2 - q.1).natAbs :=
          Finset.sum_le_sum_of_subset (fun q hq => by
            simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢; tauto)
      _ = ∑ q ∈ S ×ˢ S, if q.1 < q.2 then F (q.2 - q.1).natAbs else 0 := Finset.sum_filter _ _
      _ = ∑ x ∈ S, ∑ y ∈ S, if x < y then F (y - x).natAbs else 0 :=
          Finset.sum_product' S S (fun x y => if x < y then F (y - x).natAbs else 0)
      _ = ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), F (y - x).natAbs := by
          simp_rw [Finset.sum_filter]
  refine h1.trans ?_
  set m := S.max' hS
  have hrow : ∀ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), F (y - x).natAbs ≤
      if x = m then 0 else (σ p : ℝ≥0∞) := by
    intro x hx
    split_ifs with hxm
    · have : S.filter (fun y => x < y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y hy; have := S.le_max' y hy; rw [hxm]; exact not_lt.2 this
      simp [this]
    · calc ∑ y ∈ S.filter (fun y => x < y), F (y - x).natAbs
          ≤ ∑ y ∈ S.filter (fun y => x < y), (p : ℝ≥0∞) ^ ((y - x).natAbs - 1) := by
            refine Finset.sum_le_sum fun y hy => hF _ ?_
            have := (Finset.mem_filter.1 hy).2; omega
        _ = ∑ n ∈ (S.filter (fun y => x < y)).image (fun y => (y - x).natAbs - 1),
              (p : ℝ≥0∞) ^ n := by
            rw [Finset.sum_image]
            intro y hy y' hy' e
            have := (Finset.mem_filter.1 hy).2; have := (Finset.mem_filter.1 hy').2
            simp at e; omega
        _ ≤ ∑' n, (p : ℝ≥0∞) ^ n := ENNReal.sum_le_tsum _
        _ = σ p := σ_coe hp
  calc ∑ x ∈ S, ∑ y ∈ S.filter (fun y => x < y), F (y - x).natAbs
      ≤ ∑ x ∈ S, (if x = m then 0 else (σ p : ℝ≥0∞)) := Finset.sum_le_sum hrow
    _ = ∑ x ∈ S.erase m, (σ p : ℝ≥0∞) := by
        rw [← Finset.sum_erase_add _ _ (S.max'_mem hS), ite_eq_left rfl, add_zero]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hx)]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (S.max'_mem hS), nsmul_eq_mul, mul_comm]

/-- Activation moves: the bonds with exactly one endpoint in `S`. -/
lemma act_le (hp : p < 1) (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞)
    (hF : ∀ r, 1 ≤ r → F r ≤ (p : ℝ≥0∞) ^ (r - 1)) (S : Finset ℤ) (hS : S.Nonempty)
    (g : ℤ → ℝ≥0∞) :
    (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ x ∈ S ∧ y ∉ S then F (y - x).natAbs * g y else 0) +
      (∑ x ∈ Λ, ∑ y ∈ Λ, if x < y ∧ x ∉ S ∧ y ∈ S then F (y - x).natAbs * g x else 0) ≤
      step p Set.univ S g := by
  classical
  rw [Finset.sum_comm (s := Λ) (t := Λ), ← Finset.sum_add_distrib]
  have hu : ∀ u ∈ Λ,
      (∑ s ∈ Λ, if s < u ∧ s ∈ S ∧ u ∉ S then F (u - s).natAbs * g u else 0) +
        (∑ s ∈ Λ, if u < s ∧ u ∉ S ∧ s ∈ S then F (s - u).natAbs * g u else 0) ≤
      (Set.univ \ (S : Set ℤ)).indicator (fun u => v p u S * g u) u := by
    intro u _
    by_cases huS : u ∈ S
    · simp [huS]
    · rw [Set.indicator_of_mem (show u ∈ Set.univ \ (S : Set ℤ) from ⟨trivial, huS⟩),
        ← Finset.sum_add_distrib]
      calc ∑ s ∈ Λ, ((if s < u ∧ s ∈ S ∧ u ∉ S then F (u - s).natAbs * g u else 0) +
            (if u < s ∧ u ∉ S ∧ s ∈ S then F (s - u).natAbs * g u else 0))
          ≤ ∑ s ∈ Λ, (if s ∈ S then F (u - s).natAbs else 0) * g u := by
            refine Finset.sum_le_sum fun s _ => ?_
            have e : (s - u).natAbs = (u - s).natAbs := by omega
            by_cases hs : s ∈ S
            · by_cases h1 : s < u
              · have h2 : ¬ u < s := by omega
                simp [hs, huS, h1, h2]
              · by_cases h2 : u < s
                · simp [hs, huS, h1, h2, e]
                · simp [hs, huS, h1, h2]
            · simp [hs]
        _ = (∑ s ∈ Λ.filter (fun s => s ∈ S), F (u - s).natAbs) * g u := by
            rw [← Finset.sum_mul, Finset.sum_filter]
        _ ≤ (∑ s ∈ S, F (u - s).natAbs) * g u := by
            refine mul_le_mul_left (Finset.sum_le_sum_of_subset ?_) _
            intro s hs; simp only [Finset.mem_filter] at hs; exact hs.2
        _ ≤ v p u S * g u := by
            gcongr
            exact w_le_v hp F hF u S hS huS
  refine (Finset.sum_le_sum hu).trans ?_
  unfold step
  exact ENNReal.sum_le_tsum Λ

theorem T_le_V (hp : p < 1) (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞)
    (hF : ∀ r, 1 ≤ r → F r ≤ (p : ℝ≥0∞) ^ (r - 1)) :
    ∀ (n : ℕ) (S : Finset ℤ), S.Nonempty → T Λ F n S ≤ V p n S := by
  classical
  intro n
  induction n with
  | zero => intros; simp [T, V]
  | succ n ih =>
    intro S hS
    -- pointwise decomposition of a bond
    have hpt : ∀ x ∈ Λ, ∀ y ∈ Λ,
        (if x < y ∧ (x ∈ S ∨ y ∈ S) then F (y - x).natAbs * T Λ F n (S ∪ {x, y}) else 0) ≤
        (if x < y ∧ x ∈ S ∧ y ∈ S then F (y - x).natAbs else 0) * V p n S +
        ((if x < y ∧ x ∈ S ∧ y ∉ S then F (y - x).natAbs * V p n (insert y S) else 0) +
         (if x < y ∧ x ∉ S ∧ y ∈ S then F (y - x).natAbs * V p n (insert x S) else 0)) := by
      intro x _ y _
      by_cases hxy : x < y ∧ (x ∈ S ∨ y ∈ S)
      · rw [ite_eq_left hxy]
        have hne : (S ∪ {x, y}).Nonempty := hS.mono Finset.subset_union_left
        refine (mul_le_mul_right (ih _ hne) _).trans (le_of_eq ?_)
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · have : S ∪ {x, y} = S := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h | rfl | rfl) <;> assumption
            · exact Or.inl
          simp [hxy.1, hx, hy, this]
        · have : S ∪ {x, y} = insert y S := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h | rfl | rfl)
              · exact Or.inr h
              · exact Or.inr hx
              · exact Or.inl rfl
            · rintro (rfl | h)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl h
          simp [hxy.1, hx, hy, this]
        · have : S ∪ {x, y} = insert x S := by
            ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h | rfl | rfl)
              · exact Or.inr h
              · exact Or.inl rfl
              · exact Or.inr hy
            · rintro (rfl | h)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl h
          simp [hxy.1, hx, hy, this]
        · exact absurd hxy.2 (by tauto)
      · rw [ite_eq_right hxy]; exact zero_le
    calc T Λ F (n + 1) S
        ≤ ∑ x ∈ Λ, ∑ y ∈ Λ, ((if x < y ∧ x ∈ S ∧ y ∈ S then F (y - x).natAbs else 0) * V p n S +
        ((if x < y ∧ x ∈ S ∧ y ∉ S then F (y - x).natAbs * V p n (insert y S) else 0) +
         (if x < y ∧ x ∉ S ∧ y ∈ S then F (y - x).natAbs * V p n (insert x S) else 0))) :=
          Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
      _ = (∑ x ∈ Λ, ∑ y ∈ Λ, (if x < y ∧ x ∈ S ∧ y ∈ S then F (y - x).natAbs else 0)) * V p n S +
          ((∑ x ∈ Λ, ∑ y ∈ Λ,
              if x < y ∧ x ∈ S ∧ y ∉ S then F (y - x).natAbs * V p n (insert y S) else 0) +
            (∑ x ∈ Λ, ∑ y ∈ Λ,
              if x < y ∧ x ∉ S ∧ y ∈ S then F (y - x).natAbs * V p n (insert x S) else 0)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ (σ p : ℝ≥0∞) * ((S.card - 1 : ℕ) : ℝ≥0∞) * V p n S +
          step p Set.univ S (fun x => V p n (insert x S)) :=
          add_le_add (mul_le_mul_left (stay_le hp F hF Λ S) _)
            (act_le hp Λ F hF S hS (fun u => V p n (insert u S)))
      _ = V p (n + 1) S := rfl

end

end Thm1
