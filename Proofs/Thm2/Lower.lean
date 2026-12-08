import Thm2.Upper

/-!
# Theorem 6, item 2: the cluster generating function is not entire

For `F(r) ≥ r^{-α}` we exhibit, via the binary "doubling tree" of the paper,
`T_N({0}) ≥ N! · 2^{-(1+α)(2^k-k-1)}` for `N = 2^k - 1` (eq. (69)), whence the
volume-uniform generating function diverges for `x > 2^{1+α}`.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm2

open Thm1

noncomputable section

variable (F : ℕ → ℝ≥0∞)

/-- Activation weight `w(x,S) = ∑_{y ∈ S} F(|x-y|)` (exact, no domination). -/
def w (x : ℤ) (S : Finset ℤ) : ℝ≥0∞ := ∑ y ∈ S, F (x - y).natAbs

/-- Activation-only trajectories inside a finite region `Ω`. -/
def Lp (Ω : Finset ℤ) : ℕ → Finset ℤ → ℝ≥0∞
  | 0, _ => 1
  | n + 1, S => ∑ x ∈ Ω \ S, w F x S * Lp Ω n (insert x S)

variable {F}

lemma Lp_succ (Ω : Finset ℤ) (n : ℕ) (S : Finset ℤ) :
    Lp F Ω (n + 1) S = ∑ x ∈ Ω \ S, w F x S * Lp F Ω n (insert x S) := rfl

lemma w_mono {x : ℤ} {S S' : Finset ℤ} (h : S ⊆ S') : w F x S ≤ w F x S' :=
  Finset.sum_le_sum_of_subset h

/-! ### The cluster weights dominate the activation process -/

theorem Lp_le_T (Λ Ω : Finset ℤ) (hΩ : Ω ⊆ Λ) :
    ∀ (n : ℕ) (S : Finset ℤ), S ⊆ Λ → Lp F Ω n S ≤ T Λ F n S := by
  classical
  intro n
  induction n with
  | zero => intros; simp [Lp, T]
  | succ n ih =>
    intro S hS
    -- the bonds `{u,s}` with `u ∈ Ω \ S`, `s ∈ S`, re-indexed as ordered pairs `x < y`
    let pr : ℤ × ℤ → ℤ × ℤ := fun p => (min p.1 p.2, max p.1 p.2)
    let f : ℤ × ℤ → ℝ≥0∞ := fun q =>
      if q.1 < q.2 ∧ (q.1 ∈ S ∨ q.2 ∈ S) then F (q.2 - q.1).natAbs * T Λ F n (S ∪ {q.1, q.2})
      else 0
    have hinj : Set.InjOn pr ↑((Ω \ S) ×ˢ S) := by
      rintro ⟨u, s⟩ hus ⟨u', s'⟩ hus' h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_sdiff] at hus hus'
      simp only [pr, Prod.mk.injEq] at h
      obtain ⟨⟨_, hu⟩, hs⟩ := hus
      obtain ⟨⟨_, hu'⟩, hs'⟩ := hus'
      have hne : u ≠ s := fun e => hu (e ▸ hs)
      have hne' : u' ≠ s' := fun e => hu' (e ▸ hs')
      rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases lt_or_gt_of_ne hne' with h2 | h2
      · simp only [min_eq_left h1.le, max_eq_right h1.le, min_eq_left h2.le,
          max_eq_right h2.le] at h
        exact Prod.ext h.1 h.2
      · simp only [min_eq_left h1.le, max_eq_right h1.le, min_eq_right h2.le,
          max_eq_left h2.le] at h
        exact absurd (h.1 ▸ hs') hu
      · simp only [min_eq_right h1.le, max_eq_left h1.le, min_eq_left h2.le,
          max_eq_right h2.le] at h
        exact absurd (h.2 ▸ hs') hu
      · simp only [min_eq_right h1.le, max_eq_left h1.le, min_eq_right h2.le,
          max_eq_left h2.le] at h
        exact Prod.ext h.2 h.1
    have hval : ∀ p ∈ (Ω \ S) ×ˢ S,
        F (p.1 - p.2).natAbs * T Λ F n (insert p.1 S) = f (pr p) := by
      rintro ⟨u, s⟩ hp
      simp only [Finset.mem_product, Finset.mem_sdiff] at hp
      obtain ⟨⟨_, hu⟩, hs⟩ := hp
      have hne : u ≠ s := fun e => hu (e ▸ hs)
      have hset : ∀ a b : ℤ, ({a, b} : Finset ℤ) = {b, a} := fun a b => Finset.pair_comm a b
      simp only [f, pr]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [min_eq_left h1.le, max_eq_right h1.le, if_pos ⟨h1, Or.inr hs⟩]
        congr 2
        · omega
        · ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | h)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl h
          · rintro (h | rfl | rfl)
            · exact Or.inr h
            · exact Or.inl rfl
            · exact Or.inr hs
      · rw [min_eq_right h1.le, max_eq_left h1.le, if_pos ⟨h1, Or.inl hs⟩]
        congr 2
        ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (rfl | h)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h
        · rintro (h | rfl | rfl)
          · exact Or.inr h
          · exact Or.inr hs
          · exact Or.inl rfl
    calc Lp F Ω (n + 1) S
        = ∑ u ∈ Ω \ S, ∑ s ∈ S, F (u - s).natAbs * Lp F Ω n (insert u S) := by
          rw [Lp_succ]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [w, Finset.sum_mul]
      _ ≤ ∑ u ∈ Ω \ S, ∑ s ∈ S, F (u - s).natAbs * T Λ F n (insert u S) := by
          refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun s _ => ?_
          refine mul_le_mul_right (ih _ ?_) _
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hΩ (Finset.mem_sdiff.1 hu).1
          · exact hS hz
      _ = ∑ p ∈ (Ω \ S) ×ˢ S, f (pr p) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun s hs => ?_
          exact hval (u, s) (Finset.mem_product.2 ⟨hu, hs⟩)
      _ = ∑ q ∈ ((Ω \ S) ×ˢ S).image pr, f q := (Finset.sum_image hinj).symm
      _ ≤ ∑ q ∈ Λ ×ˢ Λ, f q := by
          refine Finset.sum_le_sum_of_subset ?_
          intro q hq
          obtain ⟨⟨u, s⟩, hp, rfl⟩ := Finset.mem_image.1 hq
          simp only [Finset.mem_product, Finset.mem_sdiff] at hp
          have hu := hΩ hp.1.1
          have hs := hS hp.2
          simp only [Finset.mem_product, pr]
          constructor
          · rcases min_choice u s with h | h <;> rw [h] <;> assumption
          · rcases max_choice u s with h | h <;> rw [h] <;> assumption
      _ = T Λ F (n + 1) S := by
          rw [Finset.sum_product]; rfl

/-! ### Monotonicity, translation, superadditivity -/

lemma Lp_mono_set (Ω : Finset ℤ) :
    ∀ (n : ℕ) (S S' : Finset ℤ), S ⊆ S' → (∀ x ∈ S', x ∉ S → x ∉ Ω) →
      Lp F Ω n S ≤ Lp F Ω n S' := by
  classical
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro S S' hSS' hout
    have hdiff : Ω \ S' = Ω \ S := by
      ext x; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (hSS' h)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => hout x h h2 h1⟩
    rw [Lp_succ, Lp_succ, hdiff]
    refine Finset.sum_le_sum fun x hx => mul_le_mul' (w_mono hSS') (ih _ _ ?_ ?_)
    · exact Finset.insert_subset_insert x hSS'
    · intro y hy hy'
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact absurd (Finset.mem_insert_self _ _) hy'
      · exact hout y hy (fun h => hy' (Finset.mem_insert_of_mem h))

lemma Lp_translate (t : ℤ) (Ω : Finset ℤ) :
    ∀ (n : ℕ) (S : Finset ℤ),
      Lp F (Ω.map (Equiv.addRight t).toEmbedding) n (S.map (Equiv.addRight t).toEmbedding) =
        Lp F Ω n S := by
  classical
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro S
    rw [Lp_succ, Lp_succ, ← Finset.map_sdiff, Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hw : w F ((Equiv.addRight t).toEmbedding x) (S.map (Equiv.addRight t).toEmbedding) =
        w F x S := by
      rw [w, w, Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp
    rw [hw, ← Finset.map_insert, ih]

/-- **Superadditivity** (lower-bound version of the splitting lemma): two disjoint regions
grow independently; the second sees the first only through a fixed source `P ⊆ S₁`. -/
theorem Lp_split_ge (Ω₁ Ω₂ P : Finset ℤ) (hd : Disjoint Ω₁ Ω₂) :
    ∀ (n : ℕ) (S₁ S₂ : Finset ℤ), P ⊆ S₁ → Disjoint S₁ Ω₂ → Disjoint S₂ Ω₁ →
      ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) * (Lp F Ω₁ j S₁ * Lp F Ω₂ (n - j) (P ∪ S₂)) ≤
        Lp F (Ω₁ ∪ Ω₂) n (S₁ ∪ S₂) := by
  classical
  intro n
  induction n with
  | zero => intros; simp [Lp]
  | succ n ih =>
    intro S₁ S₂ hP h1 h2
    -- the two families of admissible new points
    have hsub1 : Ω₁ \ S₁ ⊆ (Ω₁ ∪ Ω₂) \ (S₁ ∪ S₂) := by
      intro x hx
      obtain ⟨hxΩ, hxS⟩ := Finset.mem_sdiff.1 hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hxΩ, ?_⟩
      intro h
      rcases Finset.mem_union.1 h with h | h
      · exact hxS h
      · exact Finset.disjoint_left.1 h2 h hxΩ
    have hsub2 : Ω₂ \ (P ∪ S₂) ⊆ (Ω₁ ∪ Ω₂) \ (S₁ ∪ S₂) := by
      intro x hx
      obtain ⟨hxΩ, hxS⟩ := Finset.mem_sdiff.1 hx
      refine Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hxΩ, ?_⟩
      intro h
      rcases Finset.mem_union.1 h with h | h
      · exact Finset.disjoint_left.1 h1 h hxΩ
      · exact hxS (Finset.mem_union_right _ h)
    have hdisj : Disjoint (Ω₁ \ S₁) (Ω₂ \ (P ∪ S₂)) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hd)
    -- contributions
    have hA : ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
          (Lp F Ω₁ (j + 1) S₁ * Lp F Ω₂ (n - j) (P ∪ S₂)) ≤
        ∑ x ∈ Ω₁ \ S₁, w F x (S₁ ∪ S₂) * Lp F (Ω₁ ∪ Ω₂) n (insert x (S₁ ∪ S₂)) := by
      calc ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
            (Lp F Ω₁ (j + 1) S₁ * Lp F Ω₂ (n - j) (P ∪ S₂))
          = ∑ x ∈ Ω₁ \ S₁, w F x S₁ * ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
              (Lp F Ω₁ j (insert x S₁) * Lp F Ω₂ (n - j) (P ∪ S₂)) := by
            simp only [Lp_succ, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
            ring
        _ ≤ ∑ x ∈ Ω₁ \ S₁, w F x (S₁ ∪ S₂) * Lp F (Ω₁ ∪ Ω₂) n (insert x (S₁ ∪ S₂)) := by
            refine Finset.sum_le_sum fun x hx => mul_le_mul' (w_mono Finset.subset_union_left) ?_
            obtain ⟨hxΩ, _⟩ := Finset.mem_sdiff.1 hx
            rw [← Finset.insert_union]
            refine ih _ _ (hP.trans (Finset.subset_insert _ _)) ?_ h2
            rw [Finset.disjoint_insert_left]
            exact ⟨fun h => Finset.disjoint_left.1 hd hxΩ h, h1⟩
    have hB : ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
          (Lp F Ω₁ j S₁ * Lp F Ω₂ (n - j + 1) (P ∪ S₂)) ≤
        ∑ x ∈ Ω₂ \ (P ∪ S₂), w F x (S₁ ∪ S₂) * Lp F (Ω₁ ∪ Ω₂) n (insert x (S₁ ∪ S₂)) := by
      calc ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
            (Lp F Ω₁ j S₁ * Lp F Ω₂ (n - j + 1) (P ∪ S₂))
          = ∑ x ∈ Ω₂ \ (P ∪ S₂), w F x (P ∪ S₂) * ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
              (Lp F Ω₁ j S₁ * Lp F Ω₂ (n - j) (P ∪ insert x S₂)) := by
            simp only [Lp_succ, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.union_insert]
            ring
        _ ≤ ∑ x ∈ Ω₂ \ (P ∪ S₂), w F x (S₁ ∪ S₂) * Lp F (Ω₁ ∪ Ω₂) n (insert x (S₁ ∪ S₂)) := by
            refine Finset.sum_le_sum fun x hx =>
              mul_le_mul' (w_mono (Finset.union_subset_union hP le_rfl)) ?_
            obtain ⟨hxΩ, _⟩ := Finset.mem_sdiff.1 hx
            rw [← Finset.union_insert]
            refine ih _ _ hP h1 ?_
            rw [Finset.disjoint_insert_left]
            exact ⟨fun h => Finset.disjoint_left.1 hd h hxΩ, h2⟩
    calc ∑ j ∈ range (n + 1 + 1), ((n + 1).choose j : ℝ≥0∞) *
          (Lp F Ω₁ j S₁ * Lp F Ω₂ (n + 1 - j) (P ∪ S₂))
        = ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
            (Lp F Ω₁ (j + 1) S₁ * Lp F Ω₂ (n - j) (P ∪ S₂)) +
          ∑ j ∈ range (n + 1), (n.choose j : ℝ≥0∞) *
            (Lp F Ω₁ j S₁ * Lp F Ω₂ (n - j + 1) (P ∪ S₂)) :=
          (pascal (fun i l => Lp F Ω₁ i S₁ * Lp F Ω₂ l (P ∪ S₂)) n).symm
      _ ≤ ∑ x ∈ Ω₁ \ S₁, w F x (S₁ ∪ S₂) * Lp F (Ω₁ ∪ Ω₂) n (insert x (S₁ ∪ S₂)) +
          ∑ x ∈ Ω₂ \ (P ∪ S₂), w F x (S₁ ∪ S₂) * Lp F (Ω₁ ∪ Ω₂) n (insert x (S₁ ∪ S₂)) :=
          add_le_add hA hB
      _ = ∑ x ∈ (Ω₁ \ S₁) ∪ (Ω₂ \ (P ∪ S₂)),
            w F x (S₁ ∪ S₂) * Lp F (Ω₁ ∪ Ω₂) n (insert x (S₁ ∪ S₂)) :=
          (Finset.sum_union hdisj).symm
      _ ≤ Lp F (Ω₁ ∪ Ω₂) (n + 1) (S₁ ∪ S₂) := by
          rw [Lp_succ]
          exact Finset.sum_le_sum_of_subset (Finset.union_subset hsub1 hsub2)

/-! ### The doubling tree -/

/-- `D_k`: all of `{0, …, 2^k - 1}` activated from `0`. -/
def D (F : ℕ → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ := Lp F (Finset.Ico 0 (2 ^ k)) (2 ^ k - 1) {0}

lemma D_succ (k : ℕ) :
    ((2 ^ (k + 1) - 1).choose (2 ^ k - 1) : ℝ≥0∞) * F (2 ^ k) * (D F k * D F k) ≤ D F (k + 1) := by
  classical
  set N := 2 ^ k - 1 with hN
  have h2k : (2 : ℕ) ^ k = N + 1 := by have := Nat.one_le_two_pow (n := k); omega
  have h2k1 : 2 ^ (k + 1) - 1 = 2 * N + 1 := by rw [pow_succ]; omega
  set Ω₁ : Finset ℤ := Finset.Ico 0 ((2 : ℤ) ^ k)
  set Ω₂ : Finset ℤ := Finset.Ico ((2 : ℤ) ^ k) (2 ^ (k + 1))
  have hd : Disjoint Ω₁ Ω₂ := Finset.Ico_disjoint_Ico_consecutive _ _ _
  have hunion : Ω₁ ∪ Ω₂ = Finset.Ico 0 ((2 : ℤ) ^ (k + 1)) :=
    Finset.Ico_union_Ico_eq_Ico (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; rfl
  have hD : ∀ j, D F j = Lp F (Finset.Ico 0 ((2 : ℤ) ^ j)) (2 ^ j - 1) {0} := fun j => rfl
  -- superadditivity, keeping only the term `j = N`
  have hsplit := Lp_split_ge (F := F) Ω₁ Ω₂ {0} hd (2 * N + 1) {0} ∅ (subset_refl _)
    (by rw [Finset.disjoint_singleton_left]; simp [Ω₂]) (Finset.disjoint_empty_left _)
  try simp only [Finset.union_empty] at hsplit
  rw [hunion] at hsplit
  have hterm := Finset.single_le_sum (f := fun j => ((2 * N + 1).choose j : ℝ≥0∞) *
      (Lp F Ω₁ j {0} * Lp F Ω₂ (2 * N + 1 - j) {0})) (fun _ _ => zero_le)
      (Finset.mem_range.2 (show N < 2 * N + 1 + 1 by omega))
  have hright : F (2 ^ k) * D F k ≤ Lp F Ω₂ (2 * N + 1 - N) {0} := by
    rw [show 2 * N + 1 - N = N + 1 by omega, Lp_succ]
    have hmem : (2 : ℤ) ^ k ∈ Ω₂ \ {0} := by
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton, Ω₂]
      refine ⟨⟨le_rfl, pow_lt_pow_right₀ (by norm_num) (by omega)⟩, by positivity⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => w F x {0} * Lp F Ω₂ N (insert x {0}))
      (fun _ _ => zero_le) hmem)
    have hw : w F ((2 : ℤ) ^ k) {0} = F (2 ^ k) := by
      simp only [w, Finset.sum_singleton, sub_zero]
      congr 1
    rw [hw]
    refine mul_le_mul_right ?_ _
    -- translate the right block back to the left one
    have htr := Lp_translate (F := F) ((2 : ℤ) ^ k) Ω₁ N {0}
    have hΩ : Ω₁.map (Equiv.addRight ((2 : ℤ) ^ k)).toEmbedding = Ω₂ := by
      ext x
      simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding, Equiv.coe_addRight, Ω₁, Ω₂]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; rw [pow_succ]; constructor <;> linarith
      · rintro ⟨h1, h2⟩; refine ⟨x - 2 ^ k, ⟨by linarith, ?_⟩, by ring⟩
        rw [pow_succ] at h2; linarith
    have hS : ({0} : Finset ℤ).map (Equiv.addRight ((2 : ℤ) ^ k)).toEmbedding = {(2 : ℤ) ^ k} := by
      simp
    rw [hΩ, hS] at htr
    show Lp F Ω₁ N {0} ≤ _
    rw [← htr]
    refine Lp_mono_set Ω₂ N _ _ (by simp) ?_
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl
    · exact absurd rfl hx'
    · simp [Ω₂]
  calc ((2 ^ (k + 1) - 1).choose (2 ^ k - 1) : ℝ≥0∞) * F (2 ^ k) * (D F k * D F k)
      = ((2 * N + 1).choose N : ℝ≥0∞) * (Lp F Ω₁ N {0} * (F (2 ^ k) * D F k)) := by
        rw [h2k1, hD k]; ring
    _ ≤ ((2 * N + 1).choose N : ℝ≥0∞) * (Lp F Ω₁ N {0} * Lp F Ω₂ (2 * N + 1 - N) {0}) := by
        gcongr
    _ ≤ Lp F (Finset.Ico 0 ((2 : ℤ) ^ (k + 1))) (2 * N + 1) ({0} : Finset ℤ) := hterm.trans hsplit
    _ = D F (k + 1) := by rw [hD, h2k1]

/-- **The doubling-tree bound (hook-length count, eq. (`65`)), for arbitrary dyadic weights.**
If `E` satisfies `E₀ = 1` and `E_{k+1} ≤ F(2^k) E_k²`, then, with `N = 2^k - 1`,
`D_k ≥ N! · 2^{-(N-k)} · E_k`.  (`2^{N-k} = ∏_{v ≠ root} s(v)` is the hook product of the tree.) -/
theorem D_lower_gen (E : ℕ → ℝ) (hE0 : E 0 = 1) (hEn : ∀ k, 0 ≤ E k)
    (hrec : ∀ k, ENNReal.ofReal (E (k + 1)) ≤ F (2 ^ k) * ENNReal.ofReal (E k * E k)) :
    ∀ k : ℕ, ENNReal.ofReal (((2 ^ k - 1) ! : ℕ) * ((2 : ℝ) ^ k / (2 : ℝ) ^ (2 ^ k - 1)) * E k)
      ≤ D F k := by
  intro k
  induction k with
  | zero => simp [D, Lp, hE0]
  | succ k ih =>
    set N := 2 ^ k - 1 with hN
    have h2k : (2 : ℕ) ^ k = N + 1 := by have := Nat.one_le_two_pow (n := k); omega
    have h2k1 : 2 ^ (k + 1) - 1 = 2 * N + 1 := by rw [pow_succ]; omega
    set t : ℝ := ((N ! : ℕ) : ℝ) * ((2 : ℝ) ^ k / (2 : ℝ) ^ N)
    have ht : 0 ≤ t := by positivity
    -- the real identity behind the recursion
    have hfact : ((2 * N + 1).choose N : ℝ) * (N ! : ℝ) * (N ! : ℝ) * (2 : ℝ) ^ k =
        ((2 * N + 1) ! : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show N ≤ 2 * N + 1 by omega)
      rw [show 2 * N + 1 - N = N + 1 by omega, Nat.factorial_succ] at h
      have h' : ((2 * N + 1).choose N : ℝ) * (N ! : ℝ) * ((N + 1 : ℕ) * (N ! : ℝ)) =
          ((2 * N + 1) ! : ℝ) := by exact_mod_cast h
      rw [← h']
      have : ((2 : ℝ) ^ k) = ((N + 1 : ℕ) : ℝ) := by exact_mod_cast h2k
      rw [this]; ring
    have hid : (((2 ^ (k + 1) - 1) ! : ℕ) : ℝ) * ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 ^ (k + 1) - 1)) =
        ((2 * N + 1).choose N : ℝ) * (t * t) := by
      rw [h2k1, ← hfact]
      simp only [t]
      rw [pow_succ, show 2 * N + 1 = N + N + 1 by ring, pow_succ, pow_add]
      field_simp
    calc ENNReal.ofReal ((((2 ^ (k + 1) - 1) ! : ℕ) : ℝ) *
          ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 ^ (k + 1) - 1)) * E (k + 1))
        = ((2 * N + 1).choose N : ℝ≥0∞) * ENNReal.ofReal (t * t) * ENNReal.ofReal (E (k + 1)) := by
          rw [hid, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ((2 * N + 1).choose N : ℝ≥0∞) * ENNReal.ofReal (t * t) *
            (F (2 ^ k) * ENNReal.ofReal (E k * E k)) := mul_le_mul_right (hrec k) _
      _ = ((2 ^ (k + 1) - 1).choose N : ℝ≥0∞) * F (2 ^ k) *
            (ENNReal.ofReal (t * E k) * ENNReal.ofReal (t * E k)) := by
          rw [h2k1, ← ENNReal.ofReal_mul (mul_nonneg ht (hEn k)),
            show t * E k * (t * E k) = (t * t) * (E k * E k) by ring,
            ENNReal.ofReal_mul (mul_nonneg ht ht)]
          ring
      _ ≤ ((2 ^ (k + 1) - 1).choose N : ℝ≥0∞) * F (2 ^ k) * (D F k * D F k) :=
          mul_le_mul_right (mul_le_mul' ih ih) _
      _ ≤ D F (k + 1) := D_succ k

end

end Thm2
