import TwoBody.Setting

/-!
# Counting lemmas for two-body interactions

The pair hypothesis `hJ` says that for `u ≠ w`, the terms supported on `{u, w}` have total norm
`≤ J |u - w|^{-α}`. From it we derive:
* `regroup`: sums over terms through a site `z` become sums over the other endpoint;
* `tail_site`: `∑_{i ∋ z, len i > k} ‖Φ i‖ ≤ 2J k^{1-α}/(α-1)`;
* `cross_le`: the terms crossing the boundary of a union of two intervals have total norm
  `≤ C_cross`, uniformly in the intervals.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄)

namespace Model

/-- The endpoint of term `i` other than `z`. -/
def other (i : M.ι) (z : ℤ) : ℤ := if M.p i = z then M.q i else M.p i

lemma S_eq_other {i : M.ι} {z : ℤ} (hz : z ∈ M.S i) : M.S i = {z, M.other i z} := by
  unfold S other at *
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h
  · simp [h]
  · subst h
    by_cases hp : M.p i = M.q i
    · simp [hp]
    · simp [hp, Finset.pair_comm]

lemma len_eq_other {i : M.ι} {z : ℤ} (hz : z ∈ M.S i) :
    M.len i = |(z : ℝ) - M.other i z| := by
  unfold len other
  unfold S at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases hp : M.p i = z
  · simp [hp]
  · have hq : M.q i = z := by tauto
    simp [hp, hq, abs_sub_comm]

/-- The pair hypothesis. -/
def PairBound (α J : ℝ) : Prop :=
  ∀ u w : ℤ, u ≠ w → ∑ i ∈ univ.filter (fun i => M.S i = {u, w}), ‖M.Φ i‖ ≤
    J * |(u : ℝ) - w| ^ (-α)

/-- All sites appearing in the interaction. -/
def sites : Finset ℤ := univ.biUnion M.S

lemma mem_sites {i : M.ι} {z : ℤ} (h : z ∈ M.S i) : z ∈ M.sites := by
  unfold sites; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩

/-- **Regrouping by the other endpoint.** -/
lemma regroup {α J : ℝ} (hJ : M.PairBound α J) (z : ℤ) (P : M.ι → Prop)
    (hP : ∀ i, P i → 0 < M.len i) (f : ℤ → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ i ∈ univ.filter (fun i => z ∈ M.S i ∧ P i), ‖M.Φ i‖ * f (M.other i z) ≤
      ∑ w ∈ (univ.filter (fun i => z ∈ M.S i ∧ P i)).image (fun i => M.other i z),
        J * |(z : ℝ) - w| ^ (-α) * f w := by
  set s := univ.filter (fun i => z ∈ M.S i ∧ P i)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => M.other i z)
    (t := s.image (fun i => M.other i z)) (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.sum_le_sum
  intro w hw
  obtain ⟨i0, hi0, hw0⟩ := Finset.mem_image.mp hw
  have hi0' := (Finset.mem_filter.mp hi0).2
  have hne : z ≠ w := by
    intro h
    have := hP i0 hi0'.2
    rw [M.len_eq_other hi0'.1, hw0, h, sub_self, abs_zero] at this
    exact lt_irrefl _ this
  calc ∑ i ∈ s.filter (fun i => M.other i z = w), ‖M.Φ i‖ * f (M.other i z)
      = (∑ i ∈ s.filter (fun i => M.other i z = w), ‖M.Φ i‖) * f w := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi; rw [(Finset.mem_filter.mp hi).2]
    _ ≤ (∑ i ∈ univ.filter (fun i => M.S i = {z, w}), ‖M.Φ i‖) * f w := by
        gcongr
        · exact hf w
        · intro i hi
          simp only [Finset.mem_filter, s, Finset.mem_univ, true_and] at hi ⊢
          rw [M.S_eq_other hi.1.1, hi.2]
    _ ≤ J * |(z : ℝ) - w| ^ (-α) * f w := by
        gcongr
        · exact hf w
        · exact hJ z w hne

/-- Tail over `ℕ`: `∑_{n ∈ s, n > k} n^{-α} ≤ k^{1-α}/(α-1)`. -/
lemma nat_tail {α : ℝ} (hα : 1 < α) (k : ℕ) (hk : 1 ≤ k) (s : Finset ℕ) :
    ∑ n ∈ s, (if k < n then (n : ℝ) ^ (-α) else 0) ≤ (k : ℝ) ^ (1 - α) / (α - 1) := by
  rw [← Finset.sum_filter]
  have h := Params.tail_le (γ := α - 1) (by linarith) k hk (s.filter (fun n => k < n))
    (fun n hn => (Finset.mem_filter.mp hn).2)
  simp only [show -((α - 1) + 1) = -α by ring, show -(α - 1) = 1 - α by ring] at h
  exact h

/-- **Tail through a site.** -/
lemma tail_site {α J : ℝ} (hα : 1 < α) (hJ0 : 0 ≤ J) (hJ : M.PairBound α J) (z : ℤ)
    (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ univ.filter (fun i => z ∈ M.S i ∧ (k : ℝ) < M.len i), ‖M.Φ i‖ ≤
      2 * J * ((k : ℝ) ^ (1 - α) / (α - 1)) := by
  have hreg := M.regroup hJ z (fun i => (k : ℝ) < M.len i)
    (fun i h => lt_of_le_of_lt (Nat.cast_nonneg k) h) (fun _ => 1) (fun _ => zero_le_one)
  simp only [mul_one] at hreg
  refine le_trans hreg ?_
  set T := (univ.filter (fun i => z ∈ M.S i ∧ (k : ℝ) < M.len i)).image (fun i => M.other i z)
  have hT : ∀ w ∈ T, k < nd z w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    have hi' := (Finset.mem_filter.mp hi).2
    have := hi'.2
    rw [M.len_eq_other hi'.1, ← nd_cast] at this
    have hsym : nd (M.other i z) z = nd z (M.other i z) := by unfold nd; omega
    rw [← hsym]; exact_mod_cast this
  calc ∑ w ∈ T, J * |(z : ℝ) - w| ^ (-α)
      = J * ∑ w ∈ T, (fun n : ℕ => if k < n then (n : ℝ) ^ (-α) else 0) (nd z w) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w hw
        simp only [hT w hw, ↓reduceIte, nd_cast, abs_sub_comm]
    _ ≤ J * (2 * ((k : ℝ) ^ (1 - α) / (α - 1))) := by
        gcongr
        exact sum_sites_le _ _ (fun s => nat_tail hα k hk s) z T
    _ = _ := by ring

/-- A ball in `ℤ`. -/
def ball (c : ℤ) (n : ℕ) : Finset ℤ := Finset.Icc (c - n) (c + n)

/-- A union of two balls of the same radius. -/
def Λ2 (a b : ℤ) (n : ℕ) : Finset ℤ := ball a n ∪ ball b n

lemma len_of_mem {i : M.ι} {z1 z2 : ℤ} (h1 : z1 ∈ M.S i) (h2 : z2 ∈ M.S i) (hne : z1 ≠ z2) :
    M.len i = |(z1 : ℝ) - z2| := by
  unfold len
  unfold S at h1 h2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact abs_sub_comm _ _
  · exact absurd rfl hne

/-- A term crossing the boundary of `Λ2 a b n` has an endpoint `z` and a boundary point `e`
with `|z - e| < len`. -/
lemma cross_witness {i : M.ι} {a b : ℤ} {n : ℕ} (h1 : ¬ Disjoint (M.S i) (Λ2 a b n))
    (h2 : ¬ M.S i ⊆ Λ2 a b n) :
    ∃ e ∈ ({a - n, a + n, b - n, b + n} : Finset ℤ), ∃ z ∈ M.S i,
      ((nd e z : ℕ) : ℝ) < M.len i := by
  obtain ⟨z1, hz1S, hz1Λ⟩ := Finset.not_disjoint_iff.mp h1
  obtain ⟨z2, hz2S, hz2Λ⟩ := Finset.not_subset.mp h2
  have hne : z1 ≠ z2 := fun h => hz2Λ (h ▸ hz1Λ)
  rw [M.len_of_mem hz1S hz2S hne]
  have habs : |(z1 : ℝ) - z2| = (((z1 - z2).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs]; push_cast; rfl
  rw [habs]
  simp only [Λ2, ball, Finset.mem_union, Finset.mem_Icc, not_or, not_and_or, not_le] at hz1Λ hz2Λ
  have key : ∀ e : ℤ, (nd e z1 < (z1 - z2).natAbs) →
      ((nd e z1 : ℕ) : ℝ) < (((z1 - z2).natAbs : ℕ) : ℝ) := fun e h => by exact_mod_cast h
  rcases hz1Λ with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
  · rcases hz2Λ.1 with h | h
    · exact ⟨a - n, by simp, z1, hz1S, key _ (by unfold nd; omega)⟩
    · exact ⟨a + n, by simp, z1, hz1S, key _ (by unfold nd; omega)⟩
  · rcases hz2Λ.2 with h | h
    · exact ⟨b - n, by simp, z1, hz1S, key _ (by unfold nd; omega)⟩
    · exact ⟨b + n, by simp, z1, hz1S, key _ (by unfold nd; omega)⟩

/-- `∑_{k ∈ s} T(k) ≤ S_T` for the site-tail profile `T`. -/
def Tprof (α J J₀ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then J₀ else 2 * J * ((k : ℝ) ^ (1 - α) / (α - 1))

def ST (α J J₀ : ℝ) : ℝ := J₀ + 2 * J * (1 + 1 / (α - 2)) / (α - 1)

lemma Tprof_sum {α J J₀ : ℝ} (hα : 2 < α) (hJ0 : 0 ≤ J) (hJ₀ : 0 ≤ J₀) (s : Finset ℕ) :
    ∑ k ∈ s, Tprof α J J₀ k ≤ ST α J J₀ := by
  have hα1 : 0 < α - 1 := by linarith
  rw [← Finset.sum_filter_add_sum_filter_not s (fun k => k = 0)]
  have h0 : ∑ k ∈ s.filter (fun k => k = 0), Tprof α J J₀ k ≤ J₀ := by
    calc ∑ k ∈ s.filter (fun k => k = 0), Tprof α J J₀ k
        ≤ ∑ k ∈ ({0} : Finset ℕ), Tprof α J J₀ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_filter] at hk; simp [hk.2]
          · intro k _ _; unfold Tprof; split_ifs <;> positivity
      _ = J₀ := by simp [Tprof]
  have h1 : ∑ k ∈ s.filter (fun k => ¬ k = 0), Tprof α J J₀ k ≤
      2 * J * (1 + 1 / (α - 2)) / (α - 1) := by
    have hsplit : ∑ k ∈ s.filter (fun k => ¬ k = 0), Tprof α J J₀ k =
        2 * J / (α - 1) * ∑ k ∈ s.filter (fun k => ¬ k = 0), (k : ℝ) ^ (1 - α) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_filter] at hk
      simp only [Tprof, hk.2, ↓reduceIte]; ring
    rw [hsplit]
    have hsum : ∑ k ∈ s.filter (fun k => ¬ k = 0), (k : ℝ) ^ (1 - α) ≤ 1 + 1 / (α - 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun k => k = 1)]
      have e1 : ∑ k ∈ (s.filter (fun k => ¬ k = 0)).filter (fun k => k = 1), (k : ℝ) ^ (1 - α)
          ≤ 1 := by
        calc _ ≤ ∑ k ∈ ({1} : Finset ℕ), (k : ℝ) ^ (1 - α) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro k hk; simp only [Finset.mem_filter] at hk; simp [hk.2]
              · intro k _ _; positivity
          _ = 1 := by simp
      have e2 := nat_tail (α := α - 1) (by linarith) 1 le_rfl
        ((s.filter (fun k => ¬ k = 0)).filter (fun k => ¬ k = 1))
      have e3 : ∑ k ∈ (s.filter (fun k => ¬ k = 0)).filter (fun k => ¬ k = 1),
          (k : ℝ) ^ (1 - α) = ∑ k ∈ (s.filter (fun k => ¬ k = 0)).filter (fun k => ¬ k = 1),
          (if 1 < k then (k : ℝ) ^ (-(α - 1)) else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_filter] at hk
        have : 1 < k := by omega
        simp only [this, ↓reduceIte]; congr 1; ring
      rw [e3]
      have e4 : ((1 : ℕ) : ℝ) ^ (1 - (α - 1)) / (α - 1 - 1) = 1 / (α - 2) := by
        simp; ring_nf
      linarith
    have : 0 ≤ 2 * J / (α - 1) := by positivity
    calc 2 * J / (α - 1) * ∑ k ∈ s.filter (fun k => ¬ k = 0), (k : ℝ) ^ (1 - α)
        ≤ 2 * J / (α - 1) * (1 + 1 / (α - 2)) := by gcongr
      _ = _ := by ring
  unfold ST; linarith

/-- **Crossing terms.** -/
def Ccross (α J J₀ : ℝ) : ℝ := 8 * ST α J J₀

lemma cross_le {α J J₀ : ℝ} (hα : 2 < α) (hJ0 : 0 ≤ J) (hJ₀ : 0 ≤ J₀)
    (hJ : M.PairBound α J) (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ J₀)
    (a b : ℤ) (n : ℕ) (P : M.ι → Prop) :
    ∑ j ∈ univ.filter (fun j => P j ∧ ¬ Disjoint (M.S j) (Λ2 a b n) ∧ ¬ M.S j ⊆ Λ2 a b n),
      ‖M.Φ j‖ ≤ Ccross α J J₀ := by
  set E : Finset ℤ := {a - n, a + n, b - n, b + n}
  set C := univ.filter (fun j => P j ∧ ¬ Disjoint (M.S j) (Λ2 a b n) ∧ ¬ M.S j ⊆ Λ2 a b n)
  set F : ℤ → ℤ → M.ι → ℝ := fun e z j =>
    if z ∈ M.S j ∧ ((nd e z : ℕ) : ℝ) < M.len j then ‖M.Φ j‖ else 0
  have step1 : ∑ j ∈ C, ‖M.Φ j‖ ≤ ∑ j ∈ C, ∑ e ∈ E, ∑ z ∈ M.sites, F e z j := by
    apply Finset.sum_le_sum
    intro j hj
    simp only [C, Finset.mem_filter] at hj
    obtain ⟨e, he, z, hz, hlt⟩ := M.cross_witness hj.2.2.1 hj.2.2.2
    have hF : ∀ e z, 0 ≤ F e z j := fun e z => by simp only [F]; split_ifs <;> simp
    calc ‖M.Φ j‖ = F e z j := by simp [F, hz, hlt]
      _ ≤ ∑ z ∈ M.sites, F e z j :=
          Finset.single_le_sum (fun z _ => hF e z) (M.mem_sites hz)
      _ ≤ ∑ e ∈ E, ∑ z ∈ M.sites, F e z j :=
          Finset.single_le_sum (f := fun e => ∑ z ∈ M.sites, F e z j)
            (fun e _ => Finset.sum_nonneg (fun z _ => hF e z)) he
  have step2 : ∀ e z, ∑ j ∈ C, F e z j ≤ Tprof α J J₀ (nd e z) := by
    intro e z
    have hsub : ∑ j ∈ C, F e z j ≤
        ∑ j ∈ univ.filter (fun j => z ∈ M.S j ∧ ((nd e z : ℕ) : ℝ) < M.len j), ‖M.Φ j‖ := by
      calc ∑ j ∈ C, F e z j ≤ ∑ j, F e z j := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro j _ _; simp only [F]; split_ifs <;> simp
        _ = _ := by rw [Finset.sum_filter]
    refine le_trans hsub ?_
    unfold Tprof
    split_ifs with h0
    · refine le_trans ?_ (hsite z)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
      · intro _ _ _; exact norm_nonneg _
    · exact M.tail_site (by linarith) hJ0 hJ z (nd e z) (Nat.one_le_iff_ne_zero.mpr h0)
  calc ∑ j ∈ C, ‖M.Φ j‖ ≤ ∑ j ∈ C, ∑ e ∈ E, ∑ z ∈ M.sites, F e z j := step1
    _ = ∑ e ∈ E, ∑ z ∈ M.sites, ∑ j ∈ C, F e z j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e _; rw [Finset.sum_comm]
    _ ≤ ∑ e ∈ E, ∑ z ∈ M.sites, Tprof α J J₀ (nd e z) := by
        gcongr with e _ z _; exact step2 e z
    _ ≤ ∑ e ∈ E, 2 * ST α J J₀ := by
        gcongr with e _
        exact sum_sites_le _ _ (fun s => Tprof_sum hα hJ0 hJ₀ s) e M.sites
    _ = E.card * (2 * ST α J J₀) := by simp
    _ ≤ 4 * (2 * ST α J J₀) := by
        have hST : 0 ≤ ST α J J₀ := by
          unfold ST
          have : 0 < α - 2 := by linarith
          have : 0 < α - 1 := by linarith
          positivity
        gcongr
        exact_mod_cast Finset.card_le_four
    _ = Ccross α J J₀ := by unfold Ccross; ring

end Model

end TwoBody
