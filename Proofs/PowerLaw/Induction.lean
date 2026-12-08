import PowerLaw.Main

/-!
# The bootstrap: induction over the truncation scale

For every truncation `R`, every `x`, every `O` supported on at most two sites at distance
`≥ ρ` from `x`, and every `t ≥ 0`:
`‖[O, τ^{H_{≤R}}_t A]‖ ≤ ‖O‖ ‖A‖ G(ρ, t)`.
The proof is by strong induction on the number of terms of diameter `≤ R`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace PowerLaw

open LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄] {ι : Type*} [Fintype ι]

section trunc

variable (Ψ : ι → 𝔄) (S : ι → Finset ℤ)

omit [Fintype ι] in
lemma trunc_sa (hsa : ∀ i, IsSelfAdjoint (Ψ i)) (R : ℝ) (i : ι) :
    IsSelfAdjoint (trunc Ψ S R i) := by
  unfold trunc; split_ifs
  · exact hsa i
  · exact IsSelfAdjoint.zero 𝔄

omit [Fintype ι] in
lemma trunc_comm {loc : Set ℤ → Set 𝔄}
    (hcomm : ∀ i (a : 𝔄) (Q : Set ℤ), a ∈ loc Q → Disjoint (S i : Set ℤ) Q → Commute (Ψ i) a)
    (R : ℝ) : ∀ i (a : 𝔄) (Q : Set ℤ), a ∈ loc Q → Disjoint (S i : Set ℤ) Q →
      Commute (trunc Ψ S R i) a := by
  intro i a Q ha hd
  unfold trunc; split_ifs
  · exact hcomm i a Q ha hd
  · exact Commute.zero_left a

omit [Fintype ι] in
lemma trunc_commΨ (hΨΨ : ∀ i j, Disjoint (S j) (S i) → Commute (Ψ j) (Ψ i)) (R : ℝ) :
    ∀ i j, Disjoint (S j) (S i) → Commute (trunc Ψ S R j) (trunc Ψ S R i) := by
  intro i j hd
  unfold trunc; split_ifs
  · exact hΨΨ i j hd
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

omit [Fintype ι] in
lemma trunc_norm_le (R : ℝ) (i : ι) : ‖trunc Ψ S R i‖ ≤ ‖Ψ i‖ := by
  unfold trunc; split_ifs <;> simp

end trunc

/-- **The bootstrap.** -/
theorem bootstrap_bound (P : Params) (loc : Set ℤ → Set 𝔄)
    (hloc : ∀ (P Q : Set ℤ) (a b : 𝔄), a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b)
    (Ψ : ι → 𝔄) (S : ι → Finset ℤ) (hsa : ∀ i, IsSelfAdjoint (Ψ i))
    (hne : ∀ i, (S i).Nonempty) (hS2 : ∀ i, (S i).card ≤ 2) (hΨ : ∀ i, Ψ i ∈ loc (S i))
    (J₀ : ℝ) (hJ₀ : 0 ≤ J₀) (hv : P.v = 4 * Real.exp 1 * J₀)
    (hnorm : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ S i), ‖Ψ i‖ ≤ J₀)
    (htail : ∀ z (R : ℝ), 1 ≤ R →
      ∑ i ∈ univ.filter (fun i => z ∈ S i ∧ R < dm (S i)), ‖Ψ i‖ ≤ P.J * R ^ (1 - P.α)) :
    ∀ (n : ℕ) (R : ℝ), (univ.filter (fun i => dm (S i) ≤ R)).card = n →
      ∀ (x : ℤ) (Z : Finset ℤ), Z.card ≤ 2 → ∀ (O A : 𝔄), O ∈ loc Z → A ∈ loc {x} →
      ∀ ρ : ℕ, (∀ z ∈ Z, ρ ≤ nd x z) → ∀ t : ℝ, 0 ≤ t →
      ‖comm O (τ (∑ i, trunc Ψ S R i) t A)‖ ≤ ‖O‖ * ‖A‖ * P.G ρ t := by
  have hcomm : ∀ i (a : 𝔄) (Q : Set ℤ), a ∈ loc Q → Disjoint (S i : Set ℤ) Q →
      Commute (Ψ i) a := fun i a Q ha hd => hloc _ _ _ _ (hΨ i) ha hd
  have hΨΨ : ∀ i j, Disjoint (S j) (S i) → Commute (Ψ j) (Ψ i) := fun i j hd =>
    hloc _ _ _ _ (hΨ j) (hΨ i) (Finset.disjoint_coe.mpr hd)
  have hnormT : ∀ R z, ∑ i ∈ univ.filter (fun i => z ∈ S i), ‖trunc Ψ S R i‖ ≤ J₀ :=
    fun R z => le_trans (Finset.sum_le_sum (fun i _ => trunc_norm_le Ψ S R i)) (hnorm z)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hn x Z hZ O A hO hA ρ hρ t ht
  have hHsa : IsSelfAdjoint (∑ i, trunc Ψ S R i) :=
    isSelfAdjoint_sum _ (fun i _ => trunc_sa Ψ S hsa R i)
  have htriv : ‖comm O (τ (∑ i, trunc Ψ S R i) t A)‖ ≤ 2 * ‖O‖ * ‖A‖ :=
    norm_comm_τ_le_two hHsa t O A
  by_cases hρ0 : ρ = 0
  · simp only [Params.G, hρ0, ↓reduceIte]; linarith
  have hρ1 : 1 ≤ ρ := Nat.one_le_iff_ne_zero.mpr hρ0
  have hρr : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  set R' : ℝ := (ρ : ℝ) ^ P.σ with hR'
  have hR'1 : 1 ≤ R' := Real.one_le_rpow hρr P.hσ0.le
  have hρR' : (ρ : ℝ) / R' = (ρ : ℝ) ^ (1 - P.σ) := by
    rw [hR', rpow_sub (by linarith), rpow_one]
  have hT := P.T_nonneg ht
  have hpow : 0 ≤ (ρ : ℝ) ^ (-P.β) := by positivity
  -- it suffices to prove the non-saturated bound
  suffices hmain : ‖comm O (τ (∑ i, trunc Ψ S R i) t A)‖ ≤
      ‖O‖ * ‖A‖ * (4 * Real.exp (P.v * t - (ρ : ℝ) ^ (1 - P.σ)) + P.T t * (ρ : ℝ) ^ (-P.β)) by
    simp only [Params.G, hρ0, ↓reduceIte]
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (by linarith) hmain
  by_cases hcase : ∃ i0, dm (S i0) ≤ R ∧ R' < dm (S i0)
  · -- a genuine long-range part: Duhamel + induction hypothesis
    obtain ⟨i0, hi0R, hi0R'⟩ := hcase
    have hRR' : R' < R := lt_of_lt_of_le hi0R' hi0R
    set p : ι → Prop := fun i => R' < dm (S i) ∧ dm (S i) ≤ R with hp
    set H0 := ∑ i, trunc Ψ S R' i with hH0
    set H1 := ∑ i ∈ univ.filter p, Ψ i with hH1
    have hsplit : ∑ i, trunc Ψ S R i = H0 + H1 := by
      rw [hH0, hH1, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [trunc]
      by_cases h1 : dm (S i) ≤ R'
      · have h2 : dm (S i) ≤ R := le_trans h1 hRR'.le
        simp [h1, h2, not_lt.mpr h1]
      · by_cases h2 : dm (S i) ≤ R
        · simp [h1, h2, lt_of_not_ge h1]
        · simp [h1, h2]
    have hH0sa : IsSelfAdjoint H0 := isSelfAdjoint_sum _ (fun i _ => trunc_sa Ψ S hsa R' i)
    have hH1sa : IsSelfAdjoint H1 := isSelfAdjoint_sum _ (fun i _ => hsa i)
    -- the induction hypothesis at scale R'
    have hlt : (univ.filter (fun i => dm (S i) ≤ R')).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i0, by simp [hi0R], by simp [not_le.mpr hi0R']⟩
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi ⊢; linarith
    have IH := ih _ hlt R' rfl
    -- bound on the long-range commutator
    set W : Finset ℤ := univ.biUnion S with hW
    set M : ℝ := ‖A‖ * (P.J * R' ^ (1 - P.α) * (2 * P.SB t)) with hM
    have hGt : ∀ z, 0 ≤ P.G (nd x z) t := fun z => P.G_nonneg _ ht
    have hM' : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖comm H1 (τ H0 s A)‖ ≤ M := by
      intro s hs
      rw [hH1, comm_sum_left]
      have hterm : ∀ i ∈ univ.filter p, ‖comm (Ψ i) (τ H0 s A)‖ ≤
          ‖A‖ * (‖Ψ i‖ * ∑ z ∈ S i, P.G (nd x z) t) := by
        intro i _
        obtain ⟨z0, hz0, hmin⟩ := Finset.exists_min_image (S i) (nd x) (hne i)
        have h := IH x (S i) (hS2 i) (Ψ i) A (hΨ i) hA (nd x z0) hmin s hs.1
        calc ‖comm (Ψ i) (τ H0 s A)‖ ≤ ‖Ψ i‖ * ‖A‖ * P.G (nd x z0) s := h
          _ ≤ ‖Ψ i‖ * ‖A‖ * P.G (nd x z0) t := by gcongr; exact P.G_mono hs.1 hs.2 _
          _ ≤ ‖Ψ i‖ * ‖A‖ * ∑ z ∈ S i, P.G (nd x z) t := by
              gcongr
              exact Finset.single_le_sum (fun z _ => hGt z) hz0
          _ = _ := by ring
      calc ‖∑ i ∈ univ.filter p, comm (Ψ i) (τ H0 s A)‖
          ≤ ∑ i ∈ univ.filter p, ‖comm (Ψ i) (τ H0 s A)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ univ.filter p, ‖A‖ * (‖Ψ i‖ * ∑ z ∈ S i, P.G (nd x z) t) :=
            Finset.sum_le_sum hterm
        _ = ‖A‖ * ∑ z ∈ W, P.G (nd x z) t *
              ∑ i ∈ (univ.filter p).filter (fun i => z ∈ S i), ‖Ψ i‖ := by
            rw [← Finset.mul_sum]
            congr 1
            have hSW : ∀ i, ∑ z ∈ S i, P.G (nd x z) t =
                ∑ z ∈ W, if z ∈ S i then P.G (nd x z) t else 0 := by
              intro i
              rw [← Finset.sum_filter]
              congr 1
              ext z; simp only [mem_filter, hW, mem_biUnion, mem_univ, true_and]
              constructor
              · intro hz; exact ⟨⟨i, hz⟩, hz⟩
              · intro h; exact h.2
            simp_rw [hSW, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro z _
            rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> ring
        _ ≤ ‖A‖ * ∑ z ∈ W, P.G (nd x z) t * (P.J * R' ^ (1 - P.α)) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply Finset.sum_le_sum
            intro z _
            apply mul_le_mul_of_nonneg_left _ (hGt z)
            calc ∑ i ∈ (univ.filter p).filter (fun i => z ∈ S i), ‖Ψ i‖
                ≤ ∑ i ∈ univ.filter (fun i => z ∈ S i ∧ R' < dm (S i)), ‖Ψ i‖ := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro i hi
                    simp only [mem_filter, mem_univ, true_and, hp] at hi ⊢
                    exact ⟨hi.2, hi.1.1⟩
                  · intro _ _ _; exact norm_nonneg _
              _ ≤ _ := htail z R' hR'1
        _ = ‖A‖ * (P.J * R' ^ (1 - P.α) * ∑ z ∈ W, P.G (nd x z) t) := by
            congr 1; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring
        _ ≤ M := by
            rw [hM]
            have hJ := P.hJ
            have : ∑ z ∈ W, P.G (nd x z) t ≤ 2 * P.SB t :=
              sum_sites_le (fun n => P.G n t) (P.SB t) (fun s => P.sum_G_le ht s) x W
            gcongr
    have hduh := duhamel hH0sa hH1sa O A t M ht hM'
    rw [← hsplit] at hduh
    -- the short-range part
    have hsr := short_range loc hloc (trunc Ψ S R') S (trunc_sa Ψ S hsa R') hne hS2
      (trunc_comm Ψ S hcomm R') (trunc_commΨ Ψ S hΨΨ R') J₀ hJ₀ (hnormT R') R' hR'1
      (fun i hi => by simp [trunc, not_le.mpr hi]) x Z hZ O A hO hA ρ hρ1 hρ t ht
    rw [← hH0, hρR', ← hv] at hsr
    -- R'^{1-α} = ρ^{-β}
    have hRpow : R' ^ (1 - P.α) = (ρ : ℝ) ^ (-P.β) := by
      rw [hR', ← rpow_mul (by linarith), Params.β]; congr 1; ring
    have hboot := P.bootstrap ht
    have hO0 := norm_nonneg O
    have hA0 := norm_nonneg A
    calc ‖comm O (τ (∑ i, trunc Ψ S R i) t A)‖
        ≤ ‖comm O (τ H0 t A)‖ + 2 * ‖O‖ * (M * t) := hduh
      _ ≤ ‖O‖ * ‖A‖ * (4 * Real.exp (P.v * t - (ρ : ℝ) ^ (1 - P.σ))) +
            ‖O‖ * ‖A‖ * ((4 * t * P.J * P.SB t) * (ρ : ℝ) ^ (-P.β)) := by
          rw [hM, hRpow]
          have : 2 * ‖O‖ * (‖A‖ * (P.J * (ρ : ℝ) ^ (-P.β) * (2 * P.SB t)) * t) =
              ‖O‖ * ‖A‖ * ((4 * t * P.J * P.SB t) * (ρ : ℝ) ^ (-P.β)) := by ring
          linarith
      _ ≤ ‖O‖ * ‖A‖ * (4 * Real.exp (P.v * t - (ρ : ℝ) ^ (1 - P.σ))) +
            ‖O‖ * ‖A‖ * (P.T t * (ρ : ℝ) ^ (-P.β)) := by gcongr
      _ = _ := by ring
  · -- no term of diameter in (R', R]: purely short-range
    push Not at hcase
    have hsr := short_range loc hloc (trunc Ψ S R) S (trunc_sa Ψ S hsa R) hne hS2
      (trunc_comm Ψ S hcomm R) (trunc_commΨ Ψ S hΨΨ R) J₀ hJ₀ (hnormT R) R' hR'1
      (fun i hi => by
        simp only [trunc]
        split_ifs with h
        · exact absurd hi (not_lt.mpr (hcase i h))
        · rfl) x Z hZ O A hO hA ρ hρ1 hρ t ht
    rw [hρR', ← hv] at hsr
    have : 0 ≤ ‖O‖ * ‖A‖ * (P.T t * (ρ : ℝ) ^ (-P.β)) := by positivity
    calc _ ≤ _ := hsr
      _ ≤ _ := by rw [mul_add]; linarith

end PowerLaw
