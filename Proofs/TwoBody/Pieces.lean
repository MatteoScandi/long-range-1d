import TwoBody.Counting

/-!
# Short-range input and strictly local pieces

* `sr_bound`: the exponential Lieb–Robinson bound for any subfamily of terms of length `≤ χ`,
  at decay rate `μ = 1/χ`, with velocity `v = 4 e J₀`.
* `restrict_err`: short-range dynamics restricted to a union of two balls of radius `n`
  around `{c, d}` approximates the full short-range dynamics of `Q ∈ loc {c, d}`, with error
  `≤ (4 e C_cross / v) ‖Q‖ e^{vs - n/χ}`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄)

namespace Model

lemma diam_S (i : M.ι) : diam (M.S i : Set ℤ) = M.len i := by
  simp [S, len, Metric.diam_pair, Int.dist_eq]

/-- The velocity of the short-range part. -/
def vel (J₀ : ℝ) : ℝ := 4 * Real.exp 1 * J₀

/-- **Short-range Lieb–Robinson bound.** -/
lemma sr_bound {J₀ χ : ℝ} (hJ₀ : 0 ≤ J₀) (hχ : 1 ≤ χ)
    (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ J₀)
    (P : M.ι → Prop) (hP : ∀ i, P i → M.len i ≤ χ)
    (A B : 𝔄) (X Y : Finset ℤ) (hA : A ∈ M.loc (X : Set ℤ)) (hB : B ∈ M.loc (Y : Set ℤ))
    (s : ℝ) (hs : 0 ≤ s) :
    ‖LiebRobinson.comm A (τ (M.Hpart P) s B)‖ ≤ ‖LiebRobinson.comm A B‖ +
      2 * ‖A‖ * ‖B‖ * (Real.exp (vel J₀ * s) - 1) *
        ∑ x ∈ X, Real.exp (-((1 / χ) * infDist x (Y : Set ℤ))) := by
  set Ψ : M.ι → 𝔄 := fun i => if P i then M.Φ i else 0 with hΨ
  have hH : M.Hpart P = ∑ i, Ψ i := M.Hpart_eq_sum_ite P
  have hsaΨ : ∀ i, IsSelfAdjoint (Ψ i) := fun i => by
    simp only [hΨ]; split_ifs
    · exact M.sa i
    · exact IsSelfAdjoint.zero 𝔄
  have hcomm : ∀ i (a : 𝔄) (Z : Finset ℤ), a ∈ M.loc (Z : Set ℤ) → Disjoint (M.S i) Z →
      Commute (Ψ i) a := fun i a Z ha hd => by
    simp only [hΨ]; split_ifs
    · exact M.comm (M.mem_S i) ha (Finset.disjoint_coe.mpr hd)
    · exact Commute.zero_left a
  have hΨΨ : ∀ i j, Disjoint (M.S j) (M.S i) → Commute (Ψ j) (Ψ i) := fun i j hd => by
    simp only [hΨ]; split_ifs
    · exact M.comm (M.mem_S j) (M.mem_S i) (Finset.disjoint_coe.mpr hd)
    · exact Commute.zero_right _
    · exact Commute.zero_left _
    · exact Commute.zero_left _
  have hμ : (0 : ℝ) ≤ 1 / χ := by positivity
  have hwt : ∀ z, ∑ j ∈ univ.filter (fun j => z ∈ M.S j), wt Ψ M.S (1 / χ) j ≤
      2 * Real.exp 1 * J₀ := by
    intro z
    calc ∑ j ∈ univ.filter (fun j => z ∈ M.S j), wt Ψ M.S (1 / χ) j
        ≤ ∑ j ∈ univ.filter (fun j => z ∈ M.S j), 2 * Real.exp 1 * ‖M.Φ j‖ := by
          apply Finset.sum_le_sum
          intro j _
          unfold wt
          rw [M.diam_S j]
          simp only [hΨ]
          split_ifs with hPj
          · have he : Real.exp (1 / χ * M.len j) ≤ Real.exp 1 := by
              apply Real.exp_le_exp.mpr
              rw [one_div_mul_eq_div, div_le_one (by linarith)]
              exact hP j hPj
            have hc : ((M.S j).card : ℝ) ≤ 2 := by exact_mod_cast M.S_card j
            calc ‖M.Φ j‖ * ((M.S j).card : ℝ) * Real.exp (1 / χ * M.len j)
                ≤ ‖M.Φ j‖ * 2 * Real.exp 1 := by gcongr
              _ = 2 * Real.exp 1 * ‖M.Φ j‖ := by ring
          · simp; positivity
      _ = 2 * Real.exp 1 * ∑ j ∈ univ.filter (fun j => z ∈ M.S j), ‖M.Φ j‖ := by
          rw [Finset.mul_sum]
      _ ≤ 2 * Real.exp 1 * J₀ := by gcongr; exact hsite z
  have h := lieb_robinson_pos Ψ M.S hsaΨ M.S_nonempty hΨΨ (1 / χ) (2 * Real.exp 1 * J₀) hμ
    (by positivity) (fun z => by convert hwt z) A B X Y
    (fun j hd => hcomm j A X hA hd) (fun j hd => hcomm j B Y hB hd) s hs
  rw [hH]
  have e : 2 * (2 * Real.exp 1 * J₀) * s = vel J₀ * s := by unfold vel; ring
  rw [e] at h
  exact h

lemma ball_center (c : ℤ) (n : ℕ) : c ∈ ball c n := by
  simp [ball]

lemma Λ2_center_left (a b : ℤ) (n : ℕ) : a ∈ Λ2 a b n :=
  Finset.mem_union_left _ (ball_center a n)

lemma Λ2_center_right (a b : ℤ) (n : ℕ) : b ∈ Λ2 a b n :=
  Finset.mem_union_right _ (ball_center b n)

/-- The short-range Hamiltonian, and its restriction to a region. -/
def short (χ : ℝ) (i : M.ι) : Prop := M.len i ≤ χ

def H0 (χ : ℝ) : 𝔄 := M.Hpart (M.short χ)

def H0R (χ : ℝ) (Λ : Finset ℤ) : 𝔄 := M.Hpart (fun i => M.short χ i ∧ M.S i ⊆ Λ)

lemma H0R_mem (χ : ℝ) (Λ : Finset ℤ) : M.H0R χ Λ ∈ M.loc (Λ : Set ℤ) :=
  M.Hpart_mem _ _ (fun i h => Finset.coe_subset.mpr h.2)

lemma H0_split (χ : ℝ) (Λ : Finset ℤ) :
    M.H0 χ = M.H0R χ Λ + M.Hpart (fun i => M.short χ i ∧ ¬ M.S i ⊆ Λ) := by
  unfold H0 H0R
  rw [← M.Hpart_add _ _ (fun i h => h.2.2 h.1.2)]
  apply M.Hpart_congr
  intro i; tauto

/-- Distance from a crossing endpoint to the centres. -/
lemma cross_dist {c d : ℤ} {n : ℕ} {χ : ℝ} {j : M.ι}
    (hj1 : M.len j ≤ χ) (hj3 : ¬ M.S j ⊆ Λ2 c d n) {z : ℤ} (hz : z ∈ M.S j) :
    (n : ℝ) + 1 - χ ≤ infDist z (({c, d} : Finset ℤ) : Set ℤ) := by
  obtain ⟨z2, hz2S, hz2Λ⟩ := Finset.not_subset.mp hj3
  simp only [Λ2, ball, Finset.mem_union, Finset.mem_Icc, not_or, not_and_or, not_le] at hz2Λ
  have hlen : |(z : ℝ) - z2| ≤ χ := by
    by_cases hzz : z = z2
    · subst hzz; simp; linarith [M.len_nonneg j]
    · rw [← M.len_of_mem hz hz2S hzz]; exact hj1
  rw [le_infDist (by simp)]
  intro w hw
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hw
  rw [Int.dist_eq]
  have key : ∀ e : ℤ, (z2 < e - n ∨ e + n < z2) → (n : ℝ) + 1 ≤ |(z2 : ℝ) - e| := by
    intro e he
    rcases he with h | h
    · have : (z2 : ℝ) + n + 1 ≤ e := by exact_mod_cast (by omega : z2 + n + 1 ≤ e)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (e : ℝ) + n + 1 ≤ z2 := by exact_mod_cast (by omega : e + n + 1 ≤ z2)
      rw [abs_of_nonneg (by linarith)]; linarith
  have tri : ∀ e : ℤ, |(z2 : ℝ) - e| ≤ |(z : ℝ) - z2| + |(z : ℝ) - e| := by
    intro e
    calc |(z2 : ℝ) - e| = |((z : ℝ) - e) - ((z : ℝ) - z2)| := by ring_nf
      _ ≤ |(z : ℝ) - e| + |(z : ℝ) - z2| := abs_sub _ _
      _ = _ := by ring
  rcases hw with rfl | rfl
  · have := key w hz2Λ.1; have := tri w; linarith
  · have := key w hz2Λ.2; have := tri w; linarith

/-- **Restriction error.** -/
lemma restrict_err {α J J₀ χ : ℝ} (hα : 2 < α) (hJ0 : 0 ≤ J) (hJ₀ : 0 < J₀) (hχ : 1 ≤ χ)
    (hJ : M.PairBound α J)
    (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ J₀)
    (c d : ℤ) (n : ℕ) (hn : χ ≤ n) (Q : 𝔄) (hQ : Q ∈ M.loc (({c, d} : Finset ℤ) : Set ℤ))
    (s : ℝ) (hs : 0 ≤ s) :
    ‖τ (M.H0 χ) s Q - τ (M.H0R χ (Λ2 c d n)) s Q‖ ≤
      4 * Real.exp 1 * Ccross α J J₀ / vel J₀ * ‖Q‖ *
        Real.exp (vel J₀ * s - n / χ) := by
  set Λ := Λ2 c d n
  set v := vel J₀ with hvdef
  have hv : 0 < v := by simp only [hvdef, vel]; positivity
  set HX := M.Hpart (fun i => M.short χ i ∧ ¬ M.S i ⊆ Λ)
  have hsplit := M.H0_split χ Λ
  rw [hsplit]
  set K := 4 * Real.exp 1 * Ccross α J J₀ * ‖Q‖ * Real.exp (-(n / χ))
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Ccross α J J₀ := by
      unfold Ccross ST
      have : 0 < α - 2 := by linarith
      have : 0 < α - 1 := by linarith
      positivity
    positivity
  set Bf : ℝ → ℝ := fun s => K / v * (Real.exp (v * s) - 1)
  have hBf : ∀ s, HasDerivAt Bf (K * Real.exp (v * s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => v * s) v s := by
      simpa using (hasDerivAt_id s).const_mul v
    have := ((h1.exp).sub_const 1).const_mul (K / v)
    convert this using 1; field_simp
  have hQΛ : Q ∈ M.loc (Λ : Set ℤ) := by
    apply M.mono _ hQ
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Λ2_center_left _ _ _
    · exact Λ2_center_right _ _ _
  have hbound : ∀ s' ∈ Set.Ico (0 : ℝ) s, ‖LiebRobinson.comm HX (τ (M.H0R χ Λ) s' Q)‖ ≤
      K * Real.exp (v * s') := by
    intro s' hs'
    have hτmem : τ (M.H0R χ Λ) s' Q ∈ M.loc (Λ : Set ℤ) := M.τ_mem (M.H0R_mem χ Λ) hQΛ s'
    have hterm : ∀ j, M.short χ j → ¬ M.S j ⊆ Λ →
        ‖LiebRobinson.comm (M.Φ j) (τ (M.H0R χ Λ) s' Q)‖ ≤
          (if Disjoint (M.S j) Λ then 0 else ‖M.Φ j‖) *
            (4 * Real.exp 1 * ‖Q‖ * Real.exp (-(n / χ)) * Real.exp (v * s')) := by
      intro j hj1 hj2
      split_ifs with hdis
      · -- disjoint from Λ: commutes
        rw [comm_eq_zero_of_commute (M.comm (M.mem_S j) hτmem (Finset.disjoint_coe.mpr hdis)),
          norm_zero, zero_mul]
      · -- crossing term
        have hsr := M.sr_bound hJ₀.le hχ hsite (fun i => M.short χ i ∧ M.S i ⊆ Λ)
          (fun i h => h.1) (M.Φ j) Q (M.S j) {c, d} (M.mem_S j) hQ s' hs'.1
        have hdisj : Disjoint (M.S j) ({c, d} : Finset ℤ) := by
          rw [Finset.disjoint_right]
          intro w hw hwS
          have := M.cross_dist hj1 hj2 hwS
          have h0 : infDist w (({c, d} : Finset ℤ) : Set ℤ) = 0 :=
            infDist_zero_of_mem (by exact_mod_cast hw)
          have : (1 : ℝ) ≤ n + 1 - χ := by linarith
          linarith
        rw [comm_eq_zero_of_commute (M.comm (M.mem_S j) hQ (Finset.disjoint_coe.mpr hdisj)),
          norm_zero, zero_add] at hsr
        have hsum : ∑ x ∈ M.S j, Real.exp (-((1 / χ) * infDist x (({c, d} : Finset ℤ) : Set ℤ)))
            ≤ 2 * (Real.exp 1 * Real.exp (-(n / χ))) := by
          calc ∑ x ∈ M.S j, Real.exp (-((1 / χ) * infDist x (({c, d} : Finset ℤ) : Set ℤ)))
              ≤ ∑ _x ∈ M.S j, Real.exp 1 * Real.exp (-(n / χ)) := by
                apply Finset.sum_le_sum
                intro x hx
                rw [← Real.exp_add]
                apply Real.exp_le_exp.mpr
                have h1 := M.cross_dist hj1 hj2 hx
                have hχ0 : 0 < χ := by linarith
                have h2 : (n : ℝ) / χ - 1 ≤ infDist x (({c, d} : Finset ℤ) : Set ℤ) / χ := by
                  calc (n : ℝ) / χ - 1 = ((n : ℝ) - χ) / χ := by field_simp
                    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hχ0.le
                rw [one_div_mul_eq_div]
                linarith
            _ = (M.S j).card * (Real.exp 1 * Real.exp (-(n / χ))) := by simp
            _ ≤ 2 * (Real.exp 1 * Real.exp (-(n / χ))) := by
                gcongr; exact_mod_cast M.S_card j
        have hexp : Real.exp (v * s') - 1 ≤ Real.exp (v * s') := by linarith
        have hnn : 0 ≤ Real.exp (v * s') - 1 := by
          have : 0 ≤ v * s' := mul_nonneg hv.le hs'.1
          linarith [Real.one_le_exp this]
        calc ‖LiebRobinson.comm (M.Φ j) (τ (M.H0R χ Λ) s' Q)‖
            ≤ 2 * ‖M.Φ j‖ * ‖Q‖ * (Real.exp (v * s') - 1) *
                ∑ x ∈ M.S j, Real.exp (-((1 / χ) * infDist x (({c, d} : Finset ℤ) : Set ℤ))) :=
              hsr
          _ ≤ 2 * ‖M.Φ j‖ * ‖Q‖ * Real.exp (v * s') * (2 * (Real.exp 1 * Real.exp (-(n / χ)))) := by
              gcongr
          _ = _ := by ring
    unfold HX Hpart
    rw [comm_sum_left]
    refine le_trans (norm_sum_le _ _) ?_
    set E := 4 * Real.exp 1 * ‖Q‖ * Real.exp (-(n / χ)) * Real.exp (v * s')
    have hE : 0 ≤ E := by positivity
    have hc := M.cross_le hα hJ0 hJ₀.le hJ hsite c d n (M.short χ)
    rw [Finset.sum_filter]
    calc _ ≤ ∑ j, (if M.short χ j ∧ ¬ Disjoint (M.S j) (Λ2 c d n) ∧ ¬ M.S j ⊆ Λ2 c d n
            then ‖M.Φ j‖ else 0) * E := by
          apply Finset.sum_le_sum
          intro j _
          by_cases h1 : M.short χ j ∧ ¬ M.S j ⊆ Λ
          · rw [if_pos h1]
            refine le_trans (hterm j h1.1 h1.2) ?_
            by_cases h3 : Disjoint (M.S j) Λ
            · simp only [h3, ↓reduceIte, zero_mul]
              positivity
            · have : M.short χ j ∧ ¬ Disjoint (M.S j) (Λ2 c d n) ∧ ¬ M.S j ⊆ Λ2 c d n :=
                ⟨h1.1, h3, h1.2⟩
              simp only [h3, ↓reduceIte, this]; exact le_rfl
          · rw [if_neg h1]
            positivity
      _ = (∑ j, if M.short χ j ∧ ¬ Disjoint (M.S j) (Λ2 c d n) ∧ ¬ M.S j ⊆ Λ2 c d n
            then ‖M.Φ j‖ else 0) * E := by rw [Finset.sum_mul]
      _ ≤ Ccross α J J₀ * E := by
          gcongr
          rw [← Finset.sum_filter]
          convert hc using 2
      _ = K * Real.exp (v * s') := by simp only [K, E]; ring
  have h := τ_diff_le (M.Hpart_sa _) (M.Hpart_sa _) Q Bf (fun s => K * Real.exp (v * s)) hBf
    (by simp [Bf]) s hs hbound
  rw [norm_sub_rev] at h
  calc ‖τ (M.H0R χ Λ + HX) s Q - τ (M.H0R χ Λ) s Q‖ ≤ Bf s := by rw [norm_sub_rev]; exact h
    _ ≤ K / v * Real.exp (v * s) := by
        simp only [Bf]
        have : 0 ≤ K / v := div_nonneg hK0 hv.le
        nlinarith
    _ = _ := by
        simp only [K]
        rw [show v * s - n / χ = v * s + -(n / χ) by ring, Real.exp_add]
        field_simp

end Model

end TwoBody
