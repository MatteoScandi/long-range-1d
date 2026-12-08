import TwoBody.REP

/-!
# Assembly of the reproducibility estimate
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄) (P : Scale) (y : ℤ)

namespace Model

lemma meet_witness {p q a b : ℤ} {n k : ℕ} (h : ¬ Disjoint (Λ2 p q n) (Λ2 a b k)) :
    ∃ e ∈ ({p, q} : Finset ℤ), ∃ c ∈ ({a, b} : Finset ℤ), |(e : ℝ) - c| ≤ n + k := by
  obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp h
  simp only [Λ2, ball, Finset.mem_union, Finset.mem_Icc] at hz1 hz2
  have key : ∀ e c : ℤ, (e - n ≤ z ∧ z ≤ e + n) → (c - k ≤ z ∧ z ≤ c + k) →
      |(e : ℝ) - c| ≤ n + k := by
    intro e c he hc
    have : |e - c| ≤ (n : ℤ) + k := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
  · exact ⟨p, by simp, a, by simp, key _ _ h1 h2⟩
  · exact ⟨p, by simp, b, by simp, key _ _ h1 h2⟩
  · exact ⟨q, by simp, a, by simp, key _ _ h1 h2⟩
  · exact ⟨q, by simp, b, by simp, key _ _ h1 h2⟩

lemma G_pair (i : M.ι) {e : ℤ} (he : e ∈ M.S i) (f : ℤ → ℝ) :
    f (M.p i) + f (M.q i) = f e + f (M.other i e) := by
  unfold S at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  unfold other
  rcases he with rfl | rfl
  · simp
  · by_cases h : M.p i = M.q i
    · simp [h]
    · simp [h, add_comm]

lemma count_ball (c : ℤ) (R : ℕ) (W : Finset ℤ) (K : ℝ) (hK : 0 ≤ K) :
    ∑ e ∈ W, (if |(e : ℝ) - c| ≤ R then K else 0) ≤ (2 * R + 1) * K := by
  rw [← Finset.sum_filter]
  calc ∑ e ∈ W.filter (fun e : ℤ => |(e : ℝ) - c| ≤ R), K
      = (W.filter (fun e : ℤ => |(e : ℝ) - c| ≤ R)).card * K := by simp
    _ ≤ (Finset.Icc (c - R) (c + R)).card * K := by
        gcongr
        intro e he
        simp only [Finset.mem_filter] at he
        have : |e - c| ≤ (R : ℤ) := by exact_mod_cast he.2
        rw [abs_le] at this
        simp only [Finset.mem_Icc]; constructor <;> omega
    _ = (2 * R + 1) * K := by
        congr 1
        rw [Int.card_Icc]
        have : c + R + 1 - (c - R) = 2 * (R : ℤ) + 1 := by ring
        rw [this]; push_cast
        have : (2 * (R : ℤ) + 1).toNat = 2 * R + 1 := by omega
        rw [this]; push_cast; ring

/-- **Reproducibility, at a fixed level `m`.** -/
lemma rep_level (hJ : M.PairBound P.α P.J) (a b : ℤ) (m mX : ℕ) :
    ∑ i, (if M.long P i ∧ ¬ Disjoint (Λ2 (M.p i) (M.q i) (P.n m)) (Λ2 a b (P.n mX))
      then ‖M.Φ i‖ * P.ω y (M.p i) (M.q i) m else 0) ≤
      (1 + m) * (2 * (2 * (P.n m + P.n mX : ℕ) + 1) *
        (P.Λ0 * P.Qρ (P.rho m) * P.Fd (P.δ y a b mX))) := by
  set R : ℕ := P.n m + P.n mX
  set δX := P.δ y a b mX
  set G : ℤ → ℝ := fun w => P.Fd (|(w : ℝ) - y| - P.n m)
  set K := P.Λ0 * P.Qρ (P.rho m) * P.Fd δX
  have hK : 0 ≤ K := by
    have := P.Λ0_nonneg
    have : 0 ≤ P.Qρ (P.rho m) := by
      unfold Scale.Qρ
      have := P.rho_nonneg m
      have : 0 < P.α - 1 := by linarith [P.hα]
      positivity
    have := P.Fd_nonneg δX
    positivity
  have hGnn : ∀ w, 0 ≤ G w := fun w => P.Fd_nonneg _
  set F : M.ι → ℤ → ℤ → ℝ := fun i c e =>
    if e ∈ M.S i ∧ M.long P i ∧ |(e : ℝ) - c| ≤ R then ‖M.Φ i‖ * (G e + G (M.other i e)) else 0
  have hFnn : ∀ i c e, 0 ≤ F i c e := fun i c e => by
    simp only [F]; split_ifs
    · have := hGnn e; have := hGnn (M.other i e); positivity
    · exact le_rfl
  -- claim 1
  have claim1 : ∀ i, (if M.long P i ∧ ¬ Disjoint (Λ2 (M.p i) (M.q i) (P.n m)) (Λ2 a b (P.n mX))
      then ‖M.Φ i‖ * P.ω y (M.p i) (M.q i) m else 0) ≤
      (1 + m) * ∑ c ∈ ({a, b} : Finset ℤ), ∑ e ∈ M.sites, F i c e := by
    intro i
    split_ifs with hi
    · obtain ⟨e, he, c, hc, hec⟩ := meet_witness hi.2
      have heS : e ∈ M.S i := by simpa [S] using he
      have hω := P.ω_le y (M.p i) (M.q i) m
      rw [M.G_pair i heS (fun w => P.Fd (|(w : ℝ) - y| - P.n m))] at hω
      have hFe : F i c e = ‖M.Φ i‖ * (G e + G (M.other i e)) := by
        simp only [F]; rw [if_pos ⟨heS, hi.1, by exact_mod_cast hec⟩]
      calc ‖M.Φ i‖ * P.ω y (M.p i) (M.q i) m
          ≤ ‖M.Φ i‖ * ((1 + m) * (G e + G (M.other i e))) := by gcongr
        _ = (1 + m) * F i c e := by rw [hFe]; ring
        _ ≤ (1 + m) * ∑ c ∈ ({a, b} : Finset ℤ), ∑ e ∈ M.sites, F i c e := by
            gcongr
            calc F i c e ≤ ∑ e ∈ M.sites, F i c e :=
                  Finset.single_le_sum (fun e _ => hFnn i c e) (M.mem_sites heS)
              _ ≤ _ := Finset.single_le_sum (f := fun c => ∑ e ∈ M.sites, F i c e)
                  (fun c _ => Finset.sum_nonneg (fun e _ => hFnn i c e)) hc
    · have : 0 ≤ ∑ c ∈ ({a, b} : Finset ℤ), ∑ e ∈ M.sites, F i c e :=
        Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun e _ => hFnn i c e))
      positivity
  -- claim 2: per (c, e)
  have claim2 : ∀ c ∈ ({a, b} : Finset ℤ), ∀ e,
      ∑ i, F i c e ≤ (if |(e : ℝ) - c| ≤ R then K else 0) := by
    intro c hc e
    split_ifs with hec
    · have hδc : δX ≤ |(c : ℝ) - y| - P.n mX := by
        simp only [δX, Scale.δ]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · linarith [min_le_left |(c : ℝ) - y| |(b : ℝ) - y|]
        · linarith [min_le_right |(a : ℝ) - y| |(c : ℝ) - y|]
      have hps := M.per_site P y hJ e c m mX δX hδc (by simp only [R] at hec; push_cast at hec; exact hec)
      have hsum : ∑ i, F i c e = G e * ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i),
          ‖M.Φ i‖ + ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i),
            ‖M.Φ i‖ * G (M.other i e) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        simp only [F]
        by_cases h1 : e ∈ M.S i ∧ M.long P i
        · rw [if_pos ⟨h1.1, h1.2, hec⟩, if_pos h1]; ring
        · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1]
      rw [hsum]
      have hlam := M.lam_site P hJ e
      calc G e * ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i), ‖M.Φ i‖ +
            ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i), ‖M.Φ i‖ * G (M.other i e)
          ≤ P.lam * G e + ∑ i ∈ univ.filter (fun i => e ∈ M.S i ∧ M.long P i),
            ‖M.Φ i‖ * G (M.other i e) := by
            have := hGnn e
            nlinarith
        _ ≤ K := hps
    · apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      simp only [F]
      rw [if_neg (fun h => hec h.2.2)]
  calc ∑ i, _ ≤ ∑ i, (1 + m) * ∑ c ∈ ({a, b} : Finset ℤ), ∑ e ∈ M.sites, F i c e :=
        Finset.sum_le_sum (fun i _ => claim1 i)
    _ = (1 + m) * ∑ c ∈ ({a, b} : Finset ℤ), ∑ e ∈ M.sites, ∑ i, F i c e := by
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]
    _ ≤ (1 + m) * ∑ c ∈ ({a, b} : Finset ℤ), ∑ e ∈ M.sites,
          (if |(e : ℝ) - c| ≤ R then K else 0) := by
        gcongr with c hc e _
        exact claim2 c hc e
    _ ≤ (1 + m) * ∑ _c ∈ ({a, b} : Finset ℤ), (2 * R + 1) * K := by
        gcongr with c _
        exact count_ball c R M.sites K hK
    _ ≤ (1 + m) * (2 * ((2 * R + 1) * K)) := by
        gcongr
        rw [Finset.sum_const, nsmul_eq_mul]
        have : (({a, b} : Finset ℤ).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
        have : 0 ≤ (2 * (R : ℝ) + 1) * K := by positivity
        nlinarith
    _ = (1 + m) * (2 * (2 * (P.n m + P.n mX : ℕ) + 1) * K) := by
        simp only [R]; push_cast; ring

end Model

end TwoBody
