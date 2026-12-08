import LRNotes.Depol
import PowerLaw

/-!
# Convolution estimates for `γ(a,n)`

`γ(a,n) = Σ_{x ∈ X} Σ_{w ∈ W} 𝓡(|a−x|) 𝓡(|n−w|) Ḡ(|x−w|)` for arbitrary finite `X, W ⊂ ℤ`
(the notes take `X = W = [1,a]`). Two estimates:
* exponential profiles: decay `e^{-ν'|a−n|}` for every `ν' < min(ξ, μ)`;
* power-law profiles `(1+ℓ)^{-s}`, `s > 1`: decay `(1+|a−n|)^{-s}` with no loss.
-/

open Real Finset

noncomputable section

namespace LRNotes

open Depol (nd nd_symm)

/-- `γ(a,n)`. -/
def gam (R G : ℕ → ℝ) (X W : Finset ℤ) (a n : ℤ) : ℝ :=
  ∑ x ∈ X, ∑ w ∈ W, R (nd a x) * R (nd n w) * G (nd x w)

lemma nd_tri (a x w n : ℤ) : nd a n ≤ nd a x + nd x w + nd n w := by
  unfold nd; omega

lemma sites_le (g : ℕ → ℝ) (B : ℝ) (hB : ∀ s : Finset ℕ, ∑ n ∈ s, g n ≤ B) (x : ℤ)
    (W : Finset ℤ) : ∑ z ∈ W, g (nd x z) ≤ 2 * B :=
  PowerLaw.sum_sites_le g B hB x W

/-! ### Exponential profiles -/

lemma sum_exp_sites {δ : ℝ} (hδ : 0 < δ) (x : ℤ) (W : Finset ℤ) :
    ∑ z ∈ W, exp (-(δ * nd x z)) ≤ 2 * (1 - exp (-δ))⁻¹ := by
  apply sites_le (fun n => exp (-(δ * n)))
  intro s
  have hq0 : 0 ≤ exp (-δ) := (exp_pos _).le
  have hq1 : exp (-δ) < 1 := exp_lt_one_iff.mpr (by linarith)
  calc ∑ n ∈ s, exp (-(δ * n)) = ∑ n ∈ s, exp (-δ) ^ (id n) := by
        apply Finset.sum_congr rfl; intro n _
        rw [← Real.exp_nat_mul]; congr 1; simp; ring
    _ ≤ _ := LiebRobinson.sum_pow_inj_le s id (Set.injOn_id _) hq0 hq1

/-- **γ, exponential case.** -/
theorem gam_exp (R G : ℕ → ℝ) (cR cG ξ μ ν' : ℝ) (hR0 : ∀ ℓ, 0 ≤ R ℓ) (hG0 : ∀ ℓ, 0 ≤ G ℓ)
    (hR : ∀ ℓ : ℕ, R ℓ ≤ cR * exp (-(ξ * ℓ))) (hG : ∀ ℓ : ℕ, G ℓ ≤ cG * exp (-(μ * ℓ)))
    (hν' : 0 ≤ ν') (hlt : ν' < min ξ μ) (X W : Finset ℤ) (a n : ℤ) :
    gam R G X W a n ≤
      cR ^ 2 * cG * (2 * (1 - exp (-(min ξ μ - ν')))⁻¹) ^ 2 * exp (-(ν' * nd a n)) := by
  set ν := min ξ μ
  set δ := ν - ν'
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hξ : ν ≤ ξ := min_le_left _ _
  have hμ : ν ≤ μ := min_le_right _ _
  have hν0 : 0 ≤ ν := le_trans hν' hlt.le
  have hcR : 0 ≤ cR := by have := le_trans (hR0 0) (hR 0); simpa using this
  have hcG : 0 ≤ cG := by have := le_trans (hG0 0) (hG 0); simpa using this
  have hRν : ∀ ℓ : ℕ, R ℓ ≤ cR * exp (-(ν * ℓ)) := fun ℓ => le_trans (hR ℓ) (by gcongr)
  have hGν : ∀ ℓ : ℕ, G ℓ ≤ cG * exp (-(ν * ℓ)) := fun ℓ => le_trans (hG ℓ) (by gcongr)
  set S := 2 * (1 - exp (-δ))⁻¹
  set k := cR ^ 2 * cG * exp (-(ν' * nd a n))
  have hk : 0 ≤ k := by positivity
  have hpt : ∀ x w, R (nd a x) * R (nd n w) * G (nd x w) ≤
      k * (exp (-(δ * nd a x)) * exp (-(δ * nd n w))) := by
    intro x w
    have h1 := hRν (nd a x); have h2 := hRν (nd n w); have h3 := hGν (nd x w)
    have htri : ((nd a n : ℕ) : ℝ) ≤ nd a x + nd x w + nd n w := by
      exact_mod_cast nd_tri a x w n
    set d1 : ℝ := ((nd a x : ℕ) : ℝ)
    set d2 : ℝ := ((nd x w : ℕ) : ℝ)
    set d3 : ℝ := ((nd n w : ℕ) : ℝ)
    set D : ℝ := ((nd a n : ℕ) : ℝ)
    have hd2 : (0 : ℝ) ≤ d2 := Nat.cast_nonneg _
    calc R (nd a x) * R (nd n w) * G (nd x w)
        ≤ (cR * exp (-(ν * d1))) * (cR * exp (-(ν * d3))) * (cG * exp (-(ν * d2))) :=
          mul_le_mul (mul_le_mul h1 h2 (hR0 _) (le_trans (hR0 _) h1)) h3 (hG0 _)
            (mul_nonneg (le_trans (hR0 _) h1) (le_trans (hR0 _) h2))
      _ = cR ^ 2 * cG * exp (-(ν * (d1 + d2 + d3))) := by
          rw [show -(ν * (d1 + d2 + d3)) = -(ν * d1) + -(ν * d3) + -(ν * d2) by ring,
            exp_add, exp_add]; ring
      _ ≤ cR ^ 2 * cG * exp (-(ν' * D) + -(δ * d1) + -(δ * d3)) := by
          gcongr
          have : ν = ν' + δ := by simp only [δ]; ring
          rw [this]; nlinarith
      _ = k * (exp (-(δ * nd a x)) * exp (-(δ * nd n w))) := by
          simp only [k]; rw [exp_add, exp_add]; ring
  calc gam R G X W a n ≤ ∑ x ∈ X, ∑ w ∈ W, k * (exp (-(δ * nd a x)) * exp (-(δ * nd n w))) := by
        unfold gam
        apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro w _; exact hpt x w
    _ = k * ((∑ x ∈ X, exp (-(δ * nd a x))) * (∑ w ∈ W, exp (-(δ * nd n w)))) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
    _ ≤ k * (S * S) := by
        apply mul_le_mul_of_nonneg_left _ hk
        have hS0 : 0 ≤ S := by
          have : exp (-δ) < 1 := exp_lt_one_iff.mpr (by linarith)
          have : 0 < 1 - exp (-δ) := by linarith
          positivity
        exact mul_le_mul (sum_exp_sites hδ a X) (sum_exp_sites hδ n W)
          (Finset.sum_nonneg (fun _ _ => (exp_pos _).le)) hS0
    _ = _ := by simp only [k, S, δ]; ring

/-! ### Power-law (admissible) profiles -/

lemma triple (g : ℕ → ℝ) (K : ℝ) (hg0 : ∀ ℓ, 0 ≤ g ℓ)
    (hfar : ∀ d D : ℕ, D ≤ 3 * d → g d ≤ K * g D) (d1 d2 d3 D : ℕ) (h : D ≤ d1 + d2 + d3) :
    g d1 * g d2 * g d3 ≤ K * g D * (g d2 * g d3 + g d1 * g d3 + g d1 * g d2) := by
  have h1 := hg0 d1; have h2 := hg0 d2; have h3 := hg0 d3
  have hp12 := mul_nonneg h1 h2; have hp13 := mul_nonneg h1 h3; have hp23 := mul_nonneg h2 h3
  rcases (by omega : D ≤ 3 * d1 ∨ D ≤ 3 * d2 ∨ D ≤ 3 * d3) with c | c | c
  · have hf := hfar d1 D c
    have hK : 0 ≤ K * g D := le_trans h1 hf
    calc g d1 * g d2 * g d3 = g d1 * (g d2 * g d3) := by ring
      _ ≤ K * g D * (g d2 * g d3) := mul_le_mul_of_nonneg_right hf hp23
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK
  · have hf := hfar d2 D c
    have hK : 0 ≤ K * g D := le_trans h2 hf
    calc g d1 * g d2 * g d3 = g d2 * (g d1 * g d3) := by ring
      _ ≤ K * g D * (g d1 * g d3) := mul_le_mul_of_nonneg_right hf hp13
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK
  · have hf := hfar d3 D c
    have hK : 0 ≤ K * g D := le_trans h3 hf
    calc g d1 * g d2 * g d3 = g d3 * (g d1 * g d2) := by ring
      _ ≤ K * g D * (g d1 * g d2) := mul_le_mul_of_nonneg_right hf hp12
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK

/-- **γ for an admissible profile `g`**: `g ≥ 0`, `g(d) ≤ K g(D)` whenever `D ≤ 3d`, and
uniformly summable over sites. -/
theorem gam_profile (g R G : ℕ → ℝ) (K Z cR cG : ℝ) (hg0 : ∀ ℓ, 0 ≤ g ℓ)
    (hfar : ∀ d D : ℕ, D ≤ 3 * d → g d ≤ K * g D)
    (hZ : ∀ (x : ℤ) (W : Finset ℤ), ∑ z ∈ W, g (nd x z) ≤ Z)
    (hR0 : ∀ ℓ, 0 ≤ R ℓ) (hG0 : ∀ ℓ, 0 ≤ G ℓ)
    (hR : ∀ ℓ, R ℓ ≤ cR * g ℓ) (hG : ∀ ℓ, G ℓ ≤ cG * g ℓ) (X W : Finset ℤ) (a n : ℤ) :
    gam R G X W a n ≤ cR ^ 2 * cG * K * (3 * Z ^ 2) * g (nd a n) := by
  have hZ0 : 0 ≤ Z := by simpa using hZ 0 ∅
  have hcR : 0 ≤ cR ∨ ∀ ℓ, g ℓ = 0 := by
    by_cases h : ∃ ℓ, g ℓ ≠ 0
    · left; obtain ⟨ℓ, hℓ⟩ := h
      have hpos : 0 < g ℓ := lt_of_le_of_ne (hg0 ℓ) (Ne.symm hℓ)
      have := le_trans (hR0 ℓ) (hR ℓ)
      by_contra hc; push Not at hc; nlinarith
    · right; push Not at h; exact h
  rcases hcR with hcR | hzero
  · have hcG : 0 ≤ cG ∨ ∀ ℓ, g ℓ = 0 := by
      by_cases h : ∃ ℓ, g ℓ ≠ 0
      · left; obtain ⟨ℓ, hℓ⟩ := h
        have hpos : 0 < g ℓ := lt_of_le_of_ne (hg0 ℓ) (Ne.symm hℓ)
        have := le_trans (hG0 ℓ) (hG ℓ)
        by_contra hc; push Not at hc; nlinarith
      · right; push Not at h; exact h
    rcases hcG with hcG | hzero
    · set D := nd a n
      have hKg : 0 ≤ K * g D ∨ ∀ ℓ, g ℓ = 0 := by
        by_cases h : ∃ ℓ, g ℓ ≠ 0
        · left; obtain ⟨ℓ, hℓ⟩ := h
          -- g ℓ ≤ K g D needs D ≤ 3 ℓ; use instead the bound at d = D itself? use hfar with d large
          have := hfar (D + ℓ) D (by omega)
          exact le_trans (hg0 _) this
        · right; push Not at h; exact h
      rcases hKg with hKg | hzero
      · have hpt : ∀ x w, R (nd a x) * R (nd n w) * G (nd x w) ≤
            cR ^ 2 * cG * (K * g D) *
              (g (nd x w) * g (nd n w) + g (nd a x) * g (nd n w) + g (nd a x) * g (nd x w)) := by
          intro x w
          have ht := triple g K hg0 hfar (nd a x) (nd x w) (nd n w) D (nd_tri a x w n)
          calc R (nd a x) * R (nd n w) * G (nd x w)
              ≤ (cR * g (nd a x)) * (cR * g (nd n w)) * (cG * g (nd x w)) :=
                mul_le_mul (mul_le_mul (hR _) (hR _) (hR0 _) (le_trans (hR0 _) (hR _))) (hG _)
                  (hG0 _) (mul_nonneg (le_trans (hR0 _) (hR _)) (le_trans (hR0 _) (hR _)))
            _ = cR ^ 2 * cG * (g (nd a x) * g (nd x w) * g (nd n w)) := by ring
            _ ≤ _ := by
                rw [mul_assoc (cR ^ 2 * cG)]
                exact mul_le_mul_of_nonneg_left ht (by positivity)
        have T1 : ∑ x ∈ X, ∑ w ∈ W, g (nd x w) * g (nd n w) ≤ Z ^ 2 := by
          rw [Finset.sum_comm]
          calc ∑ w ∈ W, ∑ x ∈ X, g (nd x w) * g (nd n w)
              = ∑ w ∈ W, g (nd n w) * ∑ x ∈ X, g (nd w x) := by
                apply Finset.sum_congr rfl; intro w _; rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro x _; rw [nd_symm x w]; ring
            _ ≤ ∑ w ∈ W, g (nd n w) * Z := by
                gcongr with w _
                · exact hg0 _
                · exact hZ w X
            _ = (∑ w ∈ W, g (nd n w)) * Z := by rw [Finset.sum_mul]
            _ ≤ Z * Z := by gcongr; exact hZ n W
            _ = Z ^ 2 := by ring
        have T2 : ∑ x ∈ X, ∑ w ∈ W, g (nd a x) * g (nd n w) ≤ Z ^ 2 := by
          rw [← Finset.sum_mul_sum]
          calc (∑ x ∈ X, g (nd a x)) * (∑ w ∈ W, g (nd n w)) ≤ Z * Z := by
                gcongr
                · exact Finset.sum_nonneg (fun _ _ => hg0 _)
                · exact hZ a X
                · exact hZ n W
            _ = Z ^ 2 := by ring
        have T3 : ∑ x ∈ X, ∑ w ∈ W, g (nd a x) * g (nd x w) ≤ Z ^ 2 := by
          calc ∑ x ∈ X, ∑ w ∈ W, g (nd a x) * g (nd x w)
              = ∑ x ∈ X, g (nd a x) * ∑ w ∈ W, g (nd x w) := by
                apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
            _ ≤ ∑ x ∈ X, g (nd a x) * Z := by
                gcongr with x _
                · exact hg0 _
                · exact hZ x W
            _ = (∑ x ∈ X, g (nd a x)) * Z := by rw [Finset.sum_mul]
            _ ≤ Z * Z := by gcongr; exact hZ a X
            _ = Z ^ 2 := by ring
        calc gam R G X W a n
            ≤ ∑ x ∈ X, ∑ w ∈ W, cR ^ 2 * cG * (K * g D) *
                (g (nd x w) * g (nd n w) + g (nd a x) * g (nd n w) +
                  g (nd a x) * g (nd x w)) := by
              unfold gam
              apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro w _
              exact hpt x w
          _ = cR ^ 2 * cG * (K * g D) * ((∑ x ∈ X, ∑ w ∈ W, g (nd x w) * g (nd n w)) +
                (∑ x ∈ X, ∑ w ∈ W, g (nd a x) * g (nd n w)) +
                (∑ x ∈ X, ∑ w ∈ W, g (nd a x) * g (nd x w))) := by
              simp only [← Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ cR ^ 2 * cG * (K * g D) * (Z ^ 2 + Z ^ 2 + Z ^ 2) := by
              gcongr
          _ = _ := by ring
      · have : gam R G X W a n ≤ 0 := by
          unfold gam
          apply Finset.sum_nonpos; intro x _; apply Finset.sum_nonpos; intro w _
          have := hG (nd x w); rw [hzero, mul_zero] at this
          have := hG0 (nd x w)
          have hGz : G (nd x w) = 0 := by linarith
          rw [hGz, mul_zero]
        rw [hzero, mul_zero]; exact this
    · have : gam R G X W a n ≤ 0 := by
        unfold gam
        apply Finset.sum_nonpos; intro x _; apply Finset.sum_nonpos; intro w _
        have := hG (nd x w); rw [hzero, mul_zero] at this
        have hGz : G (nd x w) = 0 := by linarith [hG0 (nd x w)]
        rw [hGz, mul_zero]
      rw [hzero, mul_zero]; exact this
  · have : gam R G X W a n ≤ 0 := by
      unfold gam
      apply Finset.sum_nonpos; intro x _; apply Finset.sum_nonpos; intro w _
      have := hG (nd x w); rw [hzero, mul_zero] at this
      have hGz : G (nd x w) = 0 := by linarith [hG0 (nd x w)]
      rw [hGz, mul_zero]
    rw [hzero, mul_zero]; exact this

/-- The power-law profile `(1+ℓ)^{-s}`. -/
def pl (s : ℝ) (ℓ : ℕ) : ℝ := (1 + (ℓ : ℝ)) ^ (-s)

lemma pl_nonneg (s : ℝ) (ℓ : ℕ) : 0 ≤ pl s ℓ := by unfold pl; positivity

lemma pl_far {s : ℝ} (hs : 0 ≤ s) (d D : ℕ) (h : D ≤ 3 * d) : pl s d ≤ 3 ^ s * pl s D := by
  unfold pl
  have hD : (0 : ℝ) < (1 + D) / 3 := by positivity
  have hle : (1 + (D : ℝ)) / 3 ≤ 1 + d := by
    have : (D : ℝ) ≤ 3 * d := by exact_mod_cast h
    linarith
  have e : 3 ^ s * (1 + (D : ℝ)) ^ (-s) = ((1 + (D : ℝ)) / 3) ^ (-s) := by
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3)]
    field_simp
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hD hle (by linarith)

lemma pl_sum_nat {s : ℝ} (hs : 1 < s) (t : Finset ℕ) : ∑ n ∈ t, pl s n ≤ 1 + 1 / (s - 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not t (fun n => n = 0)]
  have h0 : ∑ n ∈ t.filter (fun n => n = 0), pl s n ≤ 1 := by
    calc ∑ n ∈ t.filter (fun n => n = 0), pl s n ≤ ∑ n ∈ ({0} : Finset ℕ), pl s n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [Finset.mem_filter] at hn; simp [hn.2]
          · intro _ _ _; exact pl_nonneg _ _
      _ = 1 := by simp [pl]
  have h1 : ∑ n ∈ t.filter (fun n => ¬ n = 0), pl s n ≤ 1 / (s - 1) := by
    have himg : ∑ n ∈ t.filter (fun n => ¬ n = 0), pl s n =
        ∑ m ∈ (t.filter (fun n => ¬ n = 0)).image (· + 1), ((m : ℕ) : ℝ) ^ (-((s - 1) + 1)) := by
      rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
      apply Finset.sum_congr rfl; intro n _
      simp only [pl]; push_cast; ring_nf
    rw [himg]
    have := PowerLaw.Params.tail_le (γ := s - 1) (by linarith) 1 le_rfl
      ((t.filter (fun n => ¬ n = 0)).image (· + 1)) (by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        simp only [Finset.mem_filter] at hn; omega)
    simpa using this
  linarith

lemma pl_sites {s : ℝ} (hs : 1 < s) (x : ℤ) (W : Finset ℤ) :
    ∑ z ∈ W, pl s (nd x z) ≤ 2 * (1 + 1 / (s - 1)) :=
  sites_le (pl s) _ (pl_sum_nat hs) x W

/-- **γ, power-law case**: `𝓡, Ḡ ≤ c (1+ℓ)^{-s}` with `s > 1` gives
`γ(a,n) ≤ C (1+|a−n|)^{-s}`. -/
theorem gam_pl (R G : ℕ → ℝ) (s cR cG : ℝ) (hs : 1 < s) (hR0 : ∀ ℓ, 0 ≤ R ℓ)
    (hG0 : ∀ ℓ, 0 ≤ G ℓ) (hR : ∀ ℓ, R ℓ ≤ cR * pl s ℓ) (hG : ∀ ℓ, G ℓ ≤ cG * pl s ℓ)
    (X W : Finset ℤ) (a n : ℤ) :
    gam R G X W a n ≤ cR ^ 2 * cG * 3 ^ s * (3 * (2 * (1 + 1 / (s - 1))) ^ 2) * pl s (nd a n) :=
  gam_profile (pl s) R G (3 ^ s) _ cR cG (pl_nonneg s) (pl_far (by linarith))
    (pl_sites hs) hR0 hG0 hR hG X W a n

end LRNotes
