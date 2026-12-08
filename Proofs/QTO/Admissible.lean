import QTO.Infinite

/-!
# Admissible lengths

Explicit sufficient conditions on `Ξ(ℓ)` and on `S_N(N−ℓ−1)` for the standing hypothesis (H) and
for the threshold of the abstract contraction lemma (for the Perron–Frobenius families, whose
constants are `f₋ = D^{-2}`, `f₊ = 1`, `Λ₋ = (K²D²)^{-1}`, `Λ₊ = K²`):

  `Ξ(ℓ) ≤ 1/(16 K⁶ D⁶)`   and   `c S_N(N−ℓ−1) ≤ 1/(100 K⁸ D¹⁰)`.

As a consequence, for an `N`-independent summable `Ξ`, every `N ≥ 2ℓ+1` with `ℓ` large is
admissible (in particular `N` and `N+1` simultaneously, as required for the two-sided extension).
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]
variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}

/-- `e^y − 1 ≤ 2y` for `0 ≤ y ≤ 1`. -/
lemma exp_sub_one_le_two_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y - 1 ≤ 2 * y := by
  have := Real.exp_bound' h0 h1 (n := 2) (by norm_num)
  have h2 : ∑ i ∈ range 2, y ^ i / (i.factorial : ℝ) = 1 + y := by
    simp [Finset.sum_range_succ]
  rw [h2] at this
  have : y ^ 2 * (2 + 1) / ((Nat.factorial 2 : ℝ) * 2) ≤ y := by
    norm_num; nlinarith
  linarith

namespace QBPType

variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K)

lemma gTilt_Eerr : (q.gTilt hS).Eerr =
    K ^ 2 * Dc K ^ 4 * (Ξ ℓ + K ^ 2 * Dc K * (Aseq K Ξ N (N - ℓ - 1) - 1)) := by
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  simp only [Tilt.Eerr, gTilt, Real.sqrt_one, Real.sqrt_inv, Real.sqrt_sq hD.le]
  field_simp

lemma gTilt_gam (k : ℕ) : (q.gTilt hS).gam k =
    Dc K ^ 6 * (5 * (Aseq K Ξ N k - 1) + 8 * K ^ 2 * Dc K ^ 2 * Ssum Ξ N k) := by
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  simp only [Tilt.gam, Tilt.B, gTilt]
  field_simp

lemma gTilt_d : (q.gTilt hS).d = 1 / (K ^ 4 * Dc K ^ 2) := by
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  simp only [Tilt.d, gTilt]
  field_simp

end QBPType

/-- **Admissibility.** Explicit conditions giving (H) and the threshold for every map of QBP type. -/
theorem admissible (hK : 1 ≤ K) (hℓN : ℓ + 1 ≤ N) (htail : TailFn Ξ N)
    (hx : Ξ ℓ ≤ 1 / (16 * K ^ 6 * Dc K ^ 6))
    (hs : cc K * Ssum Ξ N (N - ℓ - 1) ≤ 1 / (100 * K ^ 8 * Dc K ^ 10)) :
    ∃ hS : Standing Ξ N ℓ K, ∀ q : QBPType C N ℓ K Ξ, q.Thresh hS := by
  have hD := Dc_pos hK
  have hD1 := one_le_Dc hK
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have hK6 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have hK8 : 1 ≤ K ^ 8 := one_le_pow₀ hK
  have hD2 : 1 ≤ Dc K ^ 2 := one_le_pow₀ hD1
  have hD6 : 1 ≤ Dc K ^ 6 := one_le_pow₀ hD1
  have hD10 : 1 ≤ Dc K ^ 10 := one_le_pow₀ hD1
  set m := N - ℓ - 1
  set S := Ssum Ξ N m
  set y := cc K * S
  have hc := cc_pos hK
  have hc1 : 1 ≤ cc K := by unfold cc; nlinarith [one_le_pow₀ (n := 4) hD1]
  have hS0 : 0 ≤ S := htail.S_nonneg m
  have hy0 : 0 ≤ y := by positivity
  have hθ : 1 / (100 * K ^ 8 * Dc K ^ 10) ≤ 1 / 100 := by
    apply one_div_le_one_div_of_le (by norm_num); nlinarith [mul_le_mul hK8 hD10 zero_le_one (by positivity)]
  have hy1 : y ≤ 1 / 100 := le_trans hs hθ
  have hA1 := htail.one_le_A hK m
  set a := Aseq K Ξ N m - 1
  have ha0 : 0 ≤ a := by linarith
  have ha : a ≤ 2 * y := by
    have := htail.A_le_exp (K := K) m
    have := exp_sub_one_le_two_mul hy0 (by linarith)
    simp only [a]; linarith
  have hx0 := htail.nonneg ℓ
  -- the standing hypothesis
  have hS : Standing Ξ N ℓ K := by
    refine ⟨hK, hℓN, htail, ?_, ?_⟩
    · calc K ^ 2 * Dc K ^ 2 * Ξ ℓ ≤ K ^ 2 * Dc K ^ 2 * (1 / (16 * K ^ 6 * Dc K ^ 6)) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = 1 / (16 * K ^ 4 * Dc K ^ 4) := by field_simp
        _ ≤ 1 / 4 := by
            apply one_div_le_one_div_of_le (by norm_num)
            nlinarith [mul_le_mul hK4 (one_le_pow₀ (n := 4) hD1) zero_le_one (by positivity)]
    · have : Aseq K Ξ N m ≤ 1 + 1 / 50 := by simp only [a] at ha; linarith
      nlinarith
  refine ⟨hS, fun q => ?_⟩
  unfold QBPType.Thresh
  rw [q.gTilt_Eerr hS, q.gTilt_gam hS, q.gTilt_d hS]
  -- each term is at most a quarter of `d`
  set P := K ^ 4 * Dc K ^ 2
  have hP : 0 < P := by positivity
  have t1 : 2 * (K ^ 2 * Dc K ^ 4 * Ξ ℓ) ≤ 1 / (8 * P) := by
    calc 2 * (K ^ 2 * Dc K ^ 4 * Ξ ℓ) ≤ 2 * (K ^ 2 * Dc K ^ 4 * (1 / (16 * K ^ 6 * Dc K ^ 6))) := by
          gcongr
      _ = 1 / (8 * P) := by simp only [P]; field_simp; ring
  have hyb : y ≤ 1 / (100 * K ^ 8 * Dc K ^ 10) := hs
  have hSb : S ≤ 1 / (100 * K ^ 8 * Dc K ^ 10) := le_trans (by
    calc S = 1 * S := by ring
      _ ≤ cc K * S := mul_le_mul_of_nonneg_right hc1 hS0) hyb
  have hgen : ∀ (X : ℝ), 0 ≤ X → X ≤ K ^ 4 * Dc K ^ 8 →
      X * (1 / (100 * K ^ 8 * Dc K ^ 10)) ≤ 1 / (100 * P) := by
    intro X hX0 hX
    calc X * (1 / (100 * K ^ 8 * Dc K ^ 10)) ≤ K ^ 4 * Dc K ^ 8 * (1 / (100 * K ^ 8 * Dc K ^ 10)) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 1 / (100 * P) := by simp only [P]; field_simp
  have t2 : 2 * (K ^ 2 * Dc K ^ 4 * (K ^ 2 * Dc K * a)) ≤ 4 / (100 * P) := by
    have := hgen (K ^ 4 * Dc K ^ 5) (by positivity) (by
      have : Dc K ^ 5 ≤ Dc K ^ 8 := pow_le_pow_right₀ hD1 (by norm_num)
      gcongr)
    have e : 2 * (K ^ 2 * Dc K ^ 4 * (K ^ 2 * Dc K * a)) = 2 * (K ^ 4 * Dc K ^ 5) * a := by ring
    rw [e]
    calc 2 * (K ^ 4 * Dc K ^ 5) * a ≤ 2 * (K ^ 4 * Dc K ^ 5) * (2 * y) := by gcongr
      _ = 4 * (K ^ 4 * Dc K ^ 5 * y) := by ring
      _ ≤ 4 * (K ^ 4 * Dc K ^ 5 * (1 / (100 * K ^ 8 * Dc K ^ 10))) := by gcongr
      _ ≤ 4 * (1 / (100 * P)) := by gcongr
      _ = 4 / (100 * P) := by ring
  have t3 : 2 * (Dc K ^ 6 * (5 * a)) ≤ 20 / (100 * P) := by
    have := hgen (Dc K ^ 6) (by positivity) (by
      have : Dc K ^ 6 ≤ Dc K ^ 8 := pow_le_pow_right₀ hD1 (by norm_num)
      nlinarith)
    calc 2 * (Dc K ^ 6 * (5 * a)) ≤ 2 * (Dc K ^ 6 * (5 * (2 * y))) := by gcongr
      _ = 20 * (Dc K ^ 6 * y) := by ring
      _ ≤ 20 * (Dc K ^ 6 * (1 / (100 * K ^ 8 * Dc K ^ 10))) := by gcongr
      _ ≤ 20 * (1 / (100 * P)) := by gcongr
      _ = 20 / (100 * P) := by ring
  have t4 : 2 * (Dc K ^ 6 * (8 * K ^ 2 * Dc K ^ 2 * S)) ≤ 16 / (100 * P) := by
    have := hgen (K ^ 2 * Dc K ^ 8) (by positivity) (by gcongr; exact le_trans (by nlinarith) (le_refl _))
    calc 2 * (Dc K ^ 6 * (8 * K ^ 2 * Dc K ^ 2 * S)) = 16 * (K ^ 2 * Dc K ^ 8 * S) := by ring
      _ ≤ 16 * (K ^ 2 * Dc K ^ 8 * (1 / (100 * K ^ 8 * Dc K ^ 10))) := by gcongr
      _ ≤ 16 * (1 / (100 * P)) := by gcongr
      _ = 16 / (100 * P) := by ring
  have hfin : 1 / (8 * P) + 4 / (100 * P) + 20 / (100 * P) + 16 / (100 * P) < 1 / P := by
    have : 1 / (8 * P) + 4 / (100 * P) + 20 / (100 * P) + 16 / (100 * P) =
        (1 / P) * (1 / 8 + 40 / 100) := by
      field_simp; ring
    rw [this]; nlinarith [one_div_pos.mpr hP]
  have e : 2 * (K ^ 2 * Dc K ^ 4 * (Ξ ℓ + K ^ 2 * Dc K * a)) +
      2 * (Dc K ^ 6 * (5 * a + 8 * K ^ 2 * Dc K ^ 2 * S)) =
      2 * (K ^ 2 * Dc K ^ 4 * Ξ ℓ) + 2 * (K ^ 2 * Dc K ^ 4 * (K ^ 2 * Dc K * a)) +
      2 * (Dc K ^ 6 * (5 * a)) + 2 * (Dc K ^ 6 * (8 * K ^ 2 * Dc K ^ 2 * S)) := by ring
  rw [e]
  linarith

/-- **Admissibility for large `ℓ`.** If `Ξ` is nonnegative, antitone and summable, then for all
large `ℓ` every `N ≥ 2ℓ + 1` satisfies the conditions of `admissible`. -/
theorem eventually_admissible (hK : 1 ≤ K) (hΞ0 : ∀ x, 0 ≤ Ξ x) (hΞa : Antitone Ξ)
    (hΞs : Summable Ξ) :
    ∀ᶠ ℓ in atTop, ∀ N, 2 * ℓ + 1 ≤ N →
      ∃ hS : Standing Ξ N ℓ K, ∀ q : QBPType C N ℓ K Ξ, q.Thresh hS := by
  have hD := Dc_pos hK
  have hc := cc_pos hK
  have hK0 : 0 < K := by linarith
  -- tails of `Ξ`
  have htail_t : Tendsto (fun k => ∑' j, Ξ (k + j)) atTop (𝓝 0) := by
    have := tendsto_sum_nat_add Ξ
    simpa [add_comm] using this
  have hΞt : Tendsto Ξ atTop (𝓝 0) := hΞs.tendsto_atTop_zero
  have ev1 := hΞt.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (16 * K ^ 6 * Dc K ^ 6)))
  have ev2 := (htail_t.const_mul (cc K)).eventually
    (ge_mem_nhds (by simp; positivity : cc K * 0 < 1 / (100 * K ^ 8 * Dc K ^ 10)))
  filter_upwards [ev1, ev2] with ℓ h1 h2
  intro N hN
  have hNpos : 0 < N := by omega
  have htail : TailFn Ξ N := ⟨hΞ0, hΞa, fun k => by
    have : StrictMono (fun s : ℕ => k + s * N) := fun a b hab => by
      simp only; have := Nat.mul_lt_mul_of_pos_right hab hNpos; omega
    exact hΞs.comp_injective this.injective⟩
  apply admissible hK (by omega) htail h1
  -- `S_N(N−ℓ−1) ≤ Σ_{j ≥ ℓ} Ξ(ℓ + j)`
  have hle : Ssum Ξ N (N - ℓ - 1) ≤ ∑' j, Ξ (ℓ + j) := by
    have hinj : Function.Injective (fun s : ℕ => N - ℓ - 1 - ℓ + s * N) := fun a b hab => by
      simp only at hab
      have := Nat.eq_of_mul_eq_mul_right hNpos (by omega : a * N = b * N); exact this
    have hs' : Summable (fun j => Ξ (ℓ + j)) := by
      have := (summable_nat_add_iff ℓ).mpr hΞs; simpa [add_comm] using this
    unfold Ssum
    calc ∑' s, Ξ (N - ℓ - 1 + s * N) = ∑' s, Ξ (ℓ + (N - ℓ - 1 - ℓ + s * N)) := by
          congr 1; ext s; congr 1; omega
      _ ≤ ∑' j, Ξ (ℓ + j) :=
          (hs'.comp_injective hinj).tsum_le_tsum_of_inj _ hinj (fun _ _ => hΞ0 _) (fun _ => le_rfl) hs'
  calc cc K * Ssum Ξ N (N - ℓ - 1) ≤ cc K * ∑' j, Ξ (ℓ + j) := mul_le_mul_of_nonneg_left hle hc.le
    _ ≤ _ := h2

end QTO
