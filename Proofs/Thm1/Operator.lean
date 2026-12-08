import Thm1.Egf

/-!
# Theorem 5, part V: operators

An abstract quasi-local Banach algebra: subalgebras `L S` indexed by finite
subsets of `ℤ`, monotone in `S`, and commuting for disjoint index sets.
(The tensor-product algebra of a quantum spin chain is the motivating model.)
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm1

noncomputable section

/-- A quasi-local structure on a normed `ℂ`-algebra. -/
structure QuasiLocal (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] where
  /-- the local subalgebras -/
  L : Finset ℤ → Subalgebra ℂ A
  mono : ∀ {S T : Finset ℤ}, S ⊆ T → L S ≤ L T
  comm : ∀ {S T : Finset ℤ}, Disjoint S T → ∀ x ∈ L S, ∀ y ∈ L T, x * y = y * x

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The derivation `ad_a X = [a, X]` as a continuous linear map. -/
def ad (a : A) : A →L[ℂ] A :=
  ContinuousLinearMap.mul ℂ A a - (ContinuousLinearMap.mul ℂ A).flip a

@[simp] lemma ad_apply (a X : A) : ad a X = a * X - X * a := by
  simp [ad]

lemma ad_smul (c : ℂ) (a : A) : ad (c • a) = c • ad a := by
  ext X; simp [smul_sub]

/-- The finite-volume Hamiltonian `H_Λ = ∑_{x<y ∈ Λ} F(y-x) h_{xy}`. -/
def ham (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (h : ℤ → ℤ → A) : A :=
  ∑ x ∈ Λ, ∑ y ∈ Λ, if x < y then (((F (y - x).natAbs : ℝ) : ℂ)) • h x y else 0

lemma ad_ham (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (h : ℤ → ℤ → A) (X : A) :
    ad (ham Λ F h) X = ∑ x ∈ Λ, ∑ y ∈ Λ,
      if x < y then (((F (y - x).natAbs : ℝ) : ℂ)) • (h x y * X - X * h x y) else 0 := by
  rw [ad_apply, ham, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  · simp

/-- **Cluster expansion bound** (eq. (23)): for `X ∈ L S`,
`‖ad_H^n X‖ ≤ ‖X‖ (2M)^n T_n(S)`. -/
theorem ad_pow_le (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M) :
    ∀ (n : ℕ) (S : Finset ℤ) (X : A), X ∈ 𝔄.L S →
      (‖(ad (ham Λ F h) ^ n) X‖₊ : ℝ≥0∞) ≤
        (‖X‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * T Λ (fun r => (F r : ℝ≥0∞)) n S := by
  classical
  intro n
  induction n with
  | zero => intro S X _; simp [T]
  | succ n ih =>
    intro S X hX
    rw [pow_succ, ContinuousLinearMap.mul_apply, ad_ham, map_sum]
    have hterm : ∀ x ∈ Λ, (ad (ham Λ F h) ^ n) (∑ y ∈ Λ, if x < y then
        (((F (y - x).natAbs : ℝ) : ℂ)) • (h x y * X - X * h x y) else 0) =
        ∑ y ∈ Λ, if x < y then (((F (y - x).natAbs : ℝ) : ℂ)) •
          (ad (ham Λ F h) ^ n) (h x y * X - X * h x y) else 0 := by
      intro x _
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · exact map_smul _ _ _
      · exact map_zero _
    rw [Finset.sum_congr rfl hterm]
    refine (ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)).trans ?_
    rw [ENNReal.ofNNReal_finsetSum]
    refine (Finset.sum_le_sum fun x _ => ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)).trans ?_
    simp only [ENNReal.ofNNReal_finsetSum]
    simp only [T, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x < y
    · rw [ite_eq_left hxy]
      by_cases hit : x ∈ S ∨ y ∈ S
      · rw [ite_eq_left ⟨hxy, hit⟩]
        have hmem : h x y * X - X * h x y ∈ 𝔄.L (S ∪ {x, y}) := by
          have h1 : h x y ∈ 𝔄.L (S ∪ {x, y}) := 𝔄.mono Finset.subset_union_right (hloc x y)
          have h2 : X ∈ 𝔄.L (S ∪ {x, y}) := 𝔄.mono Finset.subset_union_left hX
          exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h1 h2) (Subalgebra.mul_mem _ h2 h1)
        have hcomm : (‖h x y * X - X * h x y‖₊ : ℝ≥0∞) ≤ ((2 * M : ℝ≥0) : ℝ≥0∞) * ‖X‖₊ := by
          refine ENNReal.coe_le_coe.2 ((nnnorm_sub_le _ _).trans ?_)
          calc ‖h x y * X‖₊ + ‖X * h x y‖₊ ≤ ‖h x y‖₊ * ‖X‖₊ + ‖X‖₊ * ‖h x y‖₊ :=
                add_le_add (nnnorm_mul_le _ _) (nnnorm_mul_le _ _)
            _ ≤ M * ‖X‖₊ + ‖X‖₊ * M := by gcongr <;> exact hM x y
            _ = 2 * M * ‖X‖₊ := by ring
        have hF : ‖((F (y - x).natAbs : ℝ) : ℂ)‖₊ = F (y - x).natAbs := by
          ext; simp
        rw [nnnorm_smul, hF, ENNReal.coe_mul]
        calc (F (y - x).natAbs : ℝ≥0∞) * ‖(ad (ham Λ F h) ^ n) (h x y * X - X * h x y)‖₊
            ≤ (F (y - x).natAbs : ℝ≥0∞) * ((‖h x y * X - X * h x y‖₊ : ℝ≥0∞) *
                ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * T Λ (fun r => (F r : ℝ≥0∞)) n (S ∪ {x, y})) :=
              mul_le_mul_right (ih _ _ hmem) _
          _ ≤ (F (y - x).natAbs : ℝ≥0∞) * ((((2 * M : ℝ≥0) : ℝ≥0∞) * ‖X‖₊) *
                ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * T Λ (fun r => (F r : ℝ≥0∞)) n (S ∪ {x, y})) := by
              gcongr
          _ = _ := by push_cast; ring
      · rw [ite_eq_right (fun h' => hit h'.2)]
        have hdis : Disjoint ({x, y} : Finset ℤ) S := by
          rw [Finset.disjoint_left]
          intro z hz hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hit (Or.inl hzS)
          · exact hit (Or.inr hzS)
        have : h x y * X - X * h x y = 0 := by
          rw [𝔄.comm hdis _ (hloc x y) _ hX, sub_self]
        simp [this]
    · rw [ite_eq_right hxy, ite_eq_right (fun h' => hxy h'.1)]
      simp

variable [CompleteSpace A]

/-- `e^{a} Q e^{-a} = ∑_n ad_a^n(Q)/n!`. -/
theorem conj_exp_hasSum (a Q : A) :
    HasSum (fun n => ((n ! : ℂ)⁻¹) • ((ad a ^ n) Q))
      (NormedSpace.exp a * Q * NormedSpace.exp (-a)) := by
  set L : A →L[ℂ] A := ContinuousLinearMap.mul ℂ A a
  set R : A →L[ℂ] A := (ContinuousLinearMap.mul ℂ A).flip a
  have hc : Commute L (-R) := by
    ext X; simp [L, R, mul_assoc]
  have hball : ∀ T : A →L[ℂ] A,
      T ∈ Metric.eball (0 : A →L[ℂ] A) (NormedSpace.expSeries ℂ (A →L[ℂ] A)).radius := by
    intro T
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hexp : NormedSpace.exp (ad a) = NormedSpace.exp L * NormedSpace.exp (-R) := by
    rw [show ad a = L + -R by simp [ad, L, R, sub_eq_add_neg]]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hc (hball _) (hball _)
  -- `exp L` acts as left multiplication by `exp a`
  have hL : ∀ Y, (NormedSpace.exp L) Y = NormedSpace.exp a * Y := by
    intro Y
    have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) L).mapL
      (ContinuousLinearMap.apply ℂ A Y))
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right Y
    refine h1.unique ?_
    convert h2 using 1
    funext n
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, smul_mul_assoc]
    congr 1
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, pow_succ', mul_assoc]; rfl
  have hR : ∀ Y, (NormedSpace.exp (-R)) Y = Y * NormedSpace.exp (-a) := by
    intro Y
    have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-R)).mapL
      (ContinuousLinearMap.apply ℂ A Y))
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-a)).mul_left Y
    refine h1.unique ?_
    convert h2 using 1
    funext n
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply, mul_smul_comm]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, pow_succ]
      simp [R, mul_assoc]
  have h := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (ad a)).mapL
    (ContinuousLinearMap.apply ℂ A Q))
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply] at h
  convert h using 1
  rw [hexp, ContinuousLinearMap.mul_apply, hR, hL, mul_assoc]

lemma smul_pow_apply (c : ℂ) (D : A →L[ℂ] A) (n : ℕ) (Q : A) :
    ((c • D) ^ n) Q = c ^ n • (D ^ n) Q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, ContinuousLinearMap.smul_apply, map_smul,
      smul_smul, pow_succ' c, pow_succ' D, ContinuousLinearMap.mul_apply]

/-- The complex-time evolution `τ_z(Q) = e^{izH} Q e^{-izH}`. -/
def tau (H : A) (z : ℂ) (Q : A) : A :=
  NormedSpace.exp ((Complex.I * z) • H) * Q * NormedSpace.exp (-((Complex.I * z) • H))

/-- The commutator (Dyson) series, eq. (22). -/
theorem tau_hasSum (H : A) (z : ℂ) (Q : A) :
    HasSum (fun n => ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad H ^ n) Q)) (tau H z Q) := by
  have := conj_exp_hasSum ((Complex.I * z) • H) Q
  rw [ad_smul] at this
  simp only [smul_pow_apply, smul_smul] at this
  exact this

end

end Thm1
