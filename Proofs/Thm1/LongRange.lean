import Thm1.Main

/-!
# Theorem 5, eqs. (19) and (21): cutting long bonds

`H = H_{≤R} + H_{>R}`.  `B_m^R` is the truncated series of `H_{≤R}`; it is
supported within distance `m R` of `supp Q`, and the difference
`Γ = D_m - B_m^R` is bounded by `e^{-ξ R / 2}`.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace Thm1

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Short- and long-range parts of the profile. -/
def Fshort (F : ℕ → ℝ≥0) (R : ℕ) : ℕ → ℝ≥0 := fun r => if r ≤ R then F r else 0
def Flong (F : ℕ → ℝ≥0) (R : ℕ) : ℕ → ℝ≥0 := fun r => if r ≤ R then 0 else F r

lemma ad_add (a b : A) : ad (a + b) = ad a + ad b := by
  ext X; simp [add_mul, mul_add]; abel

lemma ham_split (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (h : ℤ → ℤ → A) (R : ℕ) :
    ham Λ F h = ham Λ (Fshort F R) h + ham Λ (Flong F R) h := by
  simp only [ham, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · by_cases hR : (y - x).natAbs ≤ R <;> simp [Fshort, Flong, hR]
  · simp

/-- Weighted clusters containing at least one long bond. -/
def G (Λ : Finset ℤ) (F : ℕ → ℝ≥0∞) (R : ℕ) : ℕ → Finset ℤ → ℝ≥0∞
  | 0, _ => 0
  | n + 1, S => ∑ x ∈ Λ, ∑ y ∈ Λ,
      if x < y ∧ (x ∈ S ∨ y ∈ S) then
        (if (y - x).natAbs ≤ R then F (y - x).natAbs * G Λ F R n (S ∪ {x, y})
          else F (y - x).natAbs * T Λ F n (S ∪ {x, y}))
      else 0

lemma T_mono (Λ : Finset ℤ) {F F' : ℕ → ℝ≥0∞} (hF : ∀ r, 1 ≤ r → F r ≤ F' r) :
    ∀ n S, T Λ F n S ≤ T Λ F' n S := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro S
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with hxy
    · exact mul_le_mul' (hF _ (by omega)) (ih _)
    · rfl

lemma G_le (Λ : Finset ℤ) {F F' : ℕ → ℝ≥0∞} (R : ℕ) (θ : ℝ≥0∞)
    (hF : ∀ r, 1 ≤ r → F r ≤ F' r) (hθ : ∀ r, R < r → F r ≤ θ * F' r) :
    ∀ n S, G Λ F R n S ≤ θ * T Λ F' n S := by
  intro n
  induction n with
  | zero => intros; simp [G]
  | succ n ih =>
    intro S
    simp only [G, T, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    split_ifs with hxy hR
    · calc F (y - x).natAbs * G Λ F R n (S ∪ {x, y})
          ≤ F' (y - x).natAbs * (θ * T Λ F' n (S ∪ {x, y})) :=
            mul_le_mul' (hF _ (by omega)) (ih _)
        _ = _ := by ring
    · calc F (y - x).natAbs * T Λ F n (S ∪ {x, y})
          ≤ (θ * F' (y - x).natAbs) * T Λ F' n (S ∪ {x, y}) :=
            mul_le_mul' (hθ _ (by omega)) (T_mono Λ hF n _)
        _ = _ := by ring
    · simp

/-- Operator bound for the difference of the two commutator powers. -/
theorem ad_pow_sub_le (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (R : ℕ)
    (h : ℤ → ℤ → A) (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0)
    (hM : ∀ x y, ‖h x y‖₊ ≤ M) :
    ∀ (n : ℕ) (S : Finset ℤ) (X : A), X ∈ 𝔄.L S →
      (‖(ad (ham Λ F h) ^ n) X - (ad (ham Λ (Fshort F R) h) ^ n) X‖₊ : ℝ≥0∞) ≤
        (‖X‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * G Λ (fun r => (F r : ℝ≥0∞)) R n S := by
  classical
  set D := ad (ham Λ F h)
  set Ds := ad (ham Λ (Fshort F R) h)
  have hD : ∀ Y, D Y = Ds Y + ad (ham Λ (Flong F R) h) Y := by
    intro Y
    simp only [D, Ds]
    rw [ham_split Λ F h R, ad_add, ContinuousLinearMap.add_apply]
  intro n
  induction n with
  | zero => intro S X _; simp [G]
  | succ n ih =>
    intro S X hX
    have eD : ∀ (E : A →L[ℂ] A) (G : ℕ → ℝ≥0), E (ad (ham Λ G h) X) =
        ∑ x ∈ Λ, ∑ y ∈ Λ, if x < y then
          (((G (y - x).natAbs : ℝ) : ℂ)) • E (h x y * X - X * h x y) else 0 := by
      intro E G
      rw [ad_ham, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · exact map_smul _ _ _
      · exact map_zero _
    have hsplit : (D ^ (n + 1)) X - (Ds ^ (n + 1)) X =
        ∑ x ∈ Λ, ∑ y ∈ Λ, if x < y then
          ((((Fshort F R) (y - x).natAbs : ℝ) : ℂ) •
              ((D ^ n) (h x y * X - X * h x y) - (Ds ^ n) (h x y * X - X * h x y)) +
            (((Flong F R) (y - x).natAbs : ℝ) : ℂ) • (D ^ n) (h x y * X - X * h x y))
          else 0 := by
      rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hD,
        map_add, eD (D ^ n) (Fshort F R), eD (D ^ n) (Flong F R), eD (Ds ^ n) (Fshort F R),
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · rw [smul_sub]; abel
      · simp
    rw [hsplit]
    refine (ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)).trans ?_
    rw [ENNReal.ofNNReal_finsetSum]
    refine (Finset.sum_le_sum fun x _ => ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)).trans ?_
    simp only [ENNReal.ofNNReal_finsetSum]
    simp only [G, Finset.mul_sum]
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
        set w := h x y * X - X * h x y
        have hcoef : ∀ t : ℝ≥0, ‖((t : ℝ) : ℂ)‖₊ = t := fun t => by ext; simp
        by_cases hR : (y - x).natAbs ≤ R
        · rw [ite_eq_left hR]
          have e1 : (Fshort F R) (y - x).natAbs = F (y - x).natAbs := by simp [Fshort, hR]
          have e2 : (Flong F R) (y - x).natAbs = 0 := by simp [Flong, hR]
          rw [e1, e2]
          simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_smul, add_zero]
          rw [nnnorm_smul, hcoef, ENNReal.coe_mul]
          calc (F (y - x).natAbs : ℝ≥0∞) * ‖(D ^ n) w - (Ds ^ n) w‖₊
              ≤ (F (y - x).natAbs : ℝ≥0∞) * ((‖w‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
                  G Λ (fun r => (F r : ℝ≥0∞)) R n (S ∪ {x, y})) :=
                mul_le_mul_right (ih _ _ hmem) _
            _ ≤ (F (y - x).natAbs : ℝ≥0∞) * ((((2 * M : ℝ≥0) : ℝ≥0∞) * ‖X‖₊) *
                  ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * G Λ (fun r => (F r : ℝ≥0∞)) R n (S ∪ {x, y})) := by
                gcongr
            _ = _ := by push_cast; ring
        · rw [ite_eq_right hR]
          have e1 : (Fshort F R) (y - x).natAbs = 0 := by simp [Fshort, hR]
          have e2 : (Flong F R) (y - x).natAbs = F (y - x).natAbs := by simp [Flong, hR]
          rw [e1, e2]
          simp only [NNReal.coe_zero, Complex.ofReal_zero, zero_smul, zero_add]
          rw [nnnorm_smul, hcoef, ENNReal.coe_mul]
          calc (F (y - x).natAbs : ℝ≥0∞) * ‖(D ^ n) w‖₊
              ≤ (F (y - x).natAbs : ℝ≥0∞) * ((‖w‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
                  T Λ (fun r => (F r : ℝ≥0∞)) n (S ∪ {x, y})) :=
                mul_le_mul_right (ad_pow_le 𝔄 Λ F h hloc M hM n _ _ hmem) _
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

/-! ### Locality of `B_m^R` -/

/-- The `r`-neighbourhood of `S`. -/
def nbhd (S : Finset ℤ) (r : ℕ) : Finset ℤ := S.biUnion fun s => Finset.Icc (s - r) (s + r)

lemma subset_nbhd (S : Finset ℤ) (r : ℕ) : S ⊆ nbhd S r := by
  intro s hs
  simp only [nbhd, Finset.mem_biUnion, Finset.mem_Icc]
  exact ⟨s, hs, by omega, by omega⟩

lemma nbhd_mono (S : Finset ℤ) {r r' : ℕ} (h : r ≤ r') : nbhd S r ⊆ nbhd S r' := by
  intro t ht
  simp only [nbhd, Finset.mem_biUnion, Finset.mem_Icc] at ht ⊢
  obtain ⟨s, hs, h1, h2⟩ := ht
  exact ⟨s, hs, by omega, by omega⟩

theorem ad_short_mem (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (R : ℕ)
    (h : ℤ → ℤ → A) (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (S : Finset ℤ) (k : ℕ) (X : A)
    (hX : X ∈ 𝔄.L (nbhd S k)) : ad (ham Λ (Fshort F R) h) X ∈ 𝔄.L (nbhd S (k + R)) := by
  classical
  rw [ad_ham]
  refine Subalgebra.sum_mem _ fun x _ => Subalgebra.sum_mem _ fun y _ => ?_
  split_ifs with hxy
  · by_cases hR : (y - x).natAbs ≤ R
    · by_cases hit : x ∈ nbhd S k ∨ y ∈ nbhd S k
      · refine Subalgebra.smul_mem _ ?_ _
        have hsub : nbhd S k ∪ {x, y} ⊆ nbhd S (k + R) := by
          intro t ht
          rcases Finset.mem_union.1 ht with ht | ht
          · exact nbhd_mono S (by omega) ht
          · simp only [nbhd, Finset.mem_biUnion, Finset.mem_Icc] at hit ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases hit with ⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩ <;>
              exact ⟨s, hs, by omega, by omega⟩
        have h1 : h x y ∈ 𝔄.L (nbhd S (k + R)) :=
          𝔄.mono (Finset.subset_union_right.trans hsub) (hloc x y)
        have h2 : X ∈ 𝔄.L (nbhd S (k + R)) := 𝔄.mono (nbhd_mono S (by omega)) hX
        exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h1 h2) (Subalgebra.mul_mem _ h2 h1)
      · have hdis : Disjoint ({x, y} : Finset ℤ) (nbhd S k) := by
          rw [Finset.disjoint_left]
          intro z hz hzS
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hit (Or.inl hzS)
          · exact hit (Or.inr hzS)
        rw [𝔄.comm hdis _ (hloc x y) _ hX, sub_self, smul_zero]
        exact Subalgebra.zero_mem _
    · have : (Fshort F R) (y - x).natAbs = 0 := by simp [Fshort, hR]
      rw [this]; simp
  · exact Subalgebra.zero_mem _

theorem ad_short_pow_mem (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (R : ℕ)
    (h : ℤ → ℤ → A) (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (S : Finset ℤ) (Q : A)
    (hQ : Q ∈ 𝔄.L S) : ∀ n, (ad (ham Λ (Fshort F R) h) ^ n) Q ∈ 𝔄.L (nbhd S (n * R)) := by
  intro n
  induction n with
  | zero => simpa using 𝔄.mono (subset_nbhd S 0) hQ
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, show (n + 1) * R = n * R + R by ring]
    exact ad_short_mem 𝔄 Λ F R h hloc S _ _ ih

variable [CompleteSpace A]

/-- **Eq. (19), locality**: `B_m^R(Q)` is supported within distance `m R` of `supp Q`. -/
theorem thm1_B_local (𝔄 : QuasiLocal A) (Λ : Finset ℤ) (F : ℕ → ℝ≥0) (R : ℕ)
    (h : ℤ → ℤ → A) (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (S : Finset ℤ) (Q : A)
    (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) :
    Dtrunc (ham Λ (Fshort F R) h) z Q m ∈ 𝔄.L (nbhd S (m * R)) := by
  refine Subalgebra.sum_mem _ fun n hn => Subalgebra.smul_mem _ ?_ _
  have hn : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  exact 𝔄.mono (nbhd_mono S (Nat.mul_le_mul_right R hn))
    (ad_short_pow_mem 𝔄 Λ F R h hloc S Q hQ n)

/-- **Eq. (21)**: with `p = e^{-ξ}` and `p' = √p = e^{-ξ/2}`,
`‖D_m - B_m^R‖ ≤ ‖Q‖ p'^R Φ'_S(2M|z|) = ‖Q‖ e^{-ξ R/2} Φ'_S(2M|z|)`,
where `Φ'` is the majorant of Theorem 5 for the decay rate `ξ/2`. -/
theorem thm1_longrange (𝔄 : QuasiLocal A) {p : ℝ≥0} (hp : p < 1) (Λ : Finset ℤ)
    (F : ℕ → ℝ≥0) (hF : ∀ r, 1 ≤ r → F r ≤ p ^ (r - 1)) (R : ℕ) (h : ℤ → ℤ → A)
    (hloc : ∀ x y, h x y ∈ 𝔄.L {x, y}) (M : ℝ≥0) (hM : ∀ x y, ‖h x y‖₊ ≤ M)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) (m : ℕ) :
    ‖Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m‖₊ ≤
      ‖Q‖₊ * NNReal.sqrt p ^ R * Φ (NNReal.sqrt p) S.card (2 * M * ‖z‖₊) := by
  set p' := NNReal.sqrt p
  have hp' : p' < 1 := by
    rw [show (1 : ℝ≥0) = NNReal.sqrt 1 by simp]; exact NNReal.sqrt_lt_sqrt.2 hp
  have hp'1 : p' ≤ 1 := hp'.le
  set F' : ℕ → ℝ≥0 := fun r => p' ^ (r - 1)
  have hFF' : ∀ r, 1 ≤ r → ((F r : ℝ≥0∞)) ≤ (F' r : ℝ≥0∞) := by
    intro r hr
    refine ENNReal.coe_le_coe.2 ((hF r hr).trans ?_)
    simp only [F']
    refine pow_le_pow_left₀ (zero_le) ?_ _
    calc p = p' * p' := by simp [p']
      _ ≤ 1 * p' := by gcongr
      _ = p' := one_mul _
  have hθ : ∀ r, R < r → ((F r : ℝ≥0∞)) ≤ ((p' ^ R : ℝ≥0) : ℝ≥0∞) * (F' r : ℝ≥0∞) := by
    intro r hr
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 ((hF r (by omega)).trans ?_)
    simp only [F']
    calc p ^ (r - 1) = p' ^ (r - 1) * p' ^ (r - 1) := by
          rw [← mul_pow]; simp [p']
      _ ≤ p' ^ R * p' ^ (r - 1) := by
          exact mul_le_mul_left (pow_le_pow_of_le_one zero_le hp'1 (by omega : R ≤ r - 1)) _
  have hdiff : Dtrunc (ham Λ F h) z Q m - Dtrunc (ham Λ (Fshort F R) h) z Q m =
      ∑ n ∈ range (m + 1), ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) •
        ((ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q) := by
    simp only [Dtrunc, ← Finset.sum_sub_distrib, smul_sub]
  rw [hdiff, ← ENNReal.coe_le_coe]
  refine (ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)).trans ?_
  rw [ENNReal.ofNNReal_finsetSum]
  set x : ℝ≥0 := 2 * M * ‖z‖₊
  calc ∑ n ∈ range (m + 1), (‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) •
          ((ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q)‖₊ : ℝ≥0∞)
      ≤ ∑ n ∈ range (m + 1), (‖Q‖₊ : ℝ≥0∞) * ((p' ^ R : ℝ≥0) : ℝ≥0∞) *
          (((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ (fun r => (F' r : ℝ≥0∞)) n S) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [nnnorm_smul, ENNReal.coe_mul]
        have hc : ((‖(n ! : ℂ)⁻¹ * (Complex.I * z) ^ n‖₊ : ℝ≥0) : ℝ≥0∞) =
            ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n := by
          rw [nnnorm_mul, nnnorm_pow, nnnorm_mul, Complex.nnnorm_I, one_mul,
            nnnorm_inv, Complex.nnnorm_natCast, ENNReal.coe_mul, ENNReal.coe_pow,
            ENNReal.coe_inv (by exact_mod_cast (Nat.factorial_pos n).ne'), ENNReal.coe_natCast]
        rw [hc]
        calc ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n *
              (‖(ad (ham Λ F h) ^ n) Q - (ad (ham Λ (Fshort F R) h) ^ n) Q‖₊ : ℝ≥0∞)
            ≤ ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n *
              ((‖Q‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
                (((p' ^ R : ℝ≥0) : ℝ≥0∞) * T Λ (fun r => (F' r : ℝ≥0∞)) n S)) := by
              gcongr
              refine (ad_pow_sub_le 𝔄 Λ F R h hloc M hM n S Q hQ).trans ?_
              gcongr
              exact G_le Λ R _ hFF' hθ n S
          _ = _ := by simp only [x]; push_cast; ring
    _ ≤ (‖Q‖₊ : ℝ≥0∞) * ((p' ^ R : ℝ≥0) : ℝ≥0∞) *
          ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (x : ℝ≥0∞) ^ n * T Λ (fun r => (F' r : ℝ≥0∞)) n S := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_right (ENNReal.sum_le_tsum _) _
    _ ≤ (‖Q‖₊ : ℝ≥0∞) * ((p' ^ R : ℝ≥0) : ℝ≥0∞) * (Φ p' S.card x : ℝ≥0∞) := by
        gcongr
        exact T_egf_le_Φ hp' Λ F' (fun r _ => le_rfl) S hS x
    _ = _ := by push_cast; ring

end

end Thm1
