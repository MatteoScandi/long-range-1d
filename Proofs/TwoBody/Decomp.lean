import TwoBody.Pieces

/-!
# The scale parameters and the telescoping decomposition

Fix `α > 2`, `J₀ > 0` and a time `t ≥ 0`. Set `χ = (1+t)^{2/(α-2)}` (the cut-off), `v = 4 e J₀`,
and the radii `n_m = N₀ + m ⌈χ⌉` with `N₀ = ⌈χ (v t + 1)⌉`. For a two-site operator `Q`, the
pieces `W_m(s)` are differences of short-range dynamics restricted to `Λ2 c d (n_m)`. They are
strictly local in `Λ2 c d (n_m)`, they telescope to `τ⁰_s(Q)`, and
`‖W_m(s)‖ ≤ ‖Q‖ cw_m` for `0 ≤ s ≤ t`, with `cw_0 = 1` and `cw_m = 2 C_d e^{-m}`.
-/

open NormedSpace Complex Metric Finset Real
open scoped Classical

noncomputable section

namespace TwoBody

open LiebRobinson PowerLaw

/-- Scale parameters at time `t`. -/
structure Scale where
  α : ℝ
  J : ℝ
  J₀ : ℝ
  t : ℝ
  hα : 2 < α
  hJ : 0 ≤ J
  hJ₀ : 0 < J₀
  ht : 0 ≤ t

namespace Scale

variable (P : Scale)

def χ : ℝ := (1 + P.t) ^ (2 / (P.α - 2))

lemma one_le_χ : 1 ≤ P.χ :=
  Real.one_le_rpow (by linarith [P.ht]) (div_nonneg (by norm_num) (by linarith [P.hα]))

lemma χ_pos : 0 < P.χ := by linarith [P.one_le_χ]

def v : ℝ := Model.vel P.J₀

lemma v_pos : 0 < P.v := by unfold v Model.vel; have := P.hJ₀; positivity

def Nχ : ℕ := ⌈P.χ⌉₊

def N0 : ℕ := ⌈P.χ * (P.v * P.t + 1)⌉₊

def n (m : ℕ) : ℕ := P.N0 + m * P.Nχ

lemma χ_le_Nχ : P.χ ≤ P.Nχ := Nat.le_ceil _

lemma one_le_Nχ : 1 ≤ P.Nχ := by
  have := P.χ_le_Nχ; have := P.one_le_χ
  exact_mod_cast (show (1 : ℝ) ≤ P.Nχ by linarith)

lemma N0_ge : P.χ * (P.v * P.t + 1) ≤ P.N0 := Nat.le_ceil _

lemma n_ge (m : ℕ) : P.χ * (P.v * P.t + 1 + m) ≤ P.n m := by
  unfold n; push_cast
  have h1 := P.N0_ge
  have h2 : P.χ * m ≤ (m : ℝ) * P.Nχ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left P.χ_le_Nχ (Nat.cast_nonneg m)
  nlinarith

lemma χ_le_n (m : ℕ) : P.χ ≤ P.n m := by
  have := P.n_ge m
  have hv := P.v_pos; have ht := P.ht; have hχ := P.χ_pos
  have : P.χ * 1 ≤ P.χ * (P.v * P.t + 1 + m) := by
    apply mul_le_mul_of_nonneg_left _ hχ.le
    have : 0 ≤ P.v * P.t := mul_nonneg hv.le ht
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  linarith

lemma exp_le (m : ℕ) {s : ℝ} (hs : s ≤ P.t) :
    Real.exp (P.v * s - P.n m / P.χ) ≤ Real.exp (-1 - m) := by
  apply Real.exp_le_exp.mpr
  have h := P.n_ge m
  have hχ := P.χ_pos
  have : P.v * P.t + 1 + m ≤ P.n m / P.χ := by
    rw [le_div_iff₀ hχ]; linarith
  have : P.v * s ≤ P.v * P.t := mul_le_mul_of_nonneg_left hs P.v_pos.le
  linarith

lemma n_mono {m k : ℕ} (h : m ≤ k) : P.n m ≤ P.n k := by
  unfold n; have := Nat.mul_le_mul_right P.Nχ h; omega

/-- The constant of the restriction error. -/
def Cd : ℝ := 4 * Real.exp 1 * Model.Ccross P.α P.J P.J₀ / P.v

lemma Cd_nonneg : 0 ≤ P.Cd := by
  unfold Cd Model.Ccross Model.ST
  have := P.v_pos; have := P.hJ; have := P.hJ₀
  have : 0 < P.α - 2 := by linarith [P.hα]
  have : 0 < P.α - 1 := by linarith [P.hα]
  positivity

/-- Weights of the pieces. -/
def cw (m : ℕ) : ℝ := if m = 0 then 1 else 2 * P.Cd * Real.exp (-(m : ℝ))

lemma cw_nonneg (m : ℕ) : 0 ≤ P.cw m := by
  unfold cw; split_ifs
  · norm_num
  · have := P.Cd_nonneg; positivity

end Scale

variable {𝔄 : Type*} [CStarAlgebra 𝔄] (M : Model 𝔄) (P : Scale)

namespace Model

lemma ball_mono (c : ℤ) {n k : ℕ} (h : n ≤ k) : ball c n ⊆ ball c k := by
  intro z hz; simp only [ball, Finset.mem_Icc] at hz ⊢; omega

lemma Λ2_mono (c d : ℤ) {n k : ℕ} (h : n ≤ k) : Λ2 c d n ⊆ Λ2 c d k :=
  Finset.union_subset_union (ball_mono c h) (ball_mono d h)

/-- Restricted dynamics at level `m`. -/
def Pr (c d : ℤ) (Q : 𝔄) (m : ℕ) (s : ℝ) : 𝔄 := τ (M.H0R P.χ (Λ2 c d (P.n m))) s Q

/-- The pieces. -/
def W (c d : ℤ) (Q : 𝔄) (m : ℕ) (s : ℝ) : 𝔄 :=
  if m = 0 then M.Pr P c d Q 0 s else M.Pr P c d Q m s - M.Pr P c d Q (m - 1) s

lemma Pr_mem {c d : ℤ} {Q : 𝔄} (hQ : Q ∈ M.loc (({c, d} : Finset ℤ) : Set ℤ)) (m : ℕ)
    (s : ℝ) : M.Pr P c d Q m s ∈ M.loc ((Λ2 c d (P.n m) : Finset ℤ) : Set ℤ) := by
  apply M.τ_mem (M.H0R_mem _ _)
  apply M.mono _ hQ
  intro z hz
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact Λ2_center_left _ _ _
  · exact Λ2_center_right _ _ _

lemma W_mem {c d : ℤ} {Q : 𝔄} (hQ : Q ∈ M.loc (({c, d} : Finset ℤ) : Set ℤ)) (m : ℕ)
    (s : ℝ) : M.W P c d Q m s ∈ M.loc ((Λ2 c d (P.n m) : Finset ℤ) : Set ℤ) := by
  unfold W
  split_ifs with h
  · subst h; exact M.Pr_mem P hQ 0 s
  · apply Subalgebra.sub_mem _ (M.Pr_mem P hQ m s)
    exact M.mono (Finset.coe_subset.mpr (Λ2_mono c d (P.n_mono (Nat.sub_le m 1))))
      (M.Pr_mem P hQ (m - 1) s)

lemma τ_sa {H Q : 𝔄} (hH : IsSelfAdjoint H) (hQ : IsSelfAdjoint Q) (s : ℝ) :
    IsSelfAdjoint (τ H s Q) := by
  unfold τ
  show star (U H s * Q * U H (-s)) = U H s * Q * U H (-s)
  rw [star_mul, star_mul, star_U hH, star_U hH, hQ.star_eq, neg_neg, mul_assoc]

lemma W_sa {c d : ℤ} {Q : 𝔄} (hQ : IsSelfAdjoint Q) (m : ℕ) (s : ℝ) :
    IsSelfAdjoint (M.W P c d Q m s) := by
  unfold W Pr
  split_ifs
  · exact τ_sa (M.Hpart_sa _) hQ s
  · exact (τ_sa (M.Hpart_sa _) hQ s).sub (τ_sa (M.Hpart_sa _) hQ s)

lemma W_telescope (c d : ℤ) (Q : 𝔄) (s : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), M.W P c d Q m s = M.Pr P c d Q N s := by
  induction N with
  | zero => simp [W]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [W, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    abel

/-- If the restriction region contains every short term, restricted = full dynamics. -/
lemma Pr_eq_full (c d : ℤ) (Q : 𝔄) (N : ℕ) (s : ℝ)
    (hcover : ∀ i, M.short P.χ i → M.S i ⊆ Λ2 c d (P.n N)) :
    M.Pr P c d Q N s = τ (M.H0 P.χ) s Q := by
  unfold Pr H0 H0R
  rw [M.Hpart_congr (Q := M.short P.χ)]
  intro i; constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, hcover i h⟩

/-- **Norm of the pieces.** -/
lemma W_norm {c d : ℤ} {Q : 𝔄} (hQ : Q ∈ M.loc (({c, d} : Finset ℤ) : Set ℤ))
    (hJ : M.PairBound P.α P.J)
    (hsite : ∀ z, ∑ i ∈ univ.filter (fun i => z ∈ M.S i), ‖M.Φ i‖ ≤ P.J₀)
    (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ P.t) :
    ‖M.W P c d Q m s‖ ≤ ‖Q‖ * P.cw m := by
  have herr : ∀ k : ℕ, ‖τ (M.H0 P.χ) s Q - M.Pr P c d Q k s‖ ≤
      P.Cd * ‖Q‖ * Real.exp (-1 - k) := by
    intro k
    have h := M.restrict_err P.hα P.hJ P.hJ₀ P.one_le_χ hJ hsite c d (P.n k) (P.χ_le_n k)
      Q hQ s hs0
    have he := P.exp_le k hst
    unfold Pr
    calc _ ≤ _ := h
      _ = P.Cd * ‖Q‖ * Real.exp (Model.vel P.J₀ * s - (P.n k) / P.χ) := by
          unfold Scale.Cd Scale.v; ring
      _ ≤ P.Cd * ‖Q‖ * Real.exp (-1 - k) := by
          have := P.Cd_nonneg
          unfold Scale.v at he
          gcongr
  unfold W Scale.cw
  split_ifs with h
  · subst h
    unfold Pr H0R
    rw [norm_τ (M.Hpart_sa _)]; simp
  · have h1 := herr m
    have h2 := herr (m - 1)
    have hm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]; simp
    rw [hm] at h2
    have e1 : Real.exp (-1 - (m : ℝ)) ≤ Real.exp (-(m : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have e2 : Real.exp (-1 - ((m : ℝ) - 1)) = Real.exp (-(m : ℝ)) := by ring_nf
    rw [e2] at h2
    calc ‖M.Pr P c d Q m s - M.Pr P c d Q (m - 1) s‖
        = ‖(τ (M.H0 P.χ) s Q - M.Pr P c d Q (m - 1) s) -
            (τ (M.H0 P.χ) s Q - M.Pr P c d Q m s)‖ := by congr 1; abel
      _ ≤ ‖τ (M.H0 P.χ) s Q - M.Pr P c d Q (m - 1) s‖ +
            ‖τ (M.H0 P.χ) s Q - M.Pr P c d Q m s‖ := norm_sub_le _ _
      _ ≤ P.Cd * ‖Q‖ * Real.exp (-(m : ℝ)) + P.Cd * ‖Q‖ * Real.exp (-1 - m) := by
          gcongr
      _ ≤ P.Cd * ‖Q‖ * Real.exp (-(m : ℝ)) + P.Cd * ‖Q‖ * Real.exp (-(m : ℝ)) := by
          have := P.Cd_nonneg
          gcongr
      _ = ‖Q‖ * (2 * P.Cd * Real.exp (-(m : ℝ))) := by ring

end Model

end TwoBody
