import KBody.Main
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Supporting Theorem K.2: the thermodynamic limit of the complex time evolution is entire

Same setting as `KBody/Main.lean` (`k`-body interactions, `‖Φ(X)‖ ≤ M e^{-ξ diam X}`,
`2 ≤ |X| ≤ k`).  Volumes `Λ_L = [-L, L]`.

* `series_bound`: `Σ_n r^n/n! ‖ad_{H_Λ}^n Q‖ ≤ ‖Q‖ K(r)`, `K(r) = 𝓑_{ξ/2k}(x e^{x q})^{2|S|}`,
  `x = 2MCr`, uniformly in `Λ`.
* `coeff_tendsto`: for each `n`, `ad_{H_{Λ_L}}^n Q` converges as `L → ∞`
  (induction on `n`; dominated convergence over the countable set of supports `X`, with the
  volume-independent domination `‖ad_{H_Λ}^n Y‖ ≤ n! ‖Y‖ K₁(|supp Y|)`).
* `kbody_thermodynamic_limit`: there is an entire `τ^∞(Q) : ℂ → A` with
  `τ_z^{Λ_L}(Q) → τ_z^∞(Q)` uniformly on every disk, and `‖τ_z^∞(Q)‖ ≤ ‖Q‖ K(|z|)`.
-/

open scoped ENNReal NNReal BigOperators Nat Topology
open Finset Filter

namespace KBody

open Thm1 Thm2

noncomputable section

/-- The volumes `Λ_L = [-L, L]`. -/
def Lam (L : ℕ) : Finset ℤ := Finset.Icc (-(L : ℤ)) L

lemma eventually_subset_Lam (X : Finset ℤ) : ∀ᶠ L in atTop, X ⊆ Lam L := by
  refine Filter.eventually_atTop.2 ⟨X.sup fun x => x.natAbs, fun L hL x hx => ?_⟩
  have h1 : x.natAbs ≤ X.sup fun x => x.natAbs := Finset.le_sup (f := fun x => x.natAbs) hx
  simp only [Lam, Finset.mem_Icc]
  omega

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The volume-independent majorant `K(r) = 𝓑_{ξ/2k}(x e^{x q_{ξ/2k}})^{2s}`, `x = 2MCr`. -/
def KB (k : ℕ) (ξ : ℝ) (M : ℝ≥0) (s : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  Bq (pξ (ξ / (2 * k))) (Ck k ξ * (2 * M * r)) ^ (2 * s)

lemma one_le_Bq {k : ℕ} {ξ : ℝ} (hk : 2 ≤ k) (hξ : 0 < ξ) (M : ℝ≥0) (r : ℝ≥0) :
    1 ≤ Bq (pξ (ξ / (2 * k))) (Ck k ξ * (2 * M * r)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact one_le_Bfun (pξ_lt_one (by positivity)) _

/-- `Σ_n r^n/n! ‖ad_{H_Λ}^n Q‖ ≤ ‖Q‖ K(r)`, uniformly in the volume. -/
theorem series_bound (𝔄 : QuasiLocal A) (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 < ξ)
    (Λ : Finset ℤ) (Φ : Finset ℤ → A) (hloc : ∀ X, Φ X ∈ 𝔄.L X) (M : ℝ≥0)
    (hM : ∀ X, ‖Φ X‖₊ ≤ M * (Real.exp (-(ξ * diam X))).toNNReal)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (r : ℝ≥0) :
    ∑' n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) ^ n * (‖(ad (hamK k Λ Φ) ^ n) Q‖₊ : ℝ≥0∞) ≤
      (‖Q‖₊ : ℝ≥0∞) * (KB k ξ M S.card r : ℝ≥0∞) := by
  set β := ξ / (2 * k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hβ : 0 < β := by positivity
  set C₀ : ℝ≥0 := (Real.exp (2 / (Real.exp (ξ / (2 * (k - 1))) - 1))).toNNReal
  have hC : ∀ v, ∑ X ∈ Xs k Λ, (if v ∈ X then aw ξ X else 0) ≤ (C₀ : ℝ≥0∞) :=
    fun v => hC_explicit k hk hξ Λ v
  have hCk : Ck k ξ = 2 * C₀ := rfl
  set H := hamK k Λ Φ
  set x : ℝ≥0 := 2 * M * r
  set F : ℕ → ℝ≥0 := Fb β
  have hFp : ∀ r, 1 ≤ r → F r ≤ pξ β ^ (r - 1) := by
    intro r hr
    rw [← NNReal.coe_le_coe, coe_pξ_pow]
    simp only [F, Fb]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Nat.cast_sub hr]
    refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith
  have hterm : ∀ n, ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) ^ n * (‖(ad H ^ n) Q‖₊ : ℝ≥0∞) ≤
      (‖Q‖₊ : ℝ≥0∞) * (((n ! : ℕ) : ℝ≥0∞)⁻¹ * ((Ck k ξ * x : ℝ≥0) : ℝ≥0∞) ^ n *
        Thm1.T (Λ ∪ S) (fun r => (F r : ℝ≥0∞)) n S) := by
    intro n
    have h1 := adK_pow_le 𝔄 k Λ Φ hloc M (fun X => (Real.exp (-(ξ * diam X))).toNNReal) hM n S Q hQ
    have h2 := Tk_le_T k hk hξ.le Λ (C₀ : ℝ≥0∞) hC n S hS
    calc ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) ^ n * (‖(ad H ^ n) Q‖₊ : ℝ≥0∞)
        ≤ ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) ^ n * ((‖Q‖₊ : ℝ≥0∞) *
            ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * ((2 * (C₀ : ℝ≥0∞)) ^ n *
              Thm1.T (Λ ∪ S) (fun r => (F r : ℝ≥0∞)) n S)) := by
          gcongr
          exact h1.trans (mul_le_mul_right h2 _)
      _ = _ := by
          rw [show ((Ck k ξ * x : ℝ≥0) : ℝ≥0∞) ^ n = ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
              (2 * (C₀ : ℝ≥0∞)) ^ n * (r : ℝ≥0∞) ^ n by
            rw [← mul_pow, ← mul_pow]; congr 1; rw [hCk]; simp only [x]; push_cast; ring]
          ring
  refine (ENNReal.tsum_le_tsum hterm).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (Tegf_le_Bq (pξ_lt_one hβ) (Λ ∪ S) F hFp S _) _

lemma term_ofReal (n : ℕ) (r : ℝ≥0) (a : A) :
    ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (r : ℝ≥0∞) ^ n * (‖a‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ((n ! : ℝ)⁻¹ * (r : ℝ) ^ n * ‖a‖) := by
  have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos hf, ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ← coe_nnnorm,
    ENNReal.ofReal_coe_nnreal]

/-- Partial sums in real form: `Σ_{n<N} r^n/n! ‖ad_{H_Λ}^n Q‖ ≤ ‖Q‖ K(r)`. -/
theorem fin_bound (𝔄 : QuasiLocal A) (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 < ξ)
    (Λ : Finset ℤ) (Φ : Finset ℤ → A) (hloc : ∀ X, Φ X ∈ 𝔄.L X) (M : ℝ≥0)
    (hM : ∀ X, ‖Φ X‖₊ ≤ M * (Real.exp (-(ξ * diam X))).toNNReal)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (r : ℝ≥0) (N : ℕ) :
    ∑ n ∈ range N, (n ! : ℝ)⁻¹ * (r : ℝ) ^ n * ‖(ad (hamK k Λ Φ) ^ n) Q‖ ≤
      ‖Q‖ * (KB k ξ M S.card r : ℝ) := by
  have h := (ENNReal.sum_le_tsum (range N)).trans
    (series_bound 𝔄 k hk hξ Λ Φ hloc M hM S hS Q hQ r)
  simp only [term_ofReal] at h
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_coe_nnreal (p := ‖Q‖₊), ← ENNReal.ofReal_coe_nnreal (p := KB k ξ M S.card r),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  rwa [coe_nnnorm] at h'

/-- Volume-independent bound on a single coefficient: `‖ad_{H_Λ}^n Y‖ ≤ n! ‖Y‖ K(1)`. -/
theorem coeff_bound (𝔄 : QuasiLocal A) (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 < ξ)
    (Λ : Finset ℤ) (Φ : Finset ℤ → A) (hloc : ∀ X, Φ X ∈ 𝔄.L X) (M : ℝ≥0)
    (hM : ∀ X, ‖Φ X‖₊ ≤ M * (Real.exp (-(ξ * diam X))).toNNReal)
    (S : Finset ℤ) (hS : S.Nonempty) (Y : A) (hY : Y ∈ 𝔄.L S) (n : ℕ) :
    ‖(ad (hamK k Λ Φ) ^ n) Y‖ ≤ (n ! : ℝ) * (‖Y‖ * (KB k ξ M S.card 1 : ℝ)) := by
  have h := fin_bound 𝔄 k hk hξ Λ Φ hloc M hM S hS Y hY 1 (n + 1)
  have hle := (Finset.single_le_sum (f := fun m => (m ! : ℝ)⁻¹ * ((1 : ℝ≥0) : ℝ) ^ m *
    ‖(ad (hamK k Λ Φ) ^ m) Y‖) (fun _ _ => by positivity)
    (Finset.mem_range.2 (Nat.lt_succ_self n))).trans h
  have hf : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [NNReal.coe_one, one_pow, mul_one] at hle
  rw [inv_mul_le_iff₀ hf] at hle
  exact hle

/-- **Convergence of each coefficient of the commutator series** as `Λ_L ↑ ℤ`. -/
theorem coeff_tendsto (𝔄 : QuasiLocal A) (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 < ξ)
    (Φ : Finset ℤ → A) (hloc : ∀ X, Φ X ∈ 𝔄.L X) (M : ℝ≥0)
    (hM : ∀ X, ‖Φ X‖₊ ≤ M * (Real.exp (-(ξ * diam X))).toNNReal) :
    ∀ (n : ℕ) (S : Finset ℤ), S.Nonempty → ∀ Y ∈ 𝔄.L S,
      ∃ c : A, Tendsto (fun L => (ad (hamK k (Lam L) Φ) ^ n) Y) atTop (𝓝 c) := by
  classical
  intro n
  induction n with
  | zero => intro S _ Y _; exact ⟨Y, by simpa using tendsto_const_nhds⟩
  | succ n ih =>
    intro S hS Y hY
    have hmem : ∀ X, ad (Φ X) Y ∈ 𝔄.L (S ∪ X) := by
      intro X
      rw [ad_apply]
      have h1 : Φ X ∈ 𝔄.L (S ∪ X) := 𝔄.mono Finset.subset_union_right (hloc X)
      have h2 : Y ∈ 𝔄.L (S ∪ X) := 𝔄.mono Finset.subset_union_left hY
      exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h1 h2) (Subalgebra.mul_mem _ h2 h1)
    have hne : ∀ X, (S ∪ X).Nonempty := fun X => hS.mono Finset.subset_union_left
    set f : ℕ → Finset ℤ → A := fun L X =>
      if X ∈ Xs k (Lam L) then (ad (hamK k (Lam L) Φ) ^ n) (ad (Φ X) Y) else 0
    set g : Finset ℤ → A := fun X =>
      if 2 ≤ X.card ∧ X.card ≤ k then Classical.choose (ih (S ∪ X) (hne X) _ (hmem X)) else 0
    have hrw : ∀ L, (ad (hamK k (Lam L) Φ) ^ (n + 1)) Y = ∑' X, f L X := by
      intro L
      have had : ad (hamK k (Lam L) Φ) Y = ∑ X ∈ Xs k (Lam L), ad (Φ X) Y := by
        simp only [ad_apply]
        rw [hamK, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [pow_succ, ContinuousLinearMap.mul_apply, had, map_sum,
        tsum_eq_sum (s := Xs k (Lam L)) (fun X hX => by simp only [f]; rw [if_neg hX])]
      exact Finset.sum_congr rfl fun X hX => by simp only [f]; rw [if_pos hX]
    have hab : ∀ X, Tendsto (fun L => f L X) atTop (𝓝 (g X)) := by
      intro X
      by_cases hX : 2 ≤ X.card ∧ X.card ≤ k
      · have hspec := Classical.choose_spec (ih (S ∪ X) (hne X) _ (hmem X))
        simp only [g, if_pos hX]
        refine hspec.congr' ?_
        filter_upwards [eventually_subset_Lam X] with L hL
        simp only [f]
        rw [if_pos (mem_Xs.2 ⟨hL, hX⟩)]
      · have : ∀ L, f L X = 0 := fun L => by
          simp only [f]; rw [if_neg (fun h => hX (mem_Xs.1 h).2)]
        simp only [g, if_neg hX, this]
        exact tendsto_const_nhds
    -- the domination
    set K1 : ℝ := (Bq (pξ (ξ / (2 * k))) (Ck k ξ * (2 * M * 1)) : ℝ)
    have hK1 : (1 : ℝ) ≤ K1 := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have h : (1 : ℝ≥0) ≤ Bq (pξ (ξ / (2 * (k : ℝ)))) (Ck k ξ * (2 * M * 1)) :=
        one_le_Bfun (pξ_lt_one (by positivity)) _
      rw [← NNReal.coe_one]; exact NNReal.coe_le_coe.2 h
    set bound : Finset ℤ → ℝ := fun X =>
      if (2 ≤ X.card ∧ X.card ≤ k) ∧ ¬ Disjoint X S then
        (n ! : ℝ) * (2 * M * Real.exp (-(ξ * diam X)) * ‖Y‖) * K1 ^ (2 * (S.card + k)) else 0
    have hbound0 : ∀ X, 0 ≤ bound X := fun X => by
      simp only [bound]; split_ifs
      · have : (0 : ℝ) ≤ K1 := by linarith
        positivity
      · exact le_rfl
    have hcomm : ∀ X, ‖ad (Φ X) Y‖ ≤ 2 * M * Real.exp (-(ξ * diam X)) * ‖Y‖ := by
      intro X
      have hΦ : ‖Φ X‖ ≤ M * Real.exp (-(ξ * diam X)) := by
        have := NNReal.coe_le_coe.2 (hM X)
        push_cast at this
        rwa [Real.coe_toNNReal _ (Real.exp_pos _).le] at this
      rw [ad_apply]
      calc ‖Φ X * Y - Y * Φ X‖ ≤ ‖Φ X‖ * ‖Y‖ + ‖Y‖ * ‖Φ X‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (M * Real.exp (-(ξ * diam X))) * ‖Y‖ + ‖Y‖ * (M * Real.exp (-(ξ * diam X))) := by
            gcongr
        _ = _ := by ring
    have h_bound : ∀ L X, ‖f L X‖ ≤ bound X := by
      intro L X
      simp only [f]
      split_ifs with hX
      · obtain ⟨_, hX2, hXk⟩ := mem_Xs.1 hX
        by_cases hd : Disjoint X S
        · have : ad (Φ X) Y = 0 := by
            rw [ad_apply, 𝔄.comm hd _ (hloc X) _ hY, sub_self]
          rw [this, map_zero, norm_zero]; exact hbound0 X
        · simp only [bound, if_pos (⟨⟨hX2, hXk⟩, hd⟩ : (2 ≤ X.card ∧ X.card ≤ k) ∧ ¬ Disjoint X S)]
          have hcb := coeff_bound 𝔄 k hk hξ (Lam L) Φ hloc M hM (S ∪ X) (hne X) _ (hmem X) n
          have hpow : (KB k ξ M (S ∪ X).card 1 : ℝ) ≤ K1 ^ (2 * (S.card + k)) := by
            simp only [KB]; push_cast
            exact pow_le_pow_right₀ hK1 (by
              have := Finset.card_union_le S X; omega)
          refine hcb.trans ?_
          have hf : (0 : ℝ) ≤ (n ! : ℝ) := by positivity
          exact (mul_le_mul_of_nonneg_left (mul_le_mul (hcomm X) hpow (by positivity)
            (by positivity)) hf).trans (le_of_eq (by ring))
      · rw [norm_zero]; exact hbound0 X
    -- summability of the domination
    set C0r : ℝ := Real.exp (2 / (Real.exp (ξ / (2 * (k - 1))) - 1))
    have hCreal : ∀ (Λ : Finset ℤ) (v : ℤ),
        ∑ X ∈ Xs k Λ, (if v ∈ X then Real.exp (-(ξ / 2 * diam X)) else 0) ≤ C0r := by
      intro Λ v
      have h := hC_explicit k hk hξ Λ v
      have e : ∑ X ∈ Xs k Λ, (if v ∈ X then aw ξ X else 0) =
          ENNReal.ofReal (∑ X ∈ Xs k Λ, (if v ∈ X then Real.exp (-(ξ / 2 * diam X)) else 0)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity)]
        refine Finset.sum_congr rfl fun X _ => ?_
        split_ifs <;> simp [aw]
      rw [e] at h
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
    have h_sum : Summable bound := by
      refine summable_of_sum_le (c := (n ! : ℝ) * (2 * M * (S.card * C0r) * ‖Y‖) *
        K1 ^ (2 * (S.card + k))) hbound0 fun u => ?_
      set Λu : Finset ℤ := u.sup id
      have hcore : ∑ X ∈ u, (if (2 ≤ X.card ∧ X.card ≤ k) ∧ ¬ Disjoint X S then
          Real.exp (-(ξ * diam X)) else 0) ≤ S.card * C0r := by
        calc ∑ X ∈ u, (if (2 ≤ X.card ∧ X.card ≤ k) ∧ ¬ Disjoint X S then
              Real.exp (-(ξ * diam X)) else 0)
            ≤ ∑ X ∈ u, ∑ v ∈ S, (if (2 ≤ X.card ∧ X.card ≤ k) ∧ v ∈ X then
                Real.exp (-(ξ / 2 * diam X)) else 0) := by
              refine Finset.sum_le_sum fun X _ => ?_
              split_ifs with h
              · obtain ⟨v, hvX, hvS⟩ := Finset.not_disjoint_iff.1 h.2
                refine le_trans ?_ (Finset.single_le_sum (f := fun v =>
                  if (2 ≤ X.card ∧ X.card ≤ k) ∧ v ∈ X then Real.exp (-(ξ / 2 * diam X)) else 0)
                  (fun _ _ => by split_ifs <;> positivity) hvS)
                rw [if_pos ⟨h.1, hvX⟩]
                refine Real.exp_le_exp.2 ?_
                have : (0 : ℝ) ≤ diam X := Nat.cast_nonneg _
                nlinarith
              · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          _ = ∑ v ∈ S, ∑ X ∈ u, (if (2 ≤ X.card ∧ X.card ≤ k) ∧ v ∈ X then
                Real.exp (-(ξ / 2 * diam X)) else 0) := Finset.sum_comm
          _ ≤ ∑ v ∈ S, C0r := by
              refine Finset.sum_le_sum fun v _ => ?_
              refine le_trans ?_ (hCreal Λu v)
              rw [← Finset.sum_filter, ← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun X hX => ?_)
                (fun _ _ _ => by positivity)
              rw [Finset.mem_filter] at hX ⊢
              obtain ⟨hXu, hadm, hv⟩ := hX
              exact ⟨mem_Xs.2 ⟨fun t ht => Finset.mem_sup.2 ⟨X, hXu, ht⟩, hadm⟩, hv⟩
          _ = S.card * C0r := by rw [Finset.sum_const, nsmul_eq_mul]
      calc ∑ X ∈ u, bound X = (n ! : ℝ) * (2 * M * ‖Y‖) * K1 ^ (2 * (S.card + k)) *
            ∑ X ∈ u, (if (2 ≤ X.card ∧ X.card ≤ k) ∧ ¬ Disjoint X S then
              Real.exp (-(ξ * diam X)) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ => ?_
            simp only [bound]; split_ifs <;> ring
        _ ≤ (n ! : ℝ) * (2 * M * ‖Y‖) * K1 ^ (2 * (S.card + k)) * (S.card * C0r) := by
            have : (0 : ℝ) ≤ K1 := by linarith
            gcongr
        _ = _ := by ring
    refine ⟨∑' X, g X, ?_⟩
    exact (tendsto_tsum_of_dominated_convergence h_sum hab
      (Eventually.of_forall fun L => h_bound L)).congr fun L => (hrw L).symm

/-- **Supporting Theorem K.2 (thermodynamic limit).**  In the setting of Supporting Theorem K.1,
for every `Q ∈ L S` there is a function `τ^∞(Q) : ℂ → A` such that
1. `τ^∞(Q)` is analytic at every `z ∈ ℂ` (it is entire);
2. `τ_z^{[-L,L]}(Q) → τ_z^∞(Q)` as `L → ∞`, uniformly on every disk `|z| ≤ R`;
3. `‖τ_z^∞(Q)‖ ≤ ‖Q‖ 𝓑_{ξ/2k}(x e^{x q_{ξ/2k}})^{2|S|}`, `x = 2MC|z|`. -/
theorem kbody_thermodynamic_limit (𝔄 : QuasiLocal A) (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 < ξ)
    (Φ : Finset ℤ → A) (hloc : ∀ X, Φ X ∈ 𝔄.L X) (M : ℝ≥0)
    (hM : ∀ X, ‖Φ X‖₊ ≤ M * (Real.exp (-(ξ * diam X))).toNNReal)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) :
    ∃ τinf : ℂ → A,
      (∀ z, AnalyticAt ℂ τinf z) ∧
      (∀ R : ℝ≥0, TendstoUniformlyOn (fun L z => tau (hamK k (Lam L) Φ) z Q) τinf atTop
        (Metric.closedBall 0 R)) ∧
      (∀ z, ‖τinf z‖ ≤ ‖Q‖ * (KB k ξ M S.card ‖z‖₊ : ℝ)) := by
  classical
  have hconv := coeff_tendsto 𝔄 k hk hξ Φ hloc M hM
  set c : ℕ → A := fun n => Classical.choose (hconv n S hS Q hQ)
  have hc : ∀ n, Tendsto (fun L => (ad (hamK k (Lam L) Φ) ^ n) Q) atTop (𝓝 (c n)) :=
    fun n => Classical.choose_spec (hconv n S hS Q hQ)
  set K : ℝ≥0 → ℝ := fun r => ‖Q‖ * (KB k ξ M S.card r : ℝ)
  -- partial sums of the limit coefficients
  have hfinc : ∀ (r : ℝ≥0) (N : ℕ), ∑ n ∈ range N, (n ! : ℝ)⁻¹ * (r : ℝ) ^ n * ‖c n‖ ≤ K r := by
    intro r N
    have ht : Tendsto (fun L => ∑ n ∈ range N, (n ! : ℝ)⁻¹ * (r : ℝ) ^ n *
        ‖(ad (hamK k (Lam L) Φ) ^ n) Q‖) atTop
        (𝓝 (∑ n ∈ range N, (n ! : ℝ)⁻¹ * (r : ℝ) ^ n * ‖c n‖)) :=
      tendsto_finsetSum _ fun n _ => ((hc n).norm).const_mul _
    exact le_of_tendsto' ht fun L => fin_bound 𝔄 k hk hξ (Lam L) Φ hloc M hM S hS Q hQ r N
  -- single-term bounds, uniform in the volume
  have hsingle : ∀ (r : ℝ≥0) (n : ℕ) (L : ℕ),
      (n ! : ℝ)⁻¹ * (r : ℝ) ^ n * ‖(ad (hamK k (Lam L) Φ) ^ n) Q‖ ≤ K r := by
    intro r n L
    exact (Finset.single_le_sum (f := fun m => (m ! : ℝ)⁻¹ * (r : ℝ) ^ m *
      ‖(ad (hamK k (Lam L) Φ) ^ m) Q‖) (fun _ _ => by positivity)
      (Finset.mem_range.2 (Nat.lt_succ_self n))).trans
        (fin_bound 𝔄 k hk hξ (Lam L) Φ hloc M hM S hS Q hQ r (n + 1))
  have hsinglec : ∀ (r : ℝ≥0) (n : ℕ), (n ! : ℝ)⁻¹ * (r : ℝ) ^ n * ‖c n‖ ≤ K r := by
    intro r n
    exact (Finset.single_le_sum (f := fun m => (m ! : ℝ)⁻¹ * (r : ℝ) ^ m * ‖c m‖)
      (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self n))).trans (hfinc r (n + 1))
  -- halving: `r^n/n! ‖a‖ = 2^{-n} (2r)^n/n! ‖a‖`
  have hhalf : ∀ (r : ℝ≥0) (n : ℕ) (a : ℝ), 0 ≤ a →
      (n ! : ℝ)⁻¹ * (r : ℝ) ^ n * a = (1 / 2 : ℝ) ^ n * ((n ! : ℝ)⁻¹ * ((2 * r : ℝ≥0) : ℝ) ^ n * a) := by
    intro r n a _
    have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
    push_cast; rw [mul_pow]
    linear_combination (-((n ! : ℝ)⁻¹ * (r : ℝ) ^ n * a)) * h2
  have hgeo : ∀ C : ℝ, Summable fun n : ℕ => (1 / 2 : ℝ) ^ n * C := fun C =>
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C
  have hsumc : ∀ r : ℝ≥0, Summable fun n => (n ! : ℝ)⁻¹ * (r : ℝ) ^ n * ‖c n‖ := by
    intro r
    refine (hgeo (K (2 * r))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    rw [hhalf r n _ (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hsinglec (2 * r) n) (by positivity)
  -- the limit function
  set τinf : ℂ → A := fun z => ∑' n, ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • c n
  have hnormterm : ∀ (z : ℂ) (n : ℕ) (a : A),
      ‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • a‖ = (n ! : ℝ)⁻¹ * ‖z‖ ^ n * ‖a‖ := by
    intro z n a
    rw [norm_smul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, norm_inv,
      Complex.norm_natCast]
  have hsumτ : ∀ z : ℂ, Summable fun n => ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • c n := by
    intro z
    refine Summable.of_norm_bounded (hsumc ‖z‖₊) fun n => ?_
    rw [hnormterm]; rfl
  refine ⟨τinf, ?_, ?_, ?_⟩
  · -- entire: it is the sum of a power series of infinite radius
    set p : FormalMultilinearSeries ℂ ℂ A := fun n =>
      ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (((n ! : ℂ)⁻¹ * Complex.I ^ n) • c n)
    have hpn : ∀ n, ‖p n‖ = (n ! : ℝ)⁻¹ * ‖c n‖ := by
      intro n
      simp only [p]
      rw [ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_mul, norm_pow, Complex.norm_I,
        one_pow, mul_one, norm_inv, Complex.norm_natCast]
    have hrad : p.radius = ⊤ := by
      refine p.radius_eq_top_of_summable_norm fun r => ?_
      refine (hsumc r).congr fun n => ?_
      rw [hpn]; ring
    have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
    rw [hrad] at hps
    have hsum_eq : p.sum = τinf := by
      funext z
      simp only [FormalMultilinearSeries.sum, p, τinf, ContinuousMultilinearMap.mkPiRing_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine tsum_congr fun n => ?_
      rw [smul_smul, mul_pow]; congr 1; ring
    intro z
    rw [← hsum_eq]
    exact hps.analyticAt_of_mem (by simp [Metric.eball])
  · -- uniform convergence on disks
    intro R
    set u : ℕ → ℝ := fun L => ∑' n, (n ! : ℝ)⁻¹ * (R : ℝ) ^ n *
      ‖(ad (hamK k (Lam L) Φ) ^ n) Q - c n‖
    have hdom : ∀ L n, (n ! : ℝ)⁻¹ * (R : ℝ) ^ n * ‖(ad (hamK k (Lam L) Φ) ^ n) Q - c n‖ ≤
        (1 / 2 : ℝ) ^ n * (2 * K (2 * R)) := by
      intro L n
      rw [hhalf R n _ (norm_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (n ! : ℝ)⁻¹ * ((2 * R : ℝ≥0) : ℝ) ^ n * ‖(ad (hamK k (Lam L) Φ) ^ n) Q - c n‖
          ≤ (n ! : ℝ)⁻¹ * ((2 * R : ℝ≥0) : ℝ) ^ n * (‖(ad (hamK k (Lam L) Φ) ^ n) Q‖ + ‖c n‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ K (2 * R) + K (2 * R) := by
            rw [mul_add]; exact add_le_add (hsingle _ n L) (hsinglec _ n)
        _ = 2 * K (2 * R) := by ring
    have hsumL : ∀ L, Summable fun n => (n ! : ℝ)⁻¹ * (R : ℝ) ^ n *
        ‖(ad (hamK k (Lam L) Φ) ^ n) Q - c n‖ :=
      fun L => (hgeo _).of_nonneg_of_le (fun _ => by positivity) (hdom L)
    have hu : Tendsto u atTop (𝓝 0) := by
      have := tendsto_tsum_of_dominated_convergence (f := fun L n => (n ! : ℝ)⁻¹ * (R : ℝ) ^ n *
          ‖(ad (hamK k (Lam L) Φ) ^ n) Q - c n‖) (g := fun _ => (0 : ℝ)) (hgeo (2 * K (2 * R)))
        (fun n => by
          have h1 := ((hc n).sub_const (c n)).norm
          simp only [sub_self, norm_zero] at h1
          simpa using h1.const_mul ((n ! : ℝ)⁻¹ * (R : ℝ) ^ n))
        (Eventually.of_forall fun L n => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hdom L n)
      simp only [tsum_zero] at this
      exact this
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hu.eventually (gt_mem_nhds hε)] with L hL z hz
    have hzR : ‖z‖ ≤ R := by simpa using hz
    rw [dist_eq_norm]
    have hτL := (tau_hasSum (hamK k (Lam L) Φ) z Q).tsum_eq
    rw [← hτL, ← (hsumτ z).tsum_sub (tau_hasSum (hamK k (Lam L) Φ) z Q).summable]
    have hterm : ∀ n, ‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • c n -
        ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • (ad (hamK k (Lam L) Φ) ^ n) Q‖ ≤
        (n ! : ℝ)⁻¹ * (R : ℝ) ^ n * ‖(ad (hamK k (Lam L) Φ) ^ n) Q - c n‖ := by
      intro n
      rw [← smul_sub, hnormterm, norm_sub_rev]
      gcongr
    calc ‖∑' n, (((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • c n -
          ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • (ad (hamK k (Lam L) Φ) ^ n) Q)‖
        ≤ ∑' n, ‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • c n -
          ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • (ad (hamK k (Lam L) Φ) ^ n) Q‖ :=
          norm_tsum_le_tsum_norm ((hsumL L).of_nonneg_of_le (fun _ => norm_nonneg _) hterm)
      _ ≤ u L := Summable.tsum_le_tsum hterm
            ((hsumL L).of_nonneg_of_le (fun _ => norm_nonneg _) hterm) (hsumL L)
      _ < ε := hL
  · -- the bound
    intro z
    refine (norm_tsum_le_tsum_norm ((hsumc ‖z‖₊).congr fun n => (hnormterm z n (c n)).symm)).trans ?_
    simp only [hnormterm]
    exact Real.tsum_le_of_sum_range_le (fun _ => by positivity) (hfinc ‖z‖₊)

end

end KBody
