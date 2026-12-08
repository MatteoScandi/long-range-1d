import LiebRobinson.Main

/-!
# Corollaries: the Nachtergaele–Sims form, and (B4) in one dimension

The general bound carries the surface factor `∑_{x ∈ X} e^{-μ d(x,Y)}`.
* Bounding it by `|X| e^{-μ d(X,Y)}` gives the Nachtergaele–Sims form.
* On `ℤ`, with `X = [a, b]` an interval disjoint from `Y`, it is at most
  `2/(1 - e^{-μ}) · e^{-μ d(X,Y)}`. Absorbing the constant into the velocity gives exactly (B4):
  `‖[A, τ_t B]‖ ≤ ‖A‖‖B‖ min{2, (e^{v|t|} - 1) e^{-μ d(X,Y)}}`, `v = 8K/(1 - e^{-μ})`.
-/

open NormedSpace Complex Metric Finset
open scoped Classical

noncomputable section

namespace LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄] {ι : Type*} [Fintype ι]

/-- Nachtergaele–Sims form: prefactor `|X|`, decay `e^{-μ d(X,Y)}`. -/
theorem lieb_robinson_card {V : Type*} [PseudoMetricSpace V] (loc : Set V → Set 𝔄)
    (hloc : ∀ (P Q : Set V) (a b : 𝔄), a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b)
    (Φ : ι → 𝔄) (S : ι → Finset V) (hsa : ∀ i, IsSelfAdjoint (Φ i))
    (hne : ∀ i, (S i).Nonempty) (hΦ : ∀ i, Φ i ∈ loc (S i))
    (μ K : ℝ) (hμ : 0 ≤ μ) (hK0 : 0 ≤ K)
    (hK : ∀ x : V, ∑ j ∈ univ.filter (fun j => x ∈ S j),
      ‖Φ j‖ * (S j).card * Real.exp (μ * diam (S j : Set V)) ≤ K)
    (A B : 𝔄) (X Y : Finset V) (hX : X.Nonempty) (hA : A ∈ loc X) (hB : B ∈ loc Y)
    (hXY : Disjoint X Y) (t : ℝ) :
    ‖comm A (τ (∑ i, Φ i) t B)‖ ≤
      2 * ‖A‖ * ‖B‖ * X.card * (Real.exp (2 * K * |t|) - 1) *
        Real.exp (-(μ * dist' X hX Y)) := by
  have h := lieb_robinson loc hloc Φ S hsa hne hΦ μ K hμ hK0 hK A B X Y hA hB hXY t
  have hsum : ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V))) ≤
      X.card * Real.exp (-(μ * dist' X hX Y)) := by
    calc ∑ x ∈ X, Real.exp (-(μ * infDist x (Y : Set V)))
        ≤ ∑ _x ∈ X, Real.exp (-(μ * dist' X hX Y)) := by
          apply Finset.sum_le_sum; intro x hx
          apply Real.exp_le_exp.mpr
          have := dist'_le hX Y hx
          nlinarith
      _ = X.card * Real.exp (-(μ * dist' X hX Y)) := by simp
  have hpos : 0 ≤ 2 * ‖A‖ * ‖B‖ * (Real.exp (2 * K * |t|) - 1) := by
    have : 0 ≤ Real.exp (2 * K * |t|) - 1 := by
      have : 1 ≤ Real.exp (2 * K * |t|) := Real.one_le_exp (by positivity)
      linarith
    positivity
  calc _ ≤ _ := h
    _ ≤ 2 * ‖A‖ * ‖B‖ * (Real.exp (2 * K * |t|) - 1) *
          (X.card * Real.exp (-(μ * dist' X hX Y))) := mul_le_mul_of_nonneg_left hsum hpos
    _ = _ := by ring

/-- A geometric-series bound: if `g` is injective on `s` then `∑_{x∈s} r^{g x} ≤ (1-r)⁻¹`. -/
lemma sum_pow_inj_le {α : Type*} (s : Finset α) (g : α → ℕ) (hg : Set.InjOn g s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ x ∈ s, r ^ g x ≤ (1 - r)⁻¹ := by
  rw [← Finset.sum_image (f := fun k => r ^ k) hg, ← tsum_geometric_of_lt_one hr0 hr1]
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun k _ => pow_nonneg hr0 k)

lemma exp_neg_mul_int (μ : ℝ) (m : ℤ) (hm : 0 ≤ m) :
    Real.exp (-(μ * (m : ℝ))) = Real.exp (-μ) ^ m.toNat := by
  rw [← Real.exp_nat_mul]
  congr 1
  have : ((m.toNat : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm
  push_cast at this
  rw [this]; ring

/-- The surface factor of an interval: for `X = [a, b]` disjoint from `Y`,
`∑_{x ∈ X} e^{-μ d(x,Y)} ≤ 2/(1 - e^{-μ}) · e^{-μ d(X,Y)}`. -/
lemma surface_interval (μ : ℝ) (hμ : 0 < μ) (a b : ℤ) (hab : a ≤ b) (Y : Finset ℤ)
    (hY : Y.Nonempty) (hXY : Disjoint (Icc a b) Y) :
    ∑ x ∈ Icc a b, Real.exp (-(μ * infDist x (Y : Set ℤ))) ≤
      2 * (1 - Real.exp (-μ))⁻¹ * Real.exp (-(μ * dist' (Icc a b) (nonempty_Icc.mpr hab) Y)) := by
  set D := dist' (Icc a b) (nonempty_Icc.mpr hab) Y
  set r := Real.exp (-μ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    simp only [r]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have haX : a ∈ Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
  have hbX : b ∈ Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
  -- lower bound on the distance
  have hlow : ∀ x ∈ Icc a b,
      D + min ((x : ℝ) - a) ((b : ℝ) - x) ≤ infDist x (Y : Set ℤ) := by
    intro x hx
    obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
    rw [le_infDist (by exact_mod_cast hY)]
    intro y hy
    have hyY : y ∈ Y := by exact_mod_cast hy
    have hy' : y ∉ Icc a b := fun h => Finset.disjoint_left.mp hXY h hyY
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hy'
    rw [Int.dist_eq]
    rcases hy' with hya | hyb
    · have hDa : D ≤ dist a y := (dist'_le _ Y haX).trans (infDist_le_dist_of_mem hy)
      rw [Int.dist_eq] at hDa
      have h1 : ((a : ℝ) - y) = |(a : ℝ) - y| := by
        rw [abs_of_nonneg]; have : (y : ℝ) < a := by exact_mod_cast hya
        linarith
      have h2 : ((x : ℝ) - y) = |(x : ℝ) - y| := by
        rw [abs_of_nonneg]; have : (y : ℝ) < a := by exact_mod_cast hya
        have : (a : ℝ) ≤ x := by exact_mod_cast hax
        linarith
      have := min_le_left ((x : ℝ) - a) ((b : ℝ) - x)
      linarith
    · have hDb : D ≤ dist b y := (dist'_le _ Y hbX).trans (infDist_le_dist_of_mem hy)
      rw [Int.dist_eq] at hDb
      have h1 : ((y : ℝ) - b) = |(b : ℝ) - y| := by
        rw [abs_sub_comm, abs_of_nonneg]; have : (b : ℝ) < y := by exact_mod_cast hyb
        linarith
      have h2 : ((y : ℝ) - x) = |(x : ℝ) - y| := by
        rw [abs_sub_comm, abs_of_nonneg]; have : (b : ℝ) < y := by exact_mod_cast hyb
        have : (x : ℝ) ≤ b := by exact_mod_cast hxb
        linarith
      have := min_le_right ((x : ℝ) - a) ((b : ℝ) - x)
      linarith
  have hpt : ∀ x ∈ Icc a b, Real.exp (-(μ * infDist x (Y : Set ℤ))) ≤
      Real.exp (-(μ * D)) * (r ^ (x - a).toNat + r ^ (b - x).toNat) := by
    intro x hx
    obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
    have e1 := exp_neg_mul_int μ (x - a) (by omega)
    have e2 := exp_neg_mul_int μ (b - x) (by omega)
    push_cast at e1 e2
    rw [← e1, ← e2]
    have hl := hlow x hx
    rcases le_total ((x : ℝ) - a) ((b : ℝ) - x) with hm | hm
    · rw [min_eq_left hm] at hl
      calc Real.exp (-(μ * infDist x (Y : Set ℤ))) ≤ Real.exp (-(μ * D) + -(μ * ((x : ℝ) - a))) := by
            apply Real.exp_le_exp.mpr; nlinarith
        _ = Real.exp (-(μ * D)) * Real.exp (-(μ * ((x : ℝ) - a))) := Real.exp_add _ _
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [min_eq_right hm] at hl
      calc Real.exp (-(μ * infDist x (Y : Set ℤ))) ≤ Real.exp (-(μ * D) + -(μ * ((b : ℝ) - x))) := by
            apply Real.exp_le_exp.mpr; nlinarith
        _ = Real.exp (-(μ * D)) * Real.exp (-(μ * ((b : ℝ) - x))) := Real.exp_add _ _
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have g1 : ∑ x ∈ Icc a b, r ^ (x - a).toNat ≤ (1 - r)⁻¹ :=
    sum_pow_inj_le _ _ (fun x hx y hy hxy => by
      have := (Finset.mem_Icc.mp hx).1; have := (Finset.mem_Icc.mp hy).1
      omega) hr0 hr1
  have g2 : ∑ x ∈ Icc a b, r ^ (b - x).toNat ≤ (1 - r)⁻¹ :=
    sum_pow_inj_le _ _ (fun x hx y hy hxy => by
      have := (Finset.mem_Icc.mp hx).2; have := (Finset.mem_Icc.mp hy).2
      omega) hr0 hr1
  calc ∑ x ∈ Icc a b, Real.exp (-(μ * infDist x (Y : Set ℤ)))
      ≤ ∑ x ∈ Icc a b, Real.exp (-(μ * D)) * (r ^ (x - a).toNat + r ^ (b - x).toNat) :=
        Finset.sum_le_sum hpt
    _ = Real.exp (-(μ * D)) * (∑ x ∈ Icc a b, r ^ (x - a).toNat +
          ∑ x ∈ Icc a b, r ^ (b - x).toNat) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ Real.exp (-(μ * D)) * ((1 - r)⁻¹ + (1 - r)⁻¹) := by gcongr
    _ = _ := by ring

/-- `c (e^s - 1) ≤ e^{cs} - 1` for `c ≥ 1`, `s ≥ 0` (Bernoulli). -/
lemma mul_exp_sub_one_le {c : ℝ} (s : ℝ) (hc : 1 ≤ c) :
    c * (Real.exp s - 1) ≤ Real.exp (c * s) - 1 := by
  have h1 : -1 ≤ Real.exp s - 1 := by linarith [Real.exp_pos s]
  have := one_add_mul_self_le_rpow_one_add h1 hc
  rw [add_sub_cancel, ← Real.exp_mul, mul_comm s c] at this
  linarith

/-- **(B4) in one dimension.** Sites `ℤ`; `A` supported on an interval `[a, b]`; `B` supported
on `Y` with `Y ∩ [a, b] = ∅`. For every `t`,
`‖[A, τ_t(B)]‖ ≤ ‖A‖‖B‖ min{2, (e^{v|t|} - 1) e^{-μ d(A,B)}}`, where `v = 8K / (1 - e^{-μ})` and
`d(A,B) = d([a,b], Y)`. The constants depend only on `μ` and `K`; they do not depend on `A`,
`B`, the supports, or the finite volume. -/
theorem lieb_robinson_1D (loc : Set ℤ → Set 𝔄)
    (hloc : ∀ (P Q : Set ℤ) (a b : 𝔄), a ∈ loc P → b ∈ loc Q → Disjoint P Q → Commute a b)
    (Φ : ι → 𝔄) (S : ι → Finset ℤ) (hsa : ∀ i, IsSelfAdjoint (Φ i))
    (hne : ∀ i, (S i).Nonempty) (hΦ : ∀ i, Φ i ∈ loc (S i))
    (μ K : ℝ) (hμ : 0 < μ)
    (hK : ∀ x : ℤ, ∑ j ∈ univ.filter (fun j => x ∈ S j),
      ‖Φ j‖ * (S j).card * Real.exp (μ * diam (S j : Set ℤ)) ≤ K)
    (A B : 𝔄) (a b : ℤ) (hab : a ≤ b) (Y : Finset ℤ) (hY : Y.Nonempty)
    (hA : A ∈ loc (Icc a b)) (hB : B ∈ loc Y) (hXY : Disjoint (Icc a b) Y) (t : ℝ) :
    ‖comm A (τ (∑ i, Φ i) t B)‖ ≤ ‖A‖ * ‖B‖ *
      min 2 ((Real.exp (8 * K / (1 - Real.exp (-μ)) * |t|) - 1) *
        Real.exp (-(μ * dist' (Icc a b) (nonempty_Icc.mpr hab) Y))) := by
  have hK0 : 0 ≤ K := le_trans (Finset.sum_nonneg (fun j _ => by positivity)) (hK a)
  set r := Real.exp (-μ)
  have hr1 : r < 1 := by simp only [r]; exact Real.exp_lt_one_iff.mpr (by linarith)
  set C := 2 * (1 - r)⁻¹
  have hC : 1 ≤ 2 * C := by
    have h1 : 1 ≤ (1 - r)⁻¹ := by
      rw [one_le_inv₀ (by linarith)]; linarith [Real.exp_pos (-μ)]
    simp only [C]; linarith
  set D := dist' (Icc a b) (nonempty_Icc.mpr hab) Y
  have hHsa : IsSelfAdjoint (∑ i, Φ i) := isSelfAdjoint_sum _ (fun j _ => hsa j)
  have hgen := lieb_robinson loc hloc Φ S hsa hne hΦ μ K hμ.le hK0
    (fun x => by convert hK x) A B (Icc a b) Y
    (by simpa using hA) hB hXY t
  have hsurf := surface_interval μ hμ a b hab Y hY hXY
  have hs : 0 ≤ 2 * K * |t| := by positivity
  have he : 0 ≤ Real.exp (2 * K * |t|) - 1 := by linarith [Real.one_le_exp hs]
  have hbern := mul_exp_sub_one_le (2 * K * |t|) hC
  have hv : 8 * K / (1 - r) * |t| = 2 * C * (2 * K * |t|) := by
    simp only [C]; field_simp; ring
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have := norm_comm_τ_le_two hHsa t A B
    linarith
  · calc ‖comm A (τ (∑ i, Φ i) t B)‖
        ≤ 2 * ‖A‖ * ‖B‖ * (Real.exp (2 * K * |t|) - 1) *
            ∑ x ∈ Icc a b, Real.exp (-(μ * infDist x (Y : Set ℤ))) := hgen
      _ ≤ 2 * ‖A‖ * ‖B‖ * (Real.exp (2 * K * |t|) - 1) * (C * Real.exp (-(μ * D))) := by
          gcongr
      _ = ‖A‖ * ‖B‖ * ((2 * C) * (Real.exp (2 * K * |t|) - 1)) * Real.exp (-(μ * D)) := by
          ring
      _ ≤ ‖A‖ * ‖B‖ * (Real.exp (2 * C * (2 * K * |t|)) - 1) * Real.exp (-(μ * D)) := by
          gcongr
      _ = _ := by rw [← hv]; ring

end LiebRobinson
