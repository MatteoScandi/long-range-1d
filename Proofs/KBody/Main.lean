import Thm1.Paper
import Thm2.Upper

/-!
# Supporting Theorem K.1: `k`-body exponentially decaying interactions (App. `kBodiesExp`)

Setting: the quasi-local algebra of `Thm1`, interactions `Φ(X) ∈ L X` for finite `X ⊂ Λ` with
`2 ≤ |X| ≤ k`, `‖Φ(X)‖ ≤ M e^{-ξ diam X}`, and `H_Λ = Σ_X Φ(X)`.

* `adK_pow_le`: `‖ad_H^n Q‖ ≤ ‖Q‖ (2M)^n T^{(k)}_n(S)` (the `k`-body cluster weights).
* `pot_step`: the potential estimate (`eq:A4`) + triangle inequality, i.e.
  `D(S ∪ X, S̃ ∪ {x̃,ỹ}) + |x̃ - ỹ| ≤ D(S, S̃) + k · diam X`.
* `Tk_le`: domination of the `k`-body weights by the two-body weights at rate `ξ/(2k)`:
  `T^{(k)}_n(S) ≤ C^n T_n(S)` (the map `t ↦ t̃` of the notes, done as a dynamic programme with
  the potential `D` carried along).
* `hC_explicit`: `C = 2 exp(2/(e^{ξ/(2(k-1))} - 1))` works.
* `kbody_tau`: `‖τ_z(Q)‖ ≤ ‖Q‖ 𝓑_{ξ/2k}(2MC|z| e^{2MC|z| q_{ξ/2k}})^{2|supp Q|}`, uniformly in `Λ`.
-/

open scoped ENNReal NNReal BigOperators Nat
open Finset

namespace KBody

open Thm1 Thm2

noncomputable section

/-! ### Geometry: diameter, distance to a set, the potential `D` -/

/-- `diam X = max_{x,y ∈ X} |x - y|`. -/
def diam (X : Finset ℤ) : ℕ := X.sup fun x => X.sup fun y => (x - y).natAbs

lemma le_diam {X : Finset ℤ} {x y : ℤ} (hx : x ∈ X) (hy : y ∈ X) : (x - y).natAbs ≤ diam X :=
  (Finset.le_sup (f := fun y => (x - y).natAbs) hy).trans
    (Finset.le_sup (f := fun x => X.sup fun y => (x - y).natAbs) hx)

/-- `dist(x, T)` (zero for empty `T`). -/
def dist (x : ℤ) (T : Finset ℤ) : ℕ :=
  if h : T.Nonempty then (T.image fun t => (x - t).natAbs).min' (h.image _) else 0

lemma dist_le {x t : ℤ} {T : Finset ℤ} (ht : t ∈ T) : dist x T ≤ (x - t).natAbs := by
  unfold dist; rw [dif_pos ⟨t, ht⟩]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ht)

lemma exists_near (x : ℤ) {T : Finset ℤ} (h : T.Nonempty) :
    ∃ t ∈ T, dist x T = (x - t).natAbs := by
  unfold dist; rw [dif_pos h]
  obtain ⟨t, ht, he⟩ := Finset.mem_image.1 (Finset.min'_mem _ (h.image (fun t => (x - t).natAbs)))
  exact ⟨t, ht, he.symm⟩

lemma dist_mono {x : ℤ} {T T' : Finset ℤ} (h : T.Nonempty) (hT : T ⊆ T') :
    dist x T' ≤ dist x T := by
  obtain ⟨t, ht, he⟩ := exists_near x h
  rw [he]; exact dist_le (hT ht)

/-- The potential `D(S, S̃) = Σ_{x ∈ S} dist(x, S̃)`. -/
def Dpot (S T : Finset ℤ) : ℕ := ∑ x ∈ S, dist x T

lemma Dpot_self (S : Finset ℤ) : Dpot S S = 0 :=
  Finset.sum_eq_zero fun x hx => Nat.le_zero.1 ((dist_le hx).trans (by simp))

/-- **Eq. (`A4`) + the triangle inequality, summed as in (`A7`)**: one step of the `k`-body
process with anchor `a ∈ X ∩ S`, nearest point `x̃ = u ∈ S̃` and `ỹ = y ∈ X`. -/
lemma pot_step {k : ℕ} {S T X : Finset ℤ} (hTS : T ⊆ S) (hT : T.Nonempty) (hXk : X.card ≤ k)
    {a u y : ℤ} (ha : a ∈ X) (haS : a ∈ S) (hu : u ∈ T) (hau : dist a T = (a - u).natAbs)
    (hy : y ∈ X) :
    Dpot (S ∪ X) (T ∪ {u, y}) + (y - u).natAbs ≤ Dpot S T + k * diam X := by
  classical
  set T' := T ∪ {u, y}
  have hTT' : T ⊆ T' := Finset.subset_union_left
  have hyT' : y ∈ T' := by simp [T']
  have hsplit : Dpot (S ∪ X) T' = Dpot S T' + ∑ x ∈ X \ S, dist x T' := by
    unfold Dpot
    rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
  have hS : Dpot S T' + (a - u).natAbs ≤ Dpot S T + (a - y).natAbs := by
    unfold Dpot
    rw [← Finset.add_sum_erase S (fun x => dist x T') haS,
      ← Finset.add_sum_erase S (fun x => dist x T) haS]
    have h1 : ∑ x ∈ S.erase a, dist x T' ≤ ∑ x ∈ S.erase a, dist x T :=
      Finset.sum_le_sum fun x _ => dist_mono hT hTT'
    have h2 : dist a T' ≤ (a - y).natAbs := dist_le hyT'
    rw [hau]; linarith
  have hX : (a - y).natAbs + ∑ x ∈ X \ S, dist x T' ≤ (k - 1) * diam X := by
    have hsub : insert a (X \ S) ⊆ X := Finset.insert_subset ha Finset.sdiff_subset
    have hna : a ∉ X \ S := fun h => (Finset.mem_sdiff.1 h).2 haS
    calc (a - y).natAbs + ∑ x ∈ X \ S, dist x T'
        ≤ (a - y).natAbs + ∑ x ∈ X \ S, (x - y).natAbs := by
          gcongr with x hx; exact dist_le hyT'
      _ = ∑ x ∈ insert a (X \ S), (x - y).natAbs := (Finset.sum_insert (f := fun x => (x - y).natAbs) hna).symm
      _ ≤ ∑ x ∈ X, (x - y).natAbs := Finset.sum_le_sum_of_subset hsub
      _ = ∑ x ∈ X.erase y, (x - y).natAbs := by
          rw [← Finset.add_sum_erase X (fun x => (x - y).natAbs) hy]; simp
      _ ≤ (X.erase y).card * diam X := by
          rw [← smul_eq_mul]
          exact Finset.sum_le_card_nsmul _ _ _ fun x hx => le_diam (Finset.mem_of_mem_erase hx) hy
      _ ≤ (k - 1) * diam X := by
          gcongr; rw [Finset.card_erase_of_mem hy]; omega
  have htri : (y - u).natAbs ≤ (a - u).natAbs + diam X := by
    have := le_diam hy ha
    omega
  have hk : 1 ≤ k := by have := Finset.card_pos.2 ⟨a, ha⟩; omega
  have hkd : (k - 1) * diam X + diam X = k * diam X := by
    rw [← Nat.succ_mul]; congr 1; omega
  rw [hsplit]
  linarith

/-! ### The `k`-body cluster weights -/

/-- Admissible supports: `X ⊆ Λ`, `2 ≤ |X| ≤ k`. -/
def Xs (k : ℕ) (Λ : Finset ℤ) : Finset (Finset ℤ) :=
  Λ.powerset.filter fun X => 2 ≤ X.card ∧ X.card ≤ k

lemma mem_Xs {k : ℕ} {Λ X : Finset ℤ} :
    X ∈ Xs k Λ ↔ X ⊆ Λ ∧ 2 ≤ X.card ∧ X.card ≤ k := by
  simp [Xs]

/-- `T^{(k)}_n(S)`: weighted sum of `n`-step trajectories; each step picks an admissible `X`
meeting the active set (weight `w X`) and adds `X` to it. -/
def Tk (k : ℕ) (Λ : Finset ℤ) (w : Finset ℤ → ℝ≥0∞) : ℕ → Finset ℤ → ℝ≥0∞
  | 0, _ => 1
  | n + 1, S => ∑ X ∈ Xs k Λ, if Disjoint X S then 0 else w X * Tk k Λ w n (S ∪ X)

lemma Tk_succ (k : ℕ) (Λ : Finset ℤ) (w : Finset ℤ → ℝ≥0∞) (n : ℕ) (S : Finset ℤ) :
    Tk k Λ w (n + 1) S =
      ∑ X ∈ Xs k Λ, if Disjoint X S then 0 else w X * Tk k Λ w n (S ∪ X) := rfl

/-- `w(X) = e^{-ξ diam X}`. -/
def w0 (ξ : ℝ) (X : Finset ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ * diam X)))

/-- `e^{-(ξ/2) diam X}`. -/
def aw (ξ : ℝ) (X : Finset ℤ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ξ / 2 * diam X)))

/-- The two-body profile `e^{-β r}`. -/
def Fb (β : ℝ) (r : ℕ) : ℝ≥0 := (Real.exp (-(β * r))).toNNReal

/-- `E(D) = e^{β D}`. -/
def E (β : ℝ) (D : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (β * D))

lemma weight_le {ξ : ℝ} (hξ : 0 ≤ ξ) {k : ℕ} (hk : 0 < k) {d D D' r : ℕ}
    (h : D' + r ≤ D + k * d) :
    ENNReal.ofReal (Real.exp (-(ξ * d))) * E (ξ / (2 * k)) D' ≤
      E (ξ / (2 * k)) D * (ENNReal.ofReal (Real.exp (-(ξ / 2 * d))) * (Fb (ξ / (2 * k)) r : ℝ≥0∞)) := by
  set β := ξ / (2 * k)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hβ : 0 ≤ β := by positivity
  have hβk : β * k = ξ / 2 := by simp only [β]; field_simp
  have hFb : ((Fb β r : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-(β * r))) := rfl
  unfold E
  rw [hFb, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have hc : (D' : ℝ) + r ≤ D + k * d := by exact_mod_cast h
  have h2 := mul_le_mul_of_nonneg_left hc hβ
  have e : β * ((k : ℝ) * d) = ξ / 2 * d := by rw [← mul_assoc, hβk]
  rw [mul_add, mul_add, e] at h2
  linarith

/-- **Domination (the map `t ↦ t̃` of the notes).**  For `S̃ ⊆ S ⊆ Λ'`, `S̃ ≠ ∅`:
`T^{(k)}_n(S) ≤ (2C₀)^n e^{β D(S,S̃)} T_n^{Λ'}(S̃)`, `β = ξ/(2k)`, where `T` is the two-body
cluster weight for the profile `e^{-βr}` and `C₀ ≥ Σ_{X ∋ v} e^{-(ξ/2) diam X}` for all `v`. -/
theorem Tk_le (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 ≤ ξ) (Λ Λ' : Finset ℤ) (hΛ : Λ ⊆ Λ')
    (C₀ : ℝ≥0∞) (hC : ∀ v, ∑ X ∈ Xs k Λ, (if v ∈ X then aw ξ X else 0) ≤ C₀) :
    ∀ (n : ℕ) (S U : Finset ℤ), U ⊆ S → S ⊆ Λ' → U.Nonempty →
      Tk k Λ (w0 ξ) n S ≤ (2 * C₀) ^ n * E (ξ / (2 * k)) (Dpot S U) *
        Thm1.T Λ' (fun r => (Fb (ξ / (2 * k)) r : ℝ≥0∞)) n U := by
  classical
  set β := ξ / (2 * k)
  set F : ℕ → ℝ≥0∞ := fun r => (Fb β r : ℝ≥0∞)
  have hk0 : 0 < k := by omega
  intro n
  induction n with
  | zero =>
    intro S U _ _ _
    simp only [Tk, Thm1.T_zero, pow_zero, one_mul, mul_one]
    unfold E
    exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  | succ n ih =>
    intro S U hUS hSΛ hU
    set g : ℤ → ℤ → ℝ≥0∞ := fun u v =>
      if u ≠ v then F (v - u).natAbs * Thm1.T Λ' F n (U ∪ {u, v}) else 0 with hg
    set K := (2 * C₀) ^ n * E β (Dpot S U)
    -- Step 1: one admissible `X` at a time
    have hstep : ∀ X ∈ Xs k Λ, (if Disjoint X S then 0 else w0 ξ X * Tk k Λ (w0 ξ) n (S ∪ X)) ≤
        K * (aw ξ X * ∑ u ∈ U, ∑ v ∈ X, g u v) := by
      intro X hX
      obtain ⟨hXΛ, hX2, hXk⟩ := mem_Xs.1 hX
      split_ifs with hdis
      · exact zero_le
      obtain ⟨a, ha, haS⟩ := Finset.not_disjoint_iff.1 hdis
      obtain ⟨u, hu, hau⟩ := exists_near a hU
      have hne : (X.erase u).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_eq_ite]; split_ifs <;> omega
      obtain ⟨y, hy'⟩ := hne
      have hy : y ∈ X := Finset.mem_of_mem_erase hy'
      have hyu : y ≠ u := Finset.ne_of_mem_erase hy'
      have hU' : U ∪ {u, y} ⊆ S ∪ X := by
        intro t ht
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
        rcases ht with h | rfl | rfl
        · exact Or.inl (hUS h)
        · exact Or.inl (hUS hu)
        · exact Or.inr hy
      have hSX : S ∪ X ⊆ Λ' := Finset.union_subset hSΛ (hXΛ.trans hΛ)
      have hIH := ih (S ∪ X) (U ∪ {u, y}) hU' hSX (hU.mono Finset.subset_union_left)
      have hpot := pot_step hUS hU hXk ha haS hu hau hy
      have hw := weight_le hξ hk0 hpot
      have hguy : g u y = F (y - u).natAbs * Thm1.T Λ' F n (U ∪ {u, y}) := by
        simp only [hg]; rw [if_pos (Ne.symm hyu)]
      calc w0 ξ X * Tk k Λ (w0 ξ) n (S ∪ X)
          ≤ w0 ξ X * ((2 * C₀) ^ n * E β (Dpot (S ∪ X) (U ∪ {u, y})) *
              Thm1.T Λ' F n (U ∪ {u, y})) := mul_le_mul_right hIH _
        _ = (2 * C₀) ^ n * (w0 ξ X * E β (Dpot (S ∪ X) (U ∪ {u, y}))) *
              Thm1.T Λ' F n (U ∪ {u, y}) := by ring
        _ ≤ (2 * C₀) ^ n * (E β (Dpot S U) * (aw ξ X * F (y - u).natAbs)) *
              Thm1.T Λ' F n (U ∪ {u, y}) :=
            mul_le_mul_left (mul_le_mul_right hw _) _
        _ = K * (aw ξ X * g u y) := by rw [hguy]; simp only [K]; ring
        _ ≤ K * (aw ξ X * ∑ u ∈ U, ∑ v ∈ X, g u v) := by
            gcongr
            refine le_trans ?_ (Finset.single_le_sum (f := fun u => ∑ v ∈ X, g u v)
              (fun _ _ => zero_le) hu)
            exact Finset.single_le_sum (f := fun v => g u v) (fun _ _ => zero_le) hy
    -- Step 2: resum over `X`
    have hres : ∑ X ∈ Xs k Λ, aw ξ X * ∑ u ∈ U, ∑ v ∈ X, g u v ≤
        C₀ * ∑ u ∈ U, ∑ v ∈ Λ', g u v := by
      have e1 : ∀ X ∈ Xs k Λ, aw ξ X * ∑ u ∈ U, ∑ v ∈ X, g u v =
          ∑ u ∈ U, ∑ v ∈ Λ', g u v * (if v ∈ X then aw ξ X else 0) := by
        intro X hX
        have hXΛ' : X ⊆ Λ' := (mem_Xs.1 hX).1.trans hΛ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have : ∑ v ∈ Λ', g u v * (if v ∈ X then aw ξ X else 0) =
            ∑ v ∈ Λ'.filter (· ∈ X), g u v * aw ξ X := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> simp
        rw [this, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hXΛ', Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← Finset.mul_sum, mul_comm]
      exact mul_le_mul_left (hC v) _
    -- Step 3: directed jumps from `U` versus undirected bonds touching `U`
    have hbond : ∑ u ∈ U, ∑ v ∈ Λ', g u v ≤ 2 * Thm1.T Λ' F (n + 1) U := by
      set h : ℤ → ℤ → ℝ≥0∞ := fun x y =>
        if x < y ∧ (x ∈ U ∨ y ∈ U) then F (y - x).natAbs * Thm1.T Λ' F n (U ∪ {x, y}) else 0
        with hh
      have hpt : ∀ u ∈ U, ∀ v, g u v ≤ h u v + h v u := by
        intro u hu v
        rcases lt_trichotomy u v with huv | rfl | huv
        · have : g u v = h u v := by
            simp only [hg, hh]; rw [if_pos huv.ne, if_pos ⟨huv, Or.inl hu⟩]
          rw [this]; exact le_self_add
        · simp [hg]
        · have : g u v = h v u := by
            simp only [hg, hh]
            rw [if_pos huv.ne', if_pos ⟨huv, Or.inr hu⟩, Finset.pair_comm u v]
            congr 2; omega
          rw [this]; exact le_add_self
      calc ∑ u ∈ U, ∑ v ∈ Λ', g u v ≤ ∑ u ∈ U, ∑ v ∈ Λ', (h u v + h v u) :=
            Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v _ => hpt u hu v
        _ ≤ ∑ u ∈ Λ', ∑ v ∈ Λ', (h u v + h v u) :=
            Finset.sum_le_sum_of_subset (hUS.trans hSΛ)
        _ = ∑ u ∈ Λ', ∑ v ∈ Λ', h u v + ∑ u ∈ Λ', ∑ v ∈ Λ', h u v := by
            simp only [Finset.sum_add_distrib]; rw [Finset.sum_comm (f := fun u v => h v u)]
        _ = 2 * Thm1.T Λ' F (n + 1) U := by rw [Thm1.T_succ]; ring
    calc Tk k Λ (w0 ξ) (n + 1) S
        ≤ ∑ X ∈ Xs k Λ, K * (aw ξ X * ∑ u ∈ U, ∑ v ∈ X, g u v) := by
          rw [Tk_succ]; exact Finset.sum_le_sum hstep
      _ = K * ∑ X ∈ Xs k Λ, aw ξ X * ∑ u ∈ U, ∑ v ∈ X, g u v := by rw [Finset.mul_sum]
      _ ≤ K * (C₀ * (2 * Thm1.T Λ' F (n + 1) U)) := by
          gcongr; exact hres.trans (mul_le_mul_right hbond _)
      _ = (2 * C₀) ^ (n + 1) * E β (Dpot S U) * Thm1.T Λ' F (n + 1) U := by
          simp only [K]; ring

/-- With `S̃ = S`: `T^{(k)}_n(S) ≤ (2C₀)^n T_n^{Λ ∪ S}(S)`. -/
theorem Tk_le_T (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 ≤ ξ) (Λ : Finset ℤ)
    (C₀ : ℝ≥0∞) (hC : ∀ v, ∑ X ∈ Xs k Λ, (if v ∈ X then aw ξ X else 0) ≤ C₀)
    (n : ℕ) (S : Finset ℤ) (hS : S.Nonempty) :
    Tk k Λ (w0 ξ) n S ≤ (2 * C₀) ^ n *
      Thm1.T (Λ ∪ S) (fun r => (Fb (ξ / (2 * k)) r : ℝ≥0∞)) n S := by
  have := Tk_le k hk hξ Λ (Λ ∪ S) Finset.subset_union_left C₀ hC n S S le_rfl
    Finset.subset_union_right hS
  rwa [Dpot_self, E, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one] at this

/-! ### The explicit constant -/

/-- `Σ_{x ∈ Λ, x ≠ v} e^{-b|x-v|} ≤ 2/(e^b - 1)`. -/
lemma point_sum_le {b : ℝ} (hb : 0 < b) (Λ : Finset ℤ) (v : ℤ) :
    ∑ x ∈ Λ.erase v, ENNReal.ofReal (Real.exp (-(b * (x - v).natAbs))) ≤
      ENNReal.ofReal (2 / (Real.exp b - 1)) := by
  classical
  set W : ℕ → ℝ≥0∞ := fun r => ENNReal.ofReal (Real.exp (-(b * r)))
  have hq0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hq1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : ∑' r, W (r + 1) = ENNReal.ofReal (1 / (Real.exp b - 1)) := by
    have hs : HasSum (fun r : ℕ => Real.exp (-(b * ((r + 1 : ℕ) : ℝ))))
        (Real.exp (-b) * (1 - Real.exp (-b))⁻¹) := by
      convert (hasSum_geometric_of_lt_one hq0 hq1).mul_left (Real.exp (-b)) using 1
      funext r
      rw [← pow_succ', ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have heq : Real.exp (-b) * (1 - Real.exp (-b))⁻¹ = 1 / (Real.exp b - 1) := by
      have : 1 < Real.exp b := Real.one_lt_exp_iff.2 hb
      rw [Real.exp_neg]; field_simp
    rw [← heq, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hs.summable]
  have hpt : ∀ x ∈ Λ, (if x ≠ v then W (x - v).natAbs else 0) ≤
      (if v < x then W (x - v).natAbs else 0) + (if x < v then W (x - v).natAbs else 0) := by
    intro x _
    rcases lt_trichotomy x v with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  calc ∑ x ∈ Λ.erase v, ENNReal.ofReal (Real.exp (-(b * (x - v).natAbs)))
      = ∑ x ∈ Λ, (if x ≠ v then W (x - v).natAbs else 0) := by
        rw [← Finset.sum_filter, Finset.filter_ne']
    _ ≤ ∑ x ∈ Λ, ((if v < x then W (x - v).natAbs else 0) + (if x < v then W (x - v).natAbs else 0)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑' r, W (r + 1) + ∑' r, W (r + 1) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (side_le Λ v W _ (fun y h => by omega) (fun y y' h h' e => by omega))
          (side_le Λ v W _ (fun y h => by omega) (fun y y' h h' e => by omega))
    _ = ENNReal.ofReal (2 / (Real.exp b - 1)) := by
        have : 0 < Real.exp b - 1 := by linarith [Real.one_lt_exp_iff.2 hb]
        rw [hgeom, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **The constant of the notes, in closed form.**  For `k ≥ 2`, `ξ > 0` and every `v`:
`Σ_{X ∋ v, 2 ≤ |X| ≤ k} e^{-(ξ/2) diam X} ≤ exp(2/(e^{b} - 1))`, `b = ξ/(2(k-1))`. -/
theorem hC_explicit (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 < ξ) (Λ : Finset ℤ) (v : ℤ) :
    ∑ X ∈ Xs k Λ, (if v ∈ X then aw ξ X else 0) ≤
      ENNReal.ofReal (Real.exp (2 / (Real.exp (ξ / (2 * (k - 1))) - 1))) := by
  classical
  set b : ℝ := ξ / (2 * (k - 1))
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hb : 0 < b := by simp only [b]; apply div_pos hξ; linarith
  set f : ℤ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(b * (x - v).natAbs)))
  -- each term is a product over `X \ {v}`
  have hterm : ∀ X ∈ Xs k Λ, v ∈ X → aw ξ X ≤ ∏ x ∈ X.erase v, f x := by
    intro X hX hv
    obtain ⟨_, _, hXk⟩ := mem_Xs.1 hX
    simp only [f, aw]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hsum : (∑ x ∈ X.erase v, ((x - v).natAbs : ℝ)) ≤ ((k : ℝ) - 1) * diam X := by
      have h1 : ∑ x ∈ X.erase v, (x - v).natAbs ≤ (X.erase v).card * diam X := by
        rw [← smul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun x hx => le_diam (Finset.mem_of_mem_erase hx) hv
      have h2 : (X.erase v).card ≤ k - 1 := by rw [Finset.card_erase_of_mem hv]; omega
      have h1' : (∑ x ∈ X.erase v, ((x - v).natAbs : ℝ)) ≤ ((X.erase v).card : ℝ) * diam X := by
        exact_mod_cast h1
      have h2' : ((X.erase v).card : ℝ) ≤ (k : ℝ) - 1 := by
        have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [← this]; exact_mod_cast h2
      exact h1'.trans (mul_le_mul_of_nonneg_right h2' (Nat.cast_nonneg _))
    have hbk : b * ((k : ℝ) - 1) = ξ / 2 := by
      simp only [b]; field_simp
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_le_neg_iff]
    have := mul_le_mul_of_nonneg_left hsum hb.le
    rw [← mul_assoc, hbk] at this
    exact this
  calc ∑ X ∈ Xs k Λ, (if v ∈ X then aw ξ X else 0)
      ≤ ∑ X ∈ (Xs k Λ).filter (v ∈ ·), ∏ x ∈ X.erase v, f x := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun X hX => ?_
        split_ifs with hv
        · exact hterm X hX hv
        · exact le_rfl
    _ = ∑ T ∈ ((Xs k Λ).filter (v ∈ ·)).image (fun X => X.erase v), ∏ x ∈ T, f x := by
        rw [Finset.sum_image]
        intro X hX Y hY hXY
        have hvX := (Finset.mem_filter.1 hX).2
        have hvY := (Finset.mem_filter.1 hY).2
        rw [← Finset.insert_erase hvX, ← Finset.insert_erase hvY]
        exact congrArg (insert v) hXY
    _ ≤ ∑ T ∈ (Λ.erase v).powerset, ∏ x ∈ T, f x := by
        refine Finset.sum_le_sum_of_subset fun T hT => ?_
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hT
        exact Finset.mem_powerset.2
          (Finset.erase_subset_erase v (mem_Xs.1 (Finset.mem_filter.1 hX).1).1)
    _ = ∏ x ∈ Λ.erase v, (1 + f x) := (Finset.prod_one_add _).symm
    _ ≤ ∏ x ∈ Λ.erase v, ENNReal.ofReal (Real.exp (Real.exp (-(b * (x - v).natAbs)))) := by
        refine Finset.prod_le_prod' fun x _ => ?_
        simp only [f]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [Real.add_one_le_exp (Real.exp (-(b * (x - v).natAbs)))]
    _ = ENNReal.ofReal (Real.exp (∑ x ∈ Λ.erase v, Real.exp (-(b * (x - v).natAbs)))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp (2 / (Real.exp b - 1))) := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h := point_sum_le hb Λ v
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)] at h
        have : 0 < Real.exp b - 1 := by linarith [Real.one_lt_exp_iff.2 hb]
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The constant `C = 2 exp(2/(e^{ξ/(2(k-1))} - 1))`. -/
def Ck (k : ℕ) (ξ : ℝ) : ℝ≥0 := 2 * (Real.exp (2 / (Real.exp (ξ / (2 * (k - 1))) - 1))).toNNReal

/-! ### Operators -/

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- `H_Λ = Σ_{X ⊆ Λ, 2 ≤ |X| ≤ k} Φ(X)`. -/
def hamK (k : ℕ) (Λ : Finset ℤ) (Φ : Finset ℤ → A) : A := ∑ X ∈ Xs k Λ, Φ X

/-- **Cluster expansion bound** for `k`-body interactions: for `Y ∈ L S`,
`‖ad_H^n Y‖ ≤ ‖Y‖ (2M)^n T^{(k)}_n(S)` when `‖Φ(X)‖ ≤ M w(X)`. -/
theorem adK_pow_le (𝔄 : QuasiLocal A) (k : ℕ) (Λ : Finset ℤ) (Φ : Finset ℤ → A)
    (hloc : ∀ X, Φ X ∈ 𝔄.L X) (M : ℝ≥0) (w : Finset ℤ → ℝ≥0) (hM : ∀ X, ‖Φ X‖₊ ≤ M * w X) :
    ∀ (n : ℕ) (S : Finset ℤ) (Y : A), Y ∈ 𝔄.L S →
      (‖(ad (hamK k Λ Φ) ^ n) Y‖₊ : ℝ≥0∞) ≤
        (‖Y‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * Tk k Λ (fun X => (w X : ℝ≥0∞)) n S := by
  classical
  intro n
  induction n with
  | zero => intro S Y _; simp [Tk]
  | succ n ih =>
    intro S Y hY
    have had : ad (hamK k Λ Φ) Y = ∑ X ∈ Xs k Λ, (Φ X * Y - Y * Φ X) := by
      rw [ad_apply, hamK, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [pow_succ, ContinuousLinearMap.mul_apply, had, map_sum]
    refine (ENNReal.coe_le_coe.2 (nnnorm_sum_le _ _)).trans ?_
    rw [ENNReal.ofNNReal_finsetSum, Tk_succ, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    split_ifs with hdis
    · have : Φ X * Y - Y * Φ X = 0 := by rw [𝔄.comm hdis _ (hloc X) _ hY, sub_self]
      simp [this]
    · have hmem : Φ X * Y - Y * Φ X ∈ 𝔄.L (S ∪ X) := by
        have h1 : Φ X ∈ 𝔄.L (S ∪ X) := 𝔄.mono Finset.subset_union_right (hloc X)
        have h2 : Y ∈ 𝔄.L (S ∪ X) := 𝔄.mono Finset.subset_union_left hY
        exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ h1 h2) (Subalgebra.mul_mem _ h2 h1)
      have hcomm : (‖Φ X * Y - Y * Φ X‖₊ : ℝ≥0∞) ≤ ((2 * M : ℝ≥0) : ℝ≥0∞) * (w X : ℝ≥0∞) * ‖Y‖₊ := by
        rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]
        refine ENNReal.coe_le_coe.2 ((nnnorm_sub_le _ _).trans ?_)
        calc ‖Φ X * Y‖₊ + ‖Y * Φ X‖₊ ≤ ‖Φ X‖₊ * ‖Y‖₊ + ‖Y‖₊ * ‖Φ X‖₊ :=
              add_le_add (nnnorm_mul_le _ _) (nnnorm_mul_le _ _)
          _ ≤ (M * w X) * ‖Y‖₊ + ‖Y‖₊ * (M * w X) := by gcongr <;> exact hM X
          _ = 2 * M * w X * ‖Y‖₊ := by ring
      calc (‖(ad (hamK k Λ Φ) ^ n) (Φ X * Y - Y * Φ X)‖₊ : ℝ≥0∞)
          ≤ (‖Φ X * Y - Y * Φ X‖₊ : ℝ≥0∞) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
              Tk k Λ (fun X => (w X : ℝ≥0∞)) n (S ∪ X) := ih _ _ hmem
        _ ≤ (((2 * M : ℝ≥0) : ℝ≥0∞) * (w X : ℝ≥0∞) * ‖Y‖₊) * ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
              Tk k Λ (fun X => (w X : ℝ≥0∞)) n (S ∪ X) := by gcongr
        _ = _ := by ring

variable [CompleteSpace A]

/-- **Supporting Theorem K.1 (uniform bound, App. `kBodiesExp`).**
For `k ≥ 2`, `ξ > 0`, `Φ(X) ∈ L X` with `‖Φ(X)‖ ≤ M e^{-ξ diam X}` (`2 ≤ |X| ≤ k`), and
`Q ∈ L S`, uniformly in the volume `Λ`:
`‖τ_z(Q)‖ ≤ ‖Q‖ 𝓑_{ξ/2k}(x e^{x q_{ξ/2k}})^{2|S|}`, `x = 2MC|z|`, `C = 2 exp(2/(e^{ξ/(2(k-1))}-1))`.
In particular the bound is an entire function of `z`. -/
theorem kbody_tau (𝔄 : QuasiLocal A) (k : ℕ) (hk : 2 ≤ k) {ξ : ℝ} (hξ : 0 < ξ) (Λ : Finset ℤ)
    (Φ : Finset ℤ → A) (hloc : ∀ X, Φ X ∈ 𝔄.L X) (M : ℝ≥0)
    (hM : ∀ X, ‖Φ X‖₊ ≤ M * (Real.exp (-(ξ * diam X))).toNNReal)
    (S : Finset ℤ) (hS : S.Nonempty) (Q : A) (hQ : Q ∈ 𝔄.L S) (z : ℂ) :
    ‖tau (hamK k Λ Φ) z Q‖ ≤
      ‖Q‖ * (Bξ (ξ / (2 * k)) ((2 * M * Ck k ξ * ‖z‖₊) *
        (Real.exp (q (pξ (ξ / (2 * k))) * (2 * M * Ck k ξ * ‖z‖₊))).toNNReal) : ℝ) ^ (2 * S.card) := by
  set β := ξ / (2 * k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hβ : 0 < β := by positivity
  set C₀ : ℝ≥0 := (Real.exp (2 / (Real.exp (ξ / (2 * (k - 1))) - 1))).toNNReal
  have hC : ∀ v, ∑ X ∈ Xs k Λ, (if v ∈ X then aw ξ X else 0) ≤ (C₀ : ℝ≥0∞) :=
    fun v => hC_explicit k hk hξ Λ v
  have hCk : Ck k ξ = 2 * C₀ := rfl
  set H := hamK k Λ Φ
  set x : ℝ≥0 := 2 * M * ‖z‖₊
  set F : ℕ → ℝ≥0 := Fb β
  have hFp : ∀ r, 1 ≤ r → F r ≤ pξ β ^ (r - 1) := by
    intro r hr
    rw [← NNReal.coe_le_coe, coe_pξ_pow]
    simp only [F, Fb]
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Nat.cast_sub hr]
    refine Real.exp_le_exp.2 ?_
    push_cast; nlinarith
  -- termwise bound
  have hterm : ∀ n, ‖((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad H ^ n) Q)‖ₑ ≤
      (‖Q‖₊ : ℝ≥0∞) * (((n ! : ℕ) : ℝ≥0∞)⁻¹ * ((Ck k ξ * x : ℝ≥0) : ℝ≥0∞) ^ n *
        Thm1.T (Λ ∪ S) (fun r => (F r : ℝ≥0∞)) n S) := by
    intro n
    rw [enorm_smul]
    have hc : ‖(n ! : ℂ)⁻¹ * (Complex.I * z) ^ n‖ₑ =
        ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n := by
      rw [enorm_eq_nnnorm, nnnorm_mul, nnnorm_pow, nnnorm_mul, Complex.nnnorm_I, one_mul,
        nnnorm_inv, Complex.nnnorm_natCast, ENNReal.coe_mul, ENNReal.coe_pow,
        ENNReal.coe_inv (by exact_mod_cast (Nat.factorial_pos n).ne'), ENNReal.coe_natCast]
    rw [hc, enorm_eq_nnnorm]
    have h1 := adK_pow_le 𝔄 k Λ Φ hloc M (fun X => (Real.exp (-(ξ * diam X))).toNNReal) hM n S Q hQ
    have h2 := Tk_le_T k hk hξ.le Λ (C₀ : ℝ≥0∞) hC n S hS
    calc ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n * (‖(ad H ^ n) Q‖₊ : ℝ≥0∞)
        ≤ ((n ! : ℕ) : ℝ≥0∞)⁻¹ * (‖z‖₊ : ℝ≥0∞) ^ n * ((‖Q‖₊ : ℝ≥0∞) *
            ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n * ((2 * (C₀ : ℝ≥0∞)) ^ n *
              Thm1.T (Λ ∪ S) (fun r => (F r : ℝ≥0∞)) n S)) := by
          gcongr
          exact h1.trans (mul_le_mul_right h2 _)
      _ = _ := by
          rw [show ((Ck k ξ * x : ℝ≥0) : ℝ≥0∞) ^ n = ((2 * M : ℝ≥0) : ℝ≥0∞) ^ n *
              (2 * (C₀ : ℝ≥0∞)) ^ n * (‖z‖₊ : ℝ≥0∞) ^ n by
            rw [← mul_pow, ← mul_pow]; congr 1; rw [hCk]; simp only [x]; push_cast; ring]
          ring
  have key : ‖tau H z Q‖ₑ ≤ (‖Q‖₊ : ℝ≥0∞) *
      ((Bq (pξ β) (Ck k ξ * x) ^ (2 * S.card) : ℝ≥0) : ℝ≥0∞) := by
    have hs := tau_hasSum H z Q
    rw [← hs.tsum_eq]
    refine (enorm_tsum_le_tsum_enorm (f := fun n =>
      ((n ! : ℂ)⁻¹ * (Complex.I * z) ^ n) • ((ad H ^ n) Q))).trans ?_
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (Tegf_le_Bq (pξ_lt_one hβ) (Λ ∪ S) F hFp S _) _
  rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at key
  refine key.trans (le_of_eq ?_)
  simp only [Bq, Bξ, x]
  push_cast
  ring_nf

end

end KBody
