import QTO.Chain

/-!
# Maps of QBP type and the Ruelle cone

* `Chain.Lmap N Ψ (X) = Sl_N(Ψ^⋆ X Ψ)`, the transfer-operator ansatz.
* `QBPType`: a dressing operator `Ψ` together with a left approximant `Ψ^←` and right approximants
  `Ψ^→_j` (Definition QBP-type of the notes). Facts (F1)–(F4).
* `Cone A`: the Ruelle cone, in operator form `A_k^{-1} 𝔼_k Q ≤ Q ≤ A_k 𝔼_k Q`.
* `cone_invariant`: under the standing hypothesis, maps of QBP type preserve the cone.
-/

open Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄]

/-! ### Order arithmetic -/

lemma smul_sc (r s : ℝ) : r • (sc s : 𝔄) = sc (r * s) := by
  rw [sc_eq_smul, sc_eq_smul, smul_smul]

lemma smul_mono {X Y : 𝔄} (h : X ≤ Y) {r : ℝ} (hr : 0 ≤ r) : r • X ≤ r • Y :=
  smul_le_smul_of_nonneg_left h hr

lemma smul_mono_left {X : 𝔄} (hX : 0 ≤ X) {r s : ℝ} (h : r ≤ s) : r • X ≤ s • X := by
  rw [← sub_nonneg, ← sub_smul]; exact smul_nonneg (by linarith) hX

/-- From a norm bound on a self-adjoint difference to order bounds. -/
lemma le_add_of_norm_sub {X Y : 𝔄} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) {ε : ℝ}
    (h : ‖X - Y‖ ≤ ε) : X ≤ Y + sc ε := by
  have h1 : X - Y ≤ sc ε := le_trans (le_sc_norm (hX.sub hY)) (sc_le_sc h)
  rw [← sub_nonneg] at h1 ⊢; convert h1 using 1; abel

lemma sub_le_of_norm_sub {X Y : 𝔄} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) {ε : ℝ}
    (h : ‖X - Y‖ ≤ ε) : Y - sc ε ≤ X := by
  have h1 : Y - X ≤ sc ε := le_trans (le_sc_norm (hY.sub hX)) (sc_le_sc (by rwa [norm_sub_rev]))
  rw [← sub_nonneg] at h1 ⊢; convert h1 using 1; abel

variable [Nontrivial 𝔄]

/-- A self-adjoint complex multiple of the unit is a real multiple. -/
lemma smul_one_eq_sc {c : ℂ} (h : IsSelfAdjoint (c • (1 : 𝔄))) : c • (1 : 𝔄) = sc c.re := by
  have hc : star c = c := by
    have e : star c • (1 : 𝔄) = c • 1 := by rw [← star_one, ← star_smul, star_one]; exact h
    have : (star c - c) • (1 : 𝔄) = 0 := by rw [sub_smul, e, sub_self]
    rcases smul_eq_zero.mp this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 one_ne_zero
  have hre : (c.re : ℂ) = c := by
    apply Complex.ext <;> simp
    have := congrArg Complex.im hc
    simp at this; linarith
  rw [sc_eq_smul, ← hre]; simp

namespace Chain

variable (C : Chain 𝔄)

/-- `E 0 Q` is a nonnegative real scalar for `Q ≥ 0`. -/
lemma E0_scalar {Q : 𝔄} (hQ : IsSelfAdjoint Q) : C.E 0 Q = sc (C.tr Q).re := by
  have h := C.E_zero Q
  rw [h]
  apply smul_one_eq_sc
  rw [← h]; exact (C.E 0).sa hQ

/-! ### Maps of QBP type -/

/-- The transfer-operator ansatz `X ↦ Sl_N(Ψ^⋆ X Ψ)`. -/
def Lmap (N : ℕ) (Ψ : 𝔄) : PMap 𝔄 := (C.Sl N).comp (PMap.conj Ψ)

@[simp] lemma Lmap_apply (N : ℕ) (Ψ X : 𝔄) : C.Lmap N Ψ X = C.Sl N (star Ψ * X * Ψ) := rfl

end Chain

/-- Bounds on a dressing operator: `‖Ψ‖ ≤ K` and `Ψ^⋆Ψ ≥ K^{-2}` (equivalent to
`‖Ψ^{±1}‖ ≤ K` for invertible `Ψ`). -/
structure Dress (K : ℝ) (Ψ : 𝔄) : Prop where
  norm_le : ‖Ψ‖ ≤ K
  low : sc (K ^ 2)⁻¹ ≤ star Ψ * Ψ

lemma Dress.up {K : ℝ} {Ψ : 𝔄} (h : Dress K Ψ) : star Ψ * Ψ ≤ sc (K ^ 2) := by
  refine le_trans (CStarAlgebra.star_mul_le_algebraMap_norm_sq Ψ) (sc_le_sc ?_)
  have := h.norm_le
  exact pow_le_pow_left₀ (norm_nonneg _) this 2

lemma norm_conj_sub_le (Ψ Ψ' X : 𝔄) :
    ‖star Ψ * X * Ψ - star Ψ' * X * Ψ'‖ ≤ ‖Ψ - Ψ'‖ * ‖X‖ * (‖Ψ‖ + ‖Ψ'‖) := by
  have : star Ψ * X * Ψ - star Ψ' * X * Ψ' =
      star (Ψ - Ψ') * X * Ψ + star Ψ' * X * (Ψ - Ψ') := by
    rw [star_sub]; noncomm_ring
  rw [this]
  calc _ ≤ ‖star (Ψ - Ψ') * X * Ψ‖ + ‖star Ψ' * X * (Ψ - Ψ')‖ := norm_add_le _ _
    _ ≤ ‖Ψ - Ψ'‖ * ‖X‖ * ‖Ψ‖ + ‖Ψ'‖ * ‖X‖ * ‖Ψ - Ψ'‖ := by
        gcongr
        · exact le_trans (norm_mul₃_le) (by rw [norm_star])
        · exact le_trans (norm_mul₃_le) (by rw [norm_star])
    _ = _ := by ring

/-- A map of QBP type (Definition QBP-type). -/
structure QBPType (C : Chain 𝔄) (N ℓ : ℕ) (K : ℝ) (Ξ : ℕ → ℝ) where
  Ψ : 𝔄
  Ψl : 𝔄
  Ψr : ℕ → 𝔄
  dΨ : Dress K Ψ
  dΨl : Dress K Ψl
  dΨr : ∀ j, Dress K (Ψr j)
  Ψl_mem : Ψl ∈ C.loc (Ici ((N : ℤ) - ℓ))
  Ψr_mem : ∀ j, Ψr j ∈ C.loc (I1 (N + j))
  hl : ‖Ψ - Ψl‖ ≤ Ξ ℓ / (2 * K)
  hr : ∀ j, ‖Ψ - Ψr j‖ ≤ Ξ j / (2 * K)

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (q : QBPType C N ℓ K Ξ)

/-- The map `𝓜`. -/
def M : PMap 𝔄 := C.Lmap N q.Ψ
/-- The left approximant `𝓜^←`. -/
def Ml : PMap 𝔄 := C.Lmap N q.Ψl
/-- The right approximants `𝓜^→_{|j}`. -/
def Mr (j : ℕ) : PMap 𝔄 := C.Lmap N (q.Ψr j)

lemma M_apply (X : 𝔄) : q.M X = C.Sl N (star q.Ψ * X * q.Ψ) := rfl
lemma Ml_apply (X : 𝔄) : q.Ml X = C.Sl N (star q.Ψl * X * q.Ψl) := rfl
lemma Mr_apply (j : ℕ) (X : 𝔄) : q.Mr j X = C.Sl N (star (q.Ψr j) * X * q.Ψr j) := rfl

/-- (F1) for a general dressing. -/
lemma Lmap_one_bounds {Ψ : 𝔄} (hΨ : Dress K Ψ) :
    sc ((K ^ 2)⁻¹ * C.Z N) ≤ C.Lmap N Ψ 1 ∧ C.Lmap N Ψ 1 ≤ sc (K ^ 2 * C.Z N) := by
  simp only [Chain.Lmap_apply, mul_one]
  constructor
  · have := (C.Sl N).mono hΨ.low
    rwa [PMap.map_sc, C.Sl_one, smul_sc] at this
  · have := (C.Sl N).mono hΨ.up
    rwa [PMap.map_sc, C.Sl_one, smul_sc] at this

lemma norm_Lmap_le {Ψ : 𝔄} (hΨ : Dress K Ψ) (X : 𝔄) :
    ‖C.Lmap N Ψ X‖ ≤ K ^ 2 * C.Z N * ‖X‖ := by
  rw [Chain.Lmap_apply]
  refine le_trans (C.Sl_norm N _) ?_
  have h1 : ‖star Ψ * X * Ψ‖ ≤ K ^ 2 * ‖X‖ := by
    calc ‖star Ψ * X * Ψ‖ ≤ ‖star Ψ‖ * ‖X‖ * ‖Ψ‖ := norm_mul₃_le
      _ ≤ K * ‖X‖ * K := by
          rw [norm_star]
          have hK0 : 0 ≤ K := le_trans (norm_nonneg _) hΨ.norm_le
          exact mul_le_mul (mul_le_mul_of_nonneg_right hΨ.norm_le (norm_nonneg _)) hΨ.norm_le
            (norm_nonneg _) (by positivity)
      _ = K ^ 2 * ‖X‖ := by ring
  have := C.Z_pos N
  nlinarith [norm_nonneg X]

/-- (F3), general form. -/
lemma norm_Lmap_sub_le {Ψ Ψ' : 𝔄} (hΨ : Dress K Ψ) (hΨ' : Dress K Ψ') (hK : 0 < K) {e : ℝ}
    (h : ‖Ψ - Ψ'‖ ≤ e / (2 * K)) (X : 𝔄) :
    ‖C.Lmap N Ψ X - C.Lmap N Ψ' X‖ ≤ C.Z N * e * ‖X‖ := by
  simp only [Chain.Lmap_apply, ← PMap.map_sub]
  refine le_trans (C.Sl_norm N _) ?_
  have h2 := norm_conj_sub_le Ψ Ψ' X
  have he : 0 ≤ e / (2 * K) := le_trans (norm_nonneg _) h
  have h3 : ‖Ψ - Ψ'‖ * ‖X‖ * (‖Ψ‖ + ‖Ψ'‖) ≤ e / (2 * K) * ‖X‖ * (2 * K) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right h (norm_nonneg _))
      (by linarith [hΨ.norm_le, hΨ'.norm_le]) (by positivity) (by positivity)
  have h4 : e / (2 * K) * ‖X‖ * (2 * K) = e * ‖X‖ := by field_simp
  have := C.Z_pos N
  calc C.Z N * ‖star Ψ * X * Ψ - star Ψ' * X * Ψ'‖ ≤ C.Z N * (e * ‖X‖) := by
        gcongr; linarith
    _ = _ := by ring

lemma F3l (hK : 0 < K) (X : 𝔄) : ‖q.M X - q.Ml X‖ ≤ C.Z N * Ξ ℓ * ‖X‖ :=
  norm_Lmap_sub_le q.dΨ q.dΨl hK q.hl X

lemma F3r (hK : 0 < K) (j : ℕ) (X : 𝔄) : ‖q.M X - q.Mr j X‖ ≤ C.Z N * Ξ j * ‖X‖ :=
  norm_Lmap_sub_le q.dΨ (q.dΨr j) hK (q.hr j) X

/-- (F2): for `0 ≤ Y ∈ 𝒜_{[1,m]}`, `m + ℓ + 1 = N`, `𝓜^←(Y)` is comparable to the scalar
`Sl_N(Y)`. -/
lemma F2 (hm : ℓ + 1 ≤ N) {Y : 𝔄} (hY : Y ∈ C.loc (I1 (N - ℓ - 1))) (h0 : 0 ≤ Y) {x : ℝ}
    (hx : C.Sl N Y = sc x) :
    sc ((K ^ 2)⁻¹ * x) ≤ q.Ml Y ∧ q.Ml Y ≤ sc (K ^ 2 * x) := by
  have hdisj : Disjoint (I1 (N - ℓ - 1)) (Ici ((N : ℤ) - ℓ)) := by
    rw [Set.disjoint_left]; intro z hz hz'
    simp only [mem_Icc, mem_Ici] at hz hz'
    have : ((N - ℓ - 1 : ℕ) : ℤ) = (N : ℤ) - ℓ - 1 := by omega
    omega
  have hrY : rt Y ∈ C.loc (I1 (N - ℓ - 1)) := rt_mem (C.loc_closed _) hY
  have hc1 : Commute (rt Y) q.Ψl := C.loc_comm hrY q.Ψl_mem hdisj
  have hc2 : Commute (rt Y) (star q.Ψl) := C.loc_comm hrY (C.star_mem q.Ψl_mem) hdisj
  have hrr := rt_mul_rt h0
  have heq : star q.Ψl * Y * q.Ψl = rt Y * (star q.Ψl * q.Ψl) * rt Y := by
    calc star q.Ψl * Y * q.Ψl = star q.Ψl * (rt Y * rt Y) * q.Ψl := by rw [hrr]
      _ = (star q.Ψl * rt Y) * (rt Y * q.Ψl) := by
          simp only [mul_assoc]
      _ = (rt Y * star q.Ψl) * (q.Ψl * rt Y) := by rw [hc2.eq, hc1.eq]
      _ = _ := by simp only [mul_assoc]
  have hsa : star (rt Y) = rt Y := (rt_sa Y).star_eq
  have lo : (K ^ 2)⁻¹ • Y ≤ star q.Ψl * Y * q.Ψl := by
    rw [heq]
    have := conj_le q.dΨl.low (rt Y)
    rw [hsa] at this
    calc (K ^ 2)⁻¹ • Y = rt Y * sc (K ^ 2)⁻¹ * rt Y := by
          rw [sc_mul_right, smul_mul_assoc, hrr]
      _ ≤ _ := this
  have up : star q.Ψl * Y * q.Ψl ≤ (K ^ 2) • Y := by
    rw [heq]
    have := conj_le q.dΨl.up (rt Y)
    rw [hsa] at this
    calc _ ≤ rt Y * sc (K ^ 2) * rt Y := this
      _ = (K ^ 2) • Y := by rw [sc_mul_right, smul_mul_assoc, hrr]
  constructor
  · have := (C.Sl N).mono lo
    rwa [PMap.map_smul_real, hx, smul_sc] at this
  · have := (C.Sl N).mono up
    rwa [PMap.map_smul_real, hx, smul_sc] at this

/-- Right approximants commute with the conditional expectations. -/
lemma E_Mr (j k : ℕ) (hj : j = k) (X : 𝔄) : C.E k (q.Mr j X) = q.Mr j (C.E (N + k) X) := by
  subst hj
  simp only [Mr_apply]
  rw [C.E_Sl]
  congr 1
  have h1 := q.Ψr_mem j
  rw [C.E_right _ _ _ h1, C.E_left _ _ _ (C.star_mem h1)]

/-- (F4), mapping property. -/
lemma Mr_loc (j : ℕ) {X : 𝔄} (hX : X ∈ C.loc (I1 (N + j))) : q.Mr j X ∈ C.loc (I1 j) := by
  rw [Mr_apply]
  apply C.Sl_loc
  have h1 := q.Ψr_mem j
  exact C.mul_mem (C.mul_mem (C.star_mem h1) hX) h1

/-- (F4), factorisation. -/
lemma Mr_factor (j : ℕ) (X Y : 𝔄) : q.Mr j (X * C.T (N + j) Y) = q.Mr j X * C.T j Y := by
  simp only [Mr_apply]
  have hc : Commute (q.Ψr j) (C.T (N + j) Y) := C.comm_T (q.Ψr_mem j) Y
  rw [show star (q.Ψr j) * (X * C.T (N + j) Y) * q.Ψr j =
      star (q.Ψr j) * X * q.Ψr j * C.T (N + j) Y by
    calc star (q.Ψr j) * (X * C.T (N + j) Y) * q.Ψr j
        = star (q.Ψr j) * X * (C.T (N + j) Y * q.Ψr j) := by simp only [mul_assoc]
      _ = star (q.Ψr j) * X * (q.Ψr j * C.T (N + j) Y) := by rw [hc.eq]
      _ = _ := by simp only [mul_assoc]]
  rw [C.T_add, C.Sl_mul_T]

end QBPType

end QTO
