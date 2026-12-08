import QTO.Local

/-!
# The abstract contraction lemma: tilted families

A *tilted family* consists of maps `𝓜_i` of QBP type, positive operators `f_i` in the cone and
numbers `λ_i > 0` with the eigen-relation `𝓜_i(f_i) = λ_i f_{i+1}` (assumptions (A1)–(A3) of the
notes, with levels indexed forward: `𝓜_i` goes from level `i` to level `i + 1`). The tilted maps are

  `P_i(Q) = λ_i^{-1} f_{i+1}^{-1/2} 𝓜_i(f_i^{1/2} Q f_i^{1/2}) f_{i+1}^{-1/2}`.

This file: segments, unitality, the segment bound `‖𝓜^{(i,j)}‖ ≤ B Λ_{i,j}` and `d ≤ 1`.
-/

open Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- A tilted family (assumptions (A1)–(A3)). -/
structure Tilt (C : Chain 𝔄) (N ℓ : ℕ) (K : ℝ) (Ξ : ℕ → ℝ) where
  q : ℕ → QBPType C N ℓ K Ξ
  f : ℕ → 𝔄
  lam : ℕ → ℝ
  fm : ℝ
  fp : ℝ
  Lm : ℝ
  Lp : ℝ
  Lm_pos : 0 < Lm
  eig : ∀ i, (q i).M (f i) = lam i • f (i + 1)
  cone : ∀ i, f i ∈ Cone C (Aseq K Ξ N)
  flb : ∀ i, LB fm (f i)
  fub : ∀ i, f i ≤ sc fp
  lam_lo : ∀ i, Lm * C.Z N ≤ lam i
  lam_hi : ∀ i, lam i ≤ Lp * C.Z N

namespace Tilt

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (T : Tilt C N ℓ K Ξ)

/-- `𝓜_i`. -/
abbrev M (i : ℕ) : PMap 𝔄 := (T.q i).M

lemma fm_pos : 0 < T.fm := (T.flb 0).pos

lemma fm_le_fp : T.fm ≤ T.fp := sc_le_sc_iff.mp (le_trans (T.flb 0).le (T.fub 0))

lemma fp_pos : 0 < T.fp := lt_of_lt_of_le T.fm_pos T.fm_le_fp

lemma lam_pos (i : ℕ) : 0 < T.lam i := lt_of_lt_of_le (mul_pos T.Lm_pos (C.Z_pos N)) (T.lam_lo i)

lemma f_nonneg (i : ℕ) : 0 ≤ T.f i := (T.flb i).nonneg

/-- `B = f₊ / f₋`. -/
def B : ℝ := T.fp / T.fm

lemma one_le_B : 1 ≤ T.B := by rw [B, one_le_div T.fm_pos]; exact T.fm_le_fp

lemma B_pos : 0 < T.B := lt_of_lt_of_le one_pos T.one_le_B

/-- `Λ_{i,j} = λ_i ⋯ λ_{i+j-1}`. -/
def Lam (i j : ℕ) : ℝ := ∏ t ∈ Finset.range j, T.lam (i + t)

lemma Lam_zero (i : ℕ) : T.Lam i 0 = 1 := by simp [Lam]

lemma Lam_succ (i j : ℕ) : T.Lam i (j + 1) = T.lam i * T.Lam (i + 1) j := by
  unfold Lam
  rw [Finset.prod_range_succ']
  simp only [add_zero]
  rw [mul_comm]; congr 1
  apply Finset.prod_congr rfl; intro t _; congr 1; ring

lemma Lam_succ' (i j : ℕ) : T.Lam i (j + 1) = T.Lam i j * T.lam (i + j) := by
  unfold Lam; rw [Finset.prod_range_succ]

lemma Lam_pos (i j : ℕ) : 0 < T.Lam i j := Finset.prod_pos fun t _ => T.lam_pos _

/-- Segments `𝓜^{(i,j)} = 𝓜_{i+j-1} ∘ ⋯ ∘ 𝓜_i` (`𝓜_i` acts first). -/
def Mseg : ℕ → ℕ → PMap 𝔄
  | _, 0 => PMap.id
  | i, j + 1 => (Mseg (i + 1) j).comp (T.M i)

lemma Mseg_zero (i : ℕ) (X : 𝔄) : T.Mseg i 0 X = X := rfl

lemma Mseg_succ (i j : ℕ) (X : 𝔄) : T.Mseg i (j + 1) X = T.Mseg (i + 1) j (T.M i X) := rfl

/-- The other recursion: peel the last map. -/
lemma Mseg_succ' (i j : ℕ) (X : 𝔄) : T.Mseg i (j + 1) X = T.M (i + j) (T.Mseg i j X) := by
  induction j generalizing i X with
  | zero => rfl
  | succ j ih =>
    rw [Mseg_succ, ih (i + 1), Mseg_succ]
    congr 2; ring

/-- Iterated eigen-relation: `𝓜^{(i,j)}(f_i) = Λ_{i,j} f_{i+j}`. -/
lemma Mseg_f (i j : ℕ) : T.Mseg i j (T.f i) = T.Lam i j • T.f (i + j) := by
  induction j generalizing i with
  | zero => simp [Mseg_zero, Lam_zero]
  | succ j ih =>
    rw [Mseg_succ, T.eig, PMap.map_smul_real, ih (i + 1), smul_smul, Lam_succ]
    congr 2; ring

/-- The tilted map `P_i`. -/
def P (i : ℕ) : PMap 𝔄 :=
  ((PMap.conj (irt (T.f (i + 1)))).comp ((T.M i).comp (PMap.conj (rt (T.f i))))).smul
    (T.lam i)⁻¹ (inv_nonneg.mpr (T.lam_pos i).le)

lemma P_apply (i : ℕ) (Q : 𝔄) :
    T.P i Q = (T.lam i)⁻¹ • (irt (T.f (i + 1)) * T.M i (rt (T.f i) * Q * rt (T.f i)) *
      irt (T.f (i + 1))) := by
  simp only [P, PMap.smul_apply, PMap.comp_apply, PMap.conj_apply, star_rt, star_irt]

/-- (A1) gives unitality. -/
lemma P_one (i : ℕ) : T.P i 1 = 1 := by
  rw [P_apply, mul_one, rt_mul_rt (T.f_nonneg i), T.eig]
  rw [mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (T.lam_pos i).ne', one_smul]
  exact irt_mul_self_mul_irt (T.flb (i + 1))

/-- Tilted segments `P^{(i,j)}`. -/
def Pseg : ℕ → ℕ → PMap 𝔄
  | _, 0 => PMap.id
  | i, j + 1 => (Pseg (i + 1) j).comp (T.P i)

lemma Pseg_zero (i : ℕ) (X : 𝔄) : T.Pseg i 0 X = X := rfl

lemma Pseg_succ (i j : ℕ) (X : 𝔄) : T.Pseg i (j + 1) X = T.Pseg (i + 1) j (T.P i X) := rfl

lemma Pseg_one (i j : ℕ) : T.Pseg i j 1 = 1 := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => rw [Pseg_succ, P_one, ih]

/-- Closed form: `P^{(i,j)}(Q) = Λ^{-1} f_{i+j}^{-1/2} 𝓜^{(i,j)}(f_i^{1/2} Q f_i^{1/2}) f_{i+j}^{-1/2}`. -/
lemma Pseg_formula (i j : ℕ) (Q : 𝔄) :
    T.Pseg i j Q = (T.Lam i j)⁻¹ • (irt (T.f (i + j)) *
      T.Mseg i j (rt (T.f i) * Q * rt (T.f i)) * irt (T.f (i + j))) := by
  induction j generalizing i Q with
  | zero =>
    simp only [Pseg_zero, Lam_zero, inv_one, one_smul, Mseg_zero, add_zero]
    rw [show irt (T.f i) * (rt (T.f i) * Q * rt (T.f i)) * irt (T.f i) =
      (irt (T.f i) * rt (T.f i)) * Q * (rt (T.f i) * irt (T.f i)) by noncomm_ring,
      irt_mul_rt (T.flb i), rt_mul_irt (T.flb i), one_mul, mul_one]
  | succ j ih =>
    rw [Pseg_succ, ih (i + 1), P_apply]
    have hidx : i + 1 + j = i + (j + 1) := by ring
    rw [hidx]
    have hin : rt (T.f (i + 1)) * ((T.lam i)⁻¹ • (irt (T.f (i + 1)) *
        T.M i (rt (T.f i) * Q * rt (T.f i)) * irt (T.f (i + 1)))) * rt (T.f (i + 1)) =
        (T.lam i)⁻¹ • T.M i (rt (T.f i) * Q * rt (T.f i)) := by
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      rw [show rt (T.f (i + 1)) * (irt (T.f (i + 1)) * T.M i (rt (T.f i) * Q * rt (T.f i)) *
          irt (T.f (i + 1))) * rt (T.f (i + 1)) = (rt (T.f (i + 1)) * irt (T.f (i + 1))) *
          T.M i (rt (T.f i) * Q * rt (T.f i)) * (irt (T.f (i + 1)) * rt (T.f (i + 1))) by
          noncomm_ring, rt_mul_irt (T.flb _), irt_mul_rt (T.flb _), one_mul, mul_one]
    rw [hin, PMap.map_smul_real, ← Mseg_succ, Lam_succ, mul_inv, mul_smul_comm, smul_mul_assoc,
      smul_smul]
    ring_nf

/-! ### The segment bound -/

/-- `𝓜^{(i,j)}(𝟙) ≤ B Λ_{i,j}`. -/
lemma Mseg_one_le (i j : ℕ) : T.Mseg i j 1 ≤ sc (T.B * T.Lam i j) := by
  have h1 : (1 : 𝔄) ≤ (T.fm)⁻¹ • T.f i := by
    have := smul_mono (T.flb i).le (inv_nonneg.mpr T.fm_pos.le)
    rwa [smul_sc, inv_mul_cancel₀ T.fm_pos.ne', sc_one] at this
  have h2 := (T.Mseg i j).mono h1
  rw [PMap.map_smul_real, T.Mseg_f, smul_smul] at h2
  refine le_trans h2 ?_
  have := smul_mono (T.fub (i + j)) (by
    have := T.Lam_pos i j; have := T.fm_pos; positivity : 0 ≤ T.fm⁻¹ * T.Lam i j)
  rw [smul_sc] at this
  refine le_trans this (sc_le_sc (le_of_eq ?_))
  rw [B]; ring

lemma norm_Mseg_one (i j : ℕ) : ‖T.Mseg i j 1‖ ≤ T.B * T.Lam i j := by
  refine le_trans (norm_mono (T.Mseg i j).one_nonneg (T.Mseg_one_le i j)) (le_trans (norm_sc_le _) ?_)
  rw [abs_of_nonneg (mul_nonneg T.B_pos.le (T.Lam_pos i j).le)]

/-- Segment bound on self-adjoint elements. -/
lemma norm_Mseg_sa (i j : ℕ) {X : 𝔄} (hX : IsSelfAdjoint X) :
    ‖T.Mseg i j X‖ ≤ T.B * T.Lam i j * ‖X‖ :=
  le_trans ((T.Mseg i j).norm_le_sa hX) (by gcongr; exact T.norm_Mseg_one i j)

/-- Segment bound on all elements. -/
lemma norm_Mseg (i j : ℕ) (X : 𝔄) : ‖T.Mseg i j X‖ ≤ 2 * T.B * T.Lam i j * ‖X‖ := by
  refine le_trans ((T.Mseg i j).norm_le X) ?_
  have := T.norm_Mseg_one i j
  have := norm_nonneg X
  nlinarith

/-! ### The constant `d` -/

/-- `d = f₋ / (K² Λ₊ f₊)`. -/
def d : ℝ := T.fm / (K ^ 2 * T.Lp * T.fp)

lemma Lp_pos : 0 < T.Lp := by
  have := lt_of_lt_of_le (T.lam_pos 0) (T.lam_hi 0)
  exact pos_of_mul_pos_left this (C.Z_pos N).le

lemma d_pos (hK : 0 < K) : 0 < T.d := by
  unfold d; have := T.Lp_pos; have := T.fp_pos; have := T.fm_pos; positivity

/-- `d ≤ 1`, a consequence of the eigen-relation. -/
lemma d_le_one (hK : 0 < K) : T.d ≤ 1 := by
  have h1 : (T.fm) • T.M 0 1 ≤ T.M 0 (T.f 0) := by
    rw [← PMap.map_smul_real, ← sc_eq_smul]; exact (T.M 0).mono (T.flb 0).le
  have h2 := (QBPType.Lmap_one_bounds (C := C) (N := N) (T.q 0).dΨ).1
  have h3 : sc (T.fm * ((K ^ 2)⁻¹ * C.Z N)) ≤ T.M 0 (T.f 0) := by
    refine le_trans ?_ h1
    rw [← smul_sc]; exact smul_mono h2 T.fm_pos.le
  rw [T.eig] at h3
  have h4 : T.lam 0 • T.f 1 ≤ sc (T.lam 0 * T.fp) := by
    rw [← smul_sc]; exact smul_mono (T.fub 1) (T.lam_pos 0).le
  have h5 := sc_le_sc_iff.mp (le_trans h3 h4)
  have h6 := T.lam_hi 0
  have hZ := C.Z_pos N
  unfold d
  rw [div_le_one (by have := T.Lp_pos; have := T.fp_pos; positivity)]
  have : T.fm * ((K ^ 2)⁻¹ * C.Z N) ≤ T.Lp * C.Z N * T.fp := by
    nlinarith [T.fp_pos]
  have hK2 : 0 < K ^ 2 := by positivity
  have : T.fm * C.Z N ≤ K ^ 2 * T.Lp * T.fp * C.Z N := by
    have e : T.fm * ((K ^ 2)⁻¹ * C.Z N) * K ^ 2 = T.fm * C.Z N := by field_simp
    nlinarith
  nlinarith

end Tilt

end QTO
