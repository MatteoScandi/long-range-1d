import QTO.FixedPoint

/-!
# Convergence of the tilted products to a state

Let `𝒫` be a tilted family satisfying the threshold hypothesis. For every `Q ∈ 𝒜_ℕ` the products
`𝒫^{(0,n)} Q` converge in norm to a multiple of the identity, `ρ(Q) 𝟙`. The functional `ρ` is a
state. No compactness is used: for self-adjoint `Q` the sequence is Cauchy with modulus
`osc(𝒫^{(0,n)} Q)`, because unital positive maps move an element by at most its spectral diameter.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- A unital positive map moves a self-adjoint element by at most its spectral diameter. -/
lemma PMap.norm_sub_le_osc (F : PMap 𝔄) (hF : F 1 = 1) {X : 𝔄} (hX : IsSelfAdjoint X) :
    ‖F X - X‖ ≤ osc X := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨c, hc⟩ := exists_center hX (by positivity : 0 < ε / 4)
  have hXc : IsSelfAdjoint (X - sc c) := hX.sub (sc_isSelfAdjoint c)
  have e : F X - X = F (X - sc c) - (X - sc c) := by
    rw [F.map_sub, F.map_sc, hF, ← sc_eq_smul]; abel
  have h1 : ‖F (X - sc c)‖ ≤ ‖X - sc c‖ := by
    have := F.norm_le_sa hXc; rwa [hF, norm_one, one_mul] at this
  rw [e]
  calc ‖F (X - sc c) - (X - sc c)‖ ≤ ‖F (X - sc c)‖ + ‖X - sc c‖ := norm_sub_le _ _
    _ ≤ 2 * (osc X / 2 + ε / 4) := by linarith
    _ < osc X + ε := by linarith

namespace Tilt

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (T : Tilt C N ℓ K Ξ)

lemma Pseg_sc (i j : ℕ) (r : ℝ) : T.Pseg i j (sc r) = sc r := by
  rw [PMap.map_sc, Pseg_one, ← sc_eq_smul]

/-- The threshold hypothesis of the abstract contraction lemma. -/
def Thr : Prop := 2 * T.Eerr + 2 * T.gam (N - ℓ - 1) < T.d

variable (hS : Standing Ξ N ℓ K)
include hS

/-- Spectral diameters of `𝒫^{(0,n)} Q` tend to zero for every self-adjoint `Q`. -/
lemma osc_tendsto (hTH : T.Thr) {Q : 𝔄} (hQ : IsSelfAdjoint Q) :
    Tendsto (fun n => osc (T.Pseg 0 n Q)) atTop (𝓝 0) := by
  set s : ℝ := (‖Q‖ + 1)⁻¹
  have hs : 0 < s := inv_pos.mpr (by positivity)
  set Q' : 𝔄 := s • Q
  have hQ' : IsSelfAdjoint Q' := (IsSelfAdjoint.all s).smul hQ
  have hnQ' : ‖Q'‖ ≤ 1 := by
    simp only [Q', norm_smul, Real.norm_of_nonneg hs.le, s]
    rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have hdec := T.osc_decay hS hTH (fun k => C.lnorm k Q') (C.lnorm_tendsto Q') {Q'} (by
    rintro _ rfl
    exact ⟨hQ', by linarith [osc_le_two_norm hQ'], fun k => le_rfl⟩)
  -- `osc(𝒫 Q) = s⁻¹ osc(𝒫 Q')` is not needed: bound `osc(𝒫 Q)` through `osc(𝒫 Q')`.
  have hrel : ∀ n, osc (T.Pseg 0 n Q) ≤ s⁻¹ * osc (T.Pseg 0 n Q') := by
    intro n
    have hY : IsSelfAdjoint (T.Pseg 0 n Q') := (T.Pseg 0 n).sa hQ'
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨a, h1, h2⟩ := exists_osc_lt hY (by positivity : 0 < s * ε / 2)
    have e : T.Pseg 0 n Q = s⁻¹ • T.Pseg 0 n Q' := by
      simp only [Q', PMap.map_smul_real, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have h1' := smul_mono h1 (inv_nonneg.mpr hs.le)
    have h2' := smul_mono h2 (inv_nonneg.mpr hs.le)
    rw [smul_sc, ← e] at h1' h2'
    have := osc_le h1' h2'
    have hsε : s⁻¹ * (s * ε / 2) = ε / 2 := by field_simp
    calc osc (T.Pseg 0 n Q) ≤ s⁻¹ * (a + osc (T.Pseg 0 n Q') + s * ε / 2) - s⁻¹ * a := this
      _ = s⁻¹ * osc (T.Pseg 0 n Q') + ε / 2 := by rw [← hsε]; ring
      _ < _ := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, hn0⟩ := hdec (s * ε / 2) (by positivity)
  refine ⟨n0, fun n hn => ?_⟩
  have hnn := osc_nonneg _ ((T.Pseg 0 n).sa hQ)
  have := hrel n
  have h2 := hn0 n hn Q' rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have : s⁻¹ * osc (T.Pseg 0 n Q') ≤ s⁻¹ * (s * ε / 2) :=
    mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hs.le)
  have hsε : s⁻¹ * (s * ε / 2) = ε / 2 := by field_simp
  linarith

/-- Self-adjoint case: convergence to a fixed point of `𝔼_∅`. -/
lemma Pseg_tendsto_sa (hTH : T.Thr) {Q : 𝔄} (hQ : IsSelfAdjoint Q) :
    ∃ R : 𝔄, Tendsto (fun n => T.Pseg 0 n Q) atTop (𝓝 R) ∧ C.E 0 R = R := by
  have hosc := T.osc_tendsto hS hTH hQ
  have hsa : ∀ n, IsSelfAdjoint (T.Pseg 0 n Q) := fun n => (T.Pseg 0 n).sa hQ
  have hcau : CauchySeq (fun n => T.Pseg 0 n Q) := by
    refine cauchySeq_of_le_tendsto_0' _ (fun n m hnm => ?_) hosc
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [dist_comm, dist_eq_norm, T.Pseg_add, zero_add]
    exact (T.Pseg n j).norm_sub_le_osc (T.Pseg_one n j) (hsa n)
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨R, hR, ?_⟩
  have hE : Continuous (C.E 0) := (C.E 0).continuous
  have h1 : Tendsto (fun n => C.E 0 (T.Pseg 0 n Q) - T.Pseg 0 n Q) atTop (𝓝 (C.E 0 R - R)) :=
    ((hE.tendsto R).comp hR).sub hR
  have h2 : Tendsto (fun n => C.E 0 (T.Pseg 0 n Q) - T.Pseg 0 n Q) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (C.E 0).norm_sub_le_osc (C.E_one 0) (hsa n)) hosc
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

/-- The limiting state `ρ(Q) = tr(lim 𝒫^{(0,n)} Q)`. -/
def rho (Q : 𝔄) : ℂ := C.tr (limUnder atTop fun n => T.Pseg 0 n Q)

omit hS in
lemma tendsto_of_E0 {u : ℕ → 𝔄} {R : 𝔄} (hu : Tendsto u atTop (𝓝 R)) (hR : C.E 0 R = R) :
    Tendsto u atTop (𝓝 (C.tr (limUnder atTop u) • (1 : 𝔄))) := by
  rw [hu.limUnder_eq, ← C.E_zero, hR]; exact hu

/-- **Convergence to the state.** `𝒫^{(0,n)} Q → ρ(Q) 𝟙` for every `Q ∈ 𝒜_ℕ`. -/
theorem Pseg_tendsto (hTH : T.Thr) (Q : 𝔄) :
    Tendsto (fun n => T.Pseg 0 n Q) atTop (𝓝 (T.rho Q • (1 : 𝔄))) := by
  obtain ⟨a, b, ha, hb, -, -, rfl⟩ := PMap.re_im Q
  obtain ⟨Ra, hRa, hEa⟩ := T.Pseg_tendsto_sa hS hTH ha
  obtain ⟨Rb, hRb, hEb⟩ := T.Pseg_tendsto_sa hS hTH hb
  have h : Tendsto (fun n => T.Pseg 0 n (a + Complex.I • b)) atTop (𝓝 (Ra + Complex.I • Rb)) := by
    simp only [PMap.map_add, PMap.map_smul]
    exact hRa.add (hRb.const_smul _)
  apply tendsto_of_E0 h
  rw [PMap.map_add, PMap.map_smul, hEa, hEb]

/-- `ρ` is linear, positive and normalised. -/
lemma rho_add (hTH : T.Thr) (X Y : 𝔄) : T.rho (X + Y) = T.rho X + T.rho Y := by
  have h := (T.Pseg_tendsto hS hTH X).add (T.Pseg_tendsto hS hTH Y)
  simp only [← PMap.map_add] at h
  have := tendsto_nhds_unique (T.Pseg_tendsto hS hTH (X + Y)) h
  rw [← add_smul] at this
  exact smul_left_injective ℂ one_ne_zero this

lemma rho_smul (hTH : T.Thr) (c : ℂ) (X : 𝔄) : T.rho (c • X) = c * T.rho X := by
  have h := (T.Pseg_tendsto hS hTH X).const_smul c
  simp only [← PMap.map_smul] at h
  have := tendsto_nhds_unique (T.Pseg_tendsto hS hTH (c • X)) h
  rw [smul_smul] at this
  exact smul_left_injective ℂ one_ne_zero this

lemma rho_one (hTH : T.Thr) : T.rho 1 = 1 := by
  have h := T.Pseg_tendsto hS hTH 1
  simp only [Pseg_one] at h
  have h1 := tendsto_nhds_unique tendsto_const_nhds h
  have h2 : (T.rho 1) • (1 : 𝔄) = (1 : ℂ) • (1 : 𝔄) := by rw [one_smul]; exact h1.symm
  exact smul_left_injective ℂ one_ne_zero h2

/-- Order bounds pass to the limit: `a ≤ Q ≤ b` gives `a ≤ ρ(Q) ≤ b` (with `ρ(Q)` real). -/
lemma rho_bounds (hTH : T.Thr) {Q : 𝔄} {a b : ℝ} (h1 : sc a ≤ Q) (h2 : Q ≤ sc b) :
    ∃ r : ℝ, T.rho Q = r ∧ a ≤ r ∧ r ≤ b := by
  have hQ : IsSelfAdjoint Q := by
    have : IsSelfAdjoint (Q - sc a) := (sub_nonneg.mpr h1).isSelfAdjoint
    simpa using this.add (sc_isSelfAdjoint a)
  have ht := T.Pseg_tendsto hS hTH Q
  have hc1 : ∀ n, sc a ≤ T.Pseg 0 n Q := fun n => by
    have := (T.Pseg 0 n).mono h1; rwa [Pseg_sc] at this
  have hc2 : ∀ n, T.Pseg 0 n Q ≤ sc b := fun n => by
    have := (T.Pseg 0 n).mono h2; rwa [Pseg_sc] at this
  have hcl1 : IsClosed {X : 𝔄 | sc a ≤ X} := by
    have : {X : 𝔄 | sc a ≤ X} = (fun X => X - sc a) ⁻¹' {X | 0 ≤ X} := by
      ext X; simp [sub_nonneg]
    rw [this]; exact CStarAlgebra.isClosed_nonneg.preimage (continuous_id.sub continuous_const)
  have hcl2 : IsClosed {X : 𝔄 | X ≤ sc b} := by
    have : {X : 𝔄 | X ≤ sc b} = (fun X => sc b - X) ⁻¹' {X | 0 ≤ X} := by
      ext X; simp [sub_nonneg]
    rw [this]; exact CStarAlgebra.isClosed_nonneg.preimage (continuous_const.sub continuous_id)
  have l1 : sc a ≤ T.rho Q • (1 : 𝔄) := hcl1.mem_of_tendsto ht (Eventually.of_forall hc1)
  have l2 : T.rho Q • (1 : 𝔄) ≤ sc b := hcl2.mem_of_tendsto ht (Eventually.of_forall hc2)
  -- `ρ(Q) 𝟙` is self-adjoint, hence `ρ(Q)` is real
  have hsa : IsSelfAdjoint (T.rho Q • (1 : 𝔄)) := by
    have : IsSelfAdjoint (T.rho Q • (1 : 𝔄) - sc a) := (sub_nonneg.mpr l1).isSelfAdjoint
    simpa using this.add (sc_isSelfAdjoint a)
  have hreal : star (T.rho Q) = T.rho Q := by
    have := hsa.star_eq
    rw [star_smul, star_one] at this
    exact smul_left_injective ℂ one_ne_zero this
  have hr : T.rho Q = ((T.rho Q).re : ℂ) := (Complex.conj_eq_iff_re.mp hreal).symm
  refine ⟨(T.rho Q).re, hr, ?_, ?_⟩
  · have e : T.rho Q • (1 : 𝔄) = sc (T.rho Q).re := by
      rw [sc_eq_smul, ← Complex.coe_smul]; exact congrArg (· • (1 : 𝔄)) hr
    rw [e] at l1; exact sc_le_sc_iff.mp l1
  · have e : T.rho Q • (1 : 𝔄) = sc (T.rho Q).re := by
      rw [sc_eq_smul, ← Complex.coe_smul]; exact congrArg (· • (1 : 𝔄)) hr
    rw [e] at l2; exact sc_le_sc_iff.mp l2

end Tilt

end QTO
