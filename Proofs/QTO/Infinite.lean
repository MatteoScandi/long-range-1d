import QTO.ThermoLimit

/-!
# Independence of `N` and the translation-invariant extension

* `ρ_H` does not depend on `N` (both are `lim_a ω^{[1,a]}`).
* For every `Y`, `k ↦ ω^ℕ(T_k Y)` converges along each residue class mod `N`: by the decoupling
  estimate and `ρ_H ∘ L^n = μ^n ρ_H`,

    `|ω^ℕ(T_{k+nN} Y) − ω^ℕ(μ^{-n}L^n(𝟙) T_k Y)| ≤ 32 K² D⁶ S_N(k) ‖Y‖`,

  and `μ^{-n}L^n(𝟙) → h_N` by Thm. loc3. Applying this with two coprime admissible lengths
  (`N` and `N+1`) and the Chinese remainder theorem, the full sequence converges.
* The limit `ω^ℤ(Y) = lim_k ω^ℕ(T_k Y)` is a state with `ω^ℤ ∘ T_1 = ω^ℤ`.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]
variable {C : Chain 𝔄}

lemma tendsto_lin (r : ℕ) {c : ℕ} (hc : 0 < c) : Tendsto (fun j => r + j * c) atTop atTop :=
  tendsto_atTop_mono (fun j => show id j ≤ r + j * c by simp only [id]; nlinarith) tendsto_id

/-- **Independence of `N`.** -/
theorem rhoH_indep {G : Gibbs C} {N ℓ N' ℓ' : ℕ} {K K' : ℝ} {Ξ Ξ' : ℕ → ℝ}
    {q : QBPType C N ℓ K Ξ} {q' : QBPType C N' ℓ' K' Ξ'}
    (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS) (hS' : Standing Ξ' N' ℓ' K') (hTH' : q'.Thresh hS')
    (H : Hastings G q) (H' : Hastings G q') (Q : 𝔄) :
    q.rhoH hS hTH Q = q'.rhoH hS' hTH' Q :=
  tendsto_nhds_unique (H.omega_tendsto hS hTH Q) (H'.omega_tendsto hS' hTH' Q)

namespace QBPType

variable {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}
variable (q : QBPType C N ℓ K Ξ) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
include hS hTH

/-- Decoupling for the eigenstate. -/
lemma rhoH_decouple (k n : ℕ) (Y : 𝔄) :
    ‖q.rhoH hS hTH (C.T (k + n * N) Y) -
      q.rhoH hS hTH ((q.mu ^ n)⁻¹ • q.Lit n 1 * C.T k Y)‖ ≤
      32 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N k * ‖Y‖ := by
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  set T := q.hTilt hS hTH
  have hdec := T.decouple hS 0 n k 1 Y
  rw [q.Mseg_eq_Lit T (fun _ => rfl), q.Mseg_eq_Lit T (fun _ => rfl), one_mul, norm_one, one_mul,
    q.hTilt_Lam, q.hTilt_B] at hdec
  have hLm : T.Lm = (K ^ 2 * Dc K ^ 2)⁻¹ := rfl
  rw [hLm] at hdec
  set ρf := (q.rhoHf hS hTH).toLin
  have e1 : q.rhoH hS hTH (C.T (k + n * N) Y) =
      (q.mu ^ n)⁻¹ * q.rhoH hS hTH (q.Lit n (C.T (k + n * N) Y)) := by
    have hμc : (q.mu : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hμ.ne')
    rw [q.rhoH_Lit hS hTH]; push_cast; field_simp
  have e2 : q.rhoH hS hTH ((q.mu ^ n)⁻¹ • q.Lit n 1 * C.T k Y) =
      (q.mu ^ n)⁻¹ * q.rhoH hS hTH (q.Lit n 1 * C.T k Y) := by
    rw [smul_mul_assoc, ← Complex.coe_smul, q.rhoH_smul]
  have e3 : q.rhoH hS hTH (q.Lit n (C.T (k + n * N) Y)) - q.rhoH hS hTH (q.Lit n 1 * C.T k Y) =
      q.rhoH hS hTH (q.Lit n (C.T (k + n * N) Y) - q.Lit n 1 * C.T k Y) :=
    (ρf.map_sub _ _).symm
  rw [e1, e2, ← mul_sub, e3, norm_mul]
  have hb := q.norm_rhoH_le hS hTH (q.Lit n (C.T (k + n * N) Y) - q.Lit n 1 * C.T k Y)
  have hS0 := hS.tail.S_nonneg k
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ‖q.rhoH hS hTH (q.Lit n (C.T (k + n * N) Y) - q.Lit n 1 * C.T k Y)‖
      ≤ 2 * (16 * (Dc K ^ 2) ^ 2 / (K ^ 2 * Dc K ^ 2)⁻¹ * Ssum Ξ N k * q.mu ^ n * ‖Y‖) := by
        linarith
    _ = q.mu ^ n * (32 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N k * ‖Y‖) := by field_simp; ring

/-- **Convergence along residue classes.** -/
theorem residue_tendsto (r : ℕ) (Y : 𝔄) :
    ∃ L, Tendsto (fun j => q.rhoH hS hTH (C.T (r + j * N) Y)) atTop (𝓝 L) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  set s := fun j => q.rhoH hS hTH (C.T (r + j * N) Y)
  set cst := 32 * K ^ 2 * Dc K ^ 6
  -- `b_k = ρ_H(h_N T_k Y)` is the limit of the decoupled terms
  have hb : ∀ k, Tendsto (fun n => q.rhoH hS hTH ((q.mu ^ n)⁻¹ • q.Lit n 1 * C.T k Y)) atTop
      (𝓝 (q.rhoH hS hTH (q.hN hS hTH * C.T k Y))) := by
    intro k
    have h := q.loc3 hS hTH 1
    rw [q.rhoH_one hS hTH, one_smul] at h
    exact ((q.rhoH_continuous hS hTH).tendsto _).comp
      (((continuous_id.mul continuous_const : Continuous fun X : 𝔄 => X * C.T k Y).tendsto _).comp h)
  have hδ : Tendsto (fun J => cst * Ssum Ξ N (r + J * N) * ‖Y‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J => r + J * N) atTop atTop :=
      tendsto_lin _ hN
    simpa using ((hS.tail.S_tendsto hN).comp h1).const_mul cst |>.mul_const ‖Y‖
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨J, hJ⟩ := (hδ.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).exists
  set k := r + J * N
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp (hb k) (ε / 4) (by positivity)
  have hclose : ∀ n ≥ n0, dist (s (J + n)) (q.rhoH hS hTH (q.hN hS hTH * C.T k Y)) < ε / 2 := by
    intro n hn
    have h1 := q.rhoH_decouple hS hTH k n Y
    have h2 := hn0 n hn
    have e : r + (J + n) * N = k + n * N := by simp only [k]; ring
    simp only [s, e]
    rw [dist_eq_norm] at h2 ⊢
    calc _ ≤ ‖q.rhoH hS hTH (C.T (k + n * N) Y) - q.rhoH hS hTH ((q.mu ^ n)⁻¹ • q.Lit n 1 * C.T k Y)‖ +
          ‖q.rhoH hS hTH ((q.mu ^ n)⁻¹ • q.Lit n 1 * C.T k Y) -
            q.rhoH hS hTH (q.hN hS hTH * C.T k Y)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 := by have : cst * Ssum Ξ N k * ‖Y‖ < ε / 4 := hJ; linarith
  refine ⟨J + n0, fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 := hclose (n0 + n) (by omega)
  have h2 := hclose n0 le_rfl
  rw [← add_assoc] at h1
  calc dist (s (J + n0 + n)) (s (J + n0)) ≤ _ := dist_triangle_right _ _ _
    _ < ε := by linarith

end QBPType

/-- Sequences converging along every residue class mod `N` and mod `N+1` converge
(`k = r(N+1)` lies in the class of `r` mod `N` and of `0` mod `N+1`). -/
lemma tendsto_of_residues (a : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (h1 : ∀ r, ∃ L, Tendsto (fun j => a (r + j * N)) atTop (𝓝 L))
    (h2 : ∃ L, Tendsto (fun j => a (j * (N + 1))) atTop (𝓝 L)) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  choose L hL using h1
  obtain ⟨L0, hL0⟩ := h2
  have heq : ∀ r, L r = L0 := by
    intro r
    have s1 : Tendsto (fun j => r + j * (N + 1)) atTop atTop :=
      tendsto_lin _ (by omega)
    have s2 : Tendsto (fun j => r + j * N) atTop atTop :=
      tendsto_lin _ hN
    have t1 := (hL r).comp s1
    have t2 := hL0.comp s2
    have e : (fun j => a (r + j * N)) ∘ (fun j => r + j * (N + 1)) =
        (fun j => a (j * (N + 1))) ∘ (fun j => r + j * N) := by
      funext j; simp only [Function.comp_apply]; congr 1; ring
    rw [e] at t1
    exact tendsto_nhds_unique t1 t2
  refine ⟨L0, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hJ : ∀ r, ∃ J, ∀ j ≥ J, dist (a (r + j * N)) L0 < ε := fun r =>
    Metric.tendsto_atTop.mp (heq r ▸ hL r) ε hε
  choose J hJ using hJ
  refine ⟨(∑ r ∈ range N, J r) * N, fun k hk => ?_⟩
  have hk' : k % N + k / N * N = k := by rw [mul_comm]; exact Nat.mod_add_div k N
  rw [← hk']
  apply hJ
  have hJr : J (k % N) ≤ ∑ r ∈ range N, J r :=
    single_le_sum (f := J) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.mod_lt k hN))
  have : (∑ r ∈ range N, J r) ≤ k / N := (Nat.le_div_iff_mul_le hN).mpr hk
  omega

/-- **Thm. thermodynamic-limit (i), two-sided extension.** If `N` and `N+1` are both admissible,
`ω^ℤ(Y) = lim_k ω^ℕ(T_k Y)` exists for every `Y`, and `ω^ℤ` is a translation-invariant state. -/
theorem omega_Z {G : Gibbs C} {N ℓ ℓ' : ℕ} {K K' : ℝ} {Ξ Ξ' : ℕ → ℝ}
    {q : QBPType C N ℓ K Ξ} {q' : QBPType C (N + 1) ℓ' K' Ξ'}
    (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)
    (hS' : Standing Ξ' (N + 1) ℓ' K') (hTH' : q'.Thresh hS')
    (H : Hastings G q) (H' : Hastings G q') :
    ∃ ωZ : PosFun 𝔄, ωZ 1 = 1 ∧
      (∀ Y, Tendsto (fun k => q.rhoH hS hTH (C.T k Y)) atTop (𝓝 (ωZ Y))) ∧
      (∀ Y, ωZ (C.T 1 Y) = ωZ Y) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hconv : ∀ Y, ∃ L, Tendsto (fun k => q.rhoH hS hTH (C.T k Y)) atTop (𝓝 L) := by
    intro Y
    apply tendsto_of_residues _ hN (fun r => q.residue_tendsto hS hTH r Y)
    obtain ⟨L, hL⟩ := q'.residue_tendsto hS' hTH' 0 Y
    refine ⟨L, hL.congr fun j => ?_⟩
    rw [zero_add, rhoH_indep hS' hTH' hS hTH H' H]
  choose ω hω using hconv
  set ρ := q.rhoHf hS hTH
  have hadd : ∀ X Y, ω (X + Y) = ω X + ω Y := by
    intro X Y
    refine tendsto_nhds_unique (hω (X + Y)) ?_
    refine ((hω X).add (hω Y)).congr fun k => ?_
    rw [map_add]; exact (ρ.toLin.map_add _ _).symm
  have hsmul : ∀ (c : ℂ) X, ω (c • X) = c * ω X := by
    intro c X
    refine tendsto_nhds_unique (hω (c • X)) ?_
    refine ((hω X).const_mul c).congr fun k => ?_
    rw [map_smul]; exact (ρ.toLin.map_smul _ _).symm
  have hpos : ∀ X : 𝔄, 0 ≤ X → ∃ r : ℝ, 0 ≤ r ∧ ω X = r := by
    intro X hX
    have hre : ∀ k, ∃ r : ℝ, 0 ≤ r ∧ q.rhoH hS hTH (C.T k X) = r := fun k =>
      q.rhoH_nonneg hS hTH (by
        have : C.T k X = C.T k (star (CFC.sqrt X) * CFC.sqrt X) := by
          rw [(CFC.sqrt_nonneg X).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self X hX]
        rw [this, map_mul, map_star]; exact star_mul_self_nonneg _)
    choose r hr0 hr using hre
    have hcl : IsClosed {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = r} := by
      have : {z : ℂ | ∃ r : ℝ, 0 ≤ r ∧ z = r} = {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
        ext z; constructor
        · rintro ⟨r, hr, rfl⟩; simp [hr]
        · rintro ⟨h1, h2⟩; exact ⟨z.re, h1, Complex.ext (by simp) (by simp [h2])⟩
      rw [this]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    exact hcl.mem_of_tendsto (hω X) (Eventually.of_forall fun k => ⟨r k, hr0 k, hr k⟩)
  refine ⟨⟨⟨⟨ω, hadd⟩, hsmul⟩, hpos⟩, ?_, hω, ?_⟩
  · refine tendsto_nhds_unique (hω 1) ?_
    simp only [map_one]; rw [q.rhoH_one hS hTH]; exact tendsto_const_nhds
  · intro Y
    change ω (C.T 1 Y) = ω Y
    refine tendsto_nhds_unique (hω (C.T 1 Y)) ?_
    have := (hω Y).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [C.T_add]
end QTO
