import QTO.Fbeta

/-!
# The QBP layer (Lemma QBPprop and Lemma transferOp)

**Generators.** For a dynamics `τ_t` (isometric `⋆`-automorphisms, strongly continuous) the QBP
generator of `V` is `φ(V) = ∫ f_β(t) τ_t(V) dt`. Since `f_β` is a probability density,

* `‖φ(V)‖ ≤ ‖V‖`                                                    (QBPprop 1);
* `‖φ¹(V₁) − φ²(V₂)‖ ≤ ∫ f_β(t) P(t) dt` whenever `‖τ¹_t V₁ − τ²_t V₂‖ ≤ P(t)`;
* `‖φ(V) − 𝔼 φ(V)‖ ≤ ∫ f_β(t) P(t) dt` whenever `‖τ_t V − 𝔼 τ_t V‖ ≤ P(t)` (`𝔼` any conditional
  expectation of the chain).                                          (QBPprop 2–3, via LR)

The Lieb–Robinson input enters only through the profile `P` (for instance from the LR
certificates `LiebRobinson`, `PowerLaw`, `TwoBody`).

**Assembly.** Flows with generators bounded by `G` give dressing operators with `K = e^G`; generator
differences `δ` give operator differences `δ e^{2G}` (`TOE`). Hence a family of flows with the
locality structure of QBPprop 3 is a map of QBP type with `Ξ = 2K e^{2G} δ`, and finite-volume
flows give the boundary error of `Hastings` with `ε = 2K e^{2G} δ_fin`.

**`D_n` sums.** `Σ_{u<n} R(x+u) ≤ min{n R(x), Σ_u R(x+u)}` for antitone summable `R ≥ 0`.
-/

open Set Filter Topology Real MeasureTheory Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

/-- A dynamics: isometric `⋆`-homomorphisms, strongly continuous in `t`. -/
structure Dyn (𝔄 : Type*) [CStarAlgebra 𝔄] where
  τ : ℝ → 𝔄 →⋆ₐ[ℂ] 𝔄
  norm_τ : ∀ t V, ‖τ t V‖ = ‖V‖
  cont : ∀ V, Continuous fun t => τ t V

namespace Dyn

variable (D : Dyn 𝔄) (β : ℝ)

/-- The QBP generator `φ(V) = ∫ f_β(t) τ_t(V) dt`. -/
def gen (V : 𝔄) : 𝔄 := ∫ t, fβ β t • D.τ t V

variable {β}

lemma integrable_gen (hβ : 0 < β) (V : 𝔄) : Integrable fun t => fβ β t • D.τ t V := by
  obtain ⟨hI, h0, -⟩ := fβ_prob hβ
  refine (hI.mul_const ‖V‖).mono' ((hI.aestronglyMeasurable.smul
    (D.cont V).aestronglyMeasurable)) (Eventually.of_forall fun t => ?_)
  rw [norm_smul, D.norm_τ, Real.norm_of_nonneg (h0 t)]

/-- **QBPprop 1 (generator).** `‖φ(V)‖ ≤ ‖V‖`. -/
theorem norm_gen_le (hβ : 0 < β) (V : 𝔄) : ‖D.gen β V‖ ≤ ‖V‖ := by
  obtain ⟨hI, h0, h1⟩ := fβ_prob hβ
  refine le_trans (norm_integral_le_of_norm_le (hI.mul_const ‖V‖)
    (Eventually.of_forall fun t => ?_)) ?_
  · rw [norm_smul, D.norm_τ, Real.norm_of_nonneg (h0 t)]
  · rw [integral_mul_const, h1, one_mul]

/-- **Generator differences.** -/
theorem norm_gen_sub_le (hβ : 0 < β) (D' : Dyn 𝔄) (V V' : 𝔄) {P : ℝ → ℝ}
    (hP : Integrable fun t => fβ β t * P t) (hle : ∀ t, ‖D.τ t V - D'.τ t V'‖ ≤ P t) :
    ‖D.gen β V - D'.gen β V'‖ ≤ ∫ t, fβ β t * P t := by
  obtain ⟨-, h0, -⟩ := fβ_prob hβ
  unfold gen
  rw [← integral_sub (D.integrable_gen hβ V) (D'.integrable_gen hβ V')]
  refine norm_integral_le_of_norm_le hP (Eventually.of_forall fun t => ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h0 t)]
  exact mul_le_mul_of_nonneg_left (hle t) (h0 t)

/-- Uniform version. -/
theorem norm_gen_sub_le_const (hβ : 0 < β) (D' : Dyn 𝔄) (V V' : 𝔄) {δ : ℝ}
    (hle : ∀ t, ‖D.τ t V - D'.τ t V'‖ ≤ δ) : ‖D.gen β V - D'.gen β V'‖ ≤ δ := by
  obtain ⟨hI, -, h1⟩ := fβ_prob hβ
  have := D.norm_gen_sub_le hβ D' V V' (P := fun _ => δ) (hI.mul_const δ) hle
  rwa [integral_mul_const, h1, one_mul] at this

/-- **Locality of the generator.** For a bounded `ℂ`-linear map `E` with `‖E X‖ ≤ ‖X‖`
(e.g. a conditional expectation of the chain), `‖φ(V) − E φ(V)‖ ≤ ∫ f_β P` whenever
`‖τ_t V − E τ_t V‖ ≤ P(t)`. -/
theorem norm_gen_sub_E_le (hβ : 0 < β) (E : 𝔄 →L[ℂ] 𝔄) (V : 𝔄) {P : ℝ → ℝ}
    (hP : Integrable fun t => fβ β t * P t) (hle : ∀ t, ‖D.τ t V - E (D.τ t V)‖ ≤ P t) :
    ‖D.gen β V - E (D.gen β V)‖ ≤ ∫ t, fβ β t * P t := by
  obtain ⟨-, h0, -⟩ := fβ_prob hβ
  have hcomm : E (D.gen β V) = ∫ t, fβ β t • E (D.τ t V) := by
    unfold gen
    rw [← E.integral_comp_comm (D.integrable_gen hβ V)]
    congr 1; ext t; rw [E.map_smul_of_tower]
  have hint2 : Integrable fun t => fβ β t • E (D.τ t V) := by
    have := E.integrable_comp (D.integrable_gen hβ V)
    refine this.congr (Eventually.of_forall fun t => ?_)
    exact E.map_smul_of_tower _ _
  rw [hcomm]
  unfold gen
  rw [← integral_sub (D.integrable_gen hβ V) hint2]
  refine norm_integral_le_of_norm_le hP (Eventually.of_forall fun t => ?_)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (h0 t)]
  exact mul_le_mul_of_nonneg_left (hle t) (h0 t)

end Dyn

/-- The conditional expectation `𝔼_{[1,k]}` as a continuous linear map. -/
def Chain.Eclm (C : Chain 𝔄) (k : ℕ) : 𝔄 →L[ℂ] 𝔄 :=
  (C.E k).toLin.mkContinuous 1 fun X => by rw [one_mul]; exact C.E_norm k X

/-! ### Assembly -/

namespace QBPType

variable {C : Chain 𝔄} {N ℓ : ℕ} {G : ℝ}

/-- **QBPprop ⟹ map of QBP type.** Flows `Φ_N`, `Φ^←_{N|ℓ}`, `Φ^→_{N|j}` with generators bounded
by `G`, endpoint operators in the prescribed local algebras, and generator differences bounded by
`δ(ℓ)` resp. `δ(j)`, define a map of QBP type with `K = e^G` and `Ξ = 2K e^{2G} δ`. -/
def ofFlows {g gl : ℝ → 𝔄} {gr : ℕ → ℝ → 𝔄} (F : Flow g) (Fl : Flow gl) (Fr : ∀ j, Flow (gr j))
    (hG : 0 ≤ G) (hg : ∀ t, ‖g t‖ ≤ G) (hgl : ∀ t, ‖gl t‖ ≤ G) (hgr : ∀ j t, ‖gr j t‖ ≤ G)
    (hl_mem : Fl.Φ 1 ∈ C.loc (Ici ((N : ℤ) - ℓ))) (hr_mem : ∀ j, (Fr j).Φ 1 ∈ C.loc (I1 (N + j)))
    (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    (hdl : ∀ t, ‖g t - gl t‖ ≤ δ ℓ) (hdr : ∀ j t, ‖g t - gr j t‖ ≤ δ j) :
    QBPType C N ℓ (exp G) (fun j => 2 * exp G * exp (2 * G) * δ j) where
  Ψ := F.Φ 1
  Ψl := Fl.Φ 1
  Ψr j := (Fr j).Φ 1
  dΨ := F.dress hg
  dΨl := Fl.dress hgl
  dΨr j := (Fr j).dress (hgr j)
  Ψl_mem := hl_mem
  Ψr_mem := hr_mem
  hl := by
    have := F.norm_sub_le Fl hG hg hgl (hδ ℓ) hdl
    have hK : 0 < 2 * exp G := by positivity
    rw [show 2 * exp G * exp (2 * G) * δ ℓ / (2 * exp G) = δ ℓ * exp (2 * G) by field_simp]
    exact this
  hr j := by
    have := F.norm_sub_le (Fr j) hG hg (hgr j) (hδ j) (hdr j)
    rw [show 2 * exp G * exp (2 * G) * δ j / (2 * exp G) = δ j * exp (2 * G) by field_simp]
    exact this

end QBPType

/-- **Lemma transferOp (boundary error).** If the finite-volume QBP operator `Φ_{(N,a+N)}` is the
endpoint of a flow whose generator differs from that of `Φ_N` by at most `δ(a)`, then
`‖L_{(N,a+N)} X − L_N X‖ ≤ 𝒵_N ε(a) ‖X‖` with `ε = 2K e^{2G} δ`. -/
theorem Lmap_close_of_flows {C : Chain 𝔄} {N : ℕ} {G : ℝ} {g g' : ℝ → 𝔄} (F : Flow g)
    (F' : Flow g') (hG : 0 ≤ G) (hg : ∀ t, ‖g t‖ ≤ G) (hg' : ∀ t, ‖g' t‖ ≤ G) {δ : ℝ}
    (hδ : 0 ≤ δ) (hd : ∀ t, ‖g' t - g t‖ ≤ δ) (X : 𝔄) :
    ‖C.Lmap N (F'.Φ 1) X - C.Lmap N (F.Φ 1) X‖ ≤ C.Z N * (2 * exp G * exp (2 * G) * δ) * ‖X‖ := by
  apply QBPType.norm_Lmap_sub_le (F'.dress hg') (F.dress hg) (exp_pos G)
  have := F'.norm_sub_le F hG hg' hg hδ hd
  rw [show 2 * exp G * exp (2 * G) * δ / (2 * exp G) = δ * exp (2 * G) by field_simp]
  exact this

/-! ### `D_n` sums -/

/-- `D_n(x) = Σ_{u<n} R(x+u) ≤ min{n R(x), Σ_u R(x+u)}`. -/
theorem Dn_le {R : ℕ → ℝ} (h0 : ∀ x, 0 ≤ R x) (hR : Antitone R) (hs : Summable R) (n x : ℕ) :
    ∑ u ∈ range n, R (x + u) ≤ n * R x ∧ ∑ u ∈ range n, R (x + u) ≤ ∑' u, R (x + u) := by
  constructor
  · calc ∑ u ∈ range n, R (x + u) ≤ ∑ _u ∈ range n, R x :=
          sum_le_sum fun u _ => hR (by omega)
      _ = n * R x := by rw [sum_const, card_range, nsmul_eq_mul]
  · have : Summable fun u => R (x + u) := by
      have := (summable_nat_add_iff x).mpr hs; simpa [add_comm] using this
    exact this.sum_le_tsum _ (fun u _ => h0 _)

end QTO
