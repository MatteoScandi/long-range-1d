/-
# Lemma `lemma:KP`: from the activity bound to the Kotecký–Preiss criterion

Polymers are non-empty connected sets of hyperedges (`Tree.Conn`).  Two polymers are
incompatible (`Inc`) when they coincide or their block supports overlap; this is the notion
of compatibility used in Eq. (polymerGasPF).

Assume the activity bound of Eq. (374), `|w(Γ)| ≤ ∏_{g∈Γ} ζ(g)`, and the per-block smallness
condition of Eq. (381), `∑_{g∋b} ζ(g) e^{2C|supp g|} ≤ C`.  Then (`KP_criterion`) the
Kotecký–Preiss criterion holds with `a(Γ) = C|supp Γ|`.  Moreover (`log_bound`) the polymer
partition function has a holomorphic logarithm bounded by `(3/2) C · #blocks`.

The proof follows the notes.
* The activity is bounded by `∏ ζ(g) e^{C|supp g|}` (`tw_le_prod`).
* The tree-sum induction (`Tree.Phi_le`) bounds the polymer sum at each block.
* The sum over polymers incompatible with `Γ₀` is bounded by the sum over the blocks of `Γ₀`.
-/
import Analytic.KP
import Analytic.TreeSum

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset Analytic.Tree Analytic.KP

namespace Analytic.Polymer

variable {V Ed : Type*} [DecidableEq V] [DecidableEq Ed] (sp : Ed → Finset V)

/-- Incompatibility of polymers: equal, or overlapping block supports. -/
def Inc (Γ Γ' : Finset Ed) : Prop := Γ = Γ' ∨ (supp sp Γ ∩ supp sp Γ').Nonempty

lemma inc_symm : Symmetric (Inc sp) := by
  rintro Γ Γ' (h | h)
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [inter_comm])

lemma inc_refl (Γ : Finset Ed) : Inc sp Γ Γ := Or.inl rfl

open Classical in
/-- Polymers built from the hyperedges of `𝓔`. -/
noncomputable def Pol (𝓔 : Finset Ed) : Finset (Finset Ed) :=
  𝓔.powerset.filter fun Γ => Γ.Nonempty ∧ Conn sp Γ

/-- `a(Γ) = C |supp Γ|`. -/
def aw (C : ℝ) (Γ : Finset Ed) : ℝ := C * (supp sp Γ).card

variable {sp}

lemma card_supp_le (Γ : Finset Ed) : ((supp sp Γ).card : ℝ) ≤ ∑ g ∈ Γ, ((sp g).card : ℝ) := by
  exact_mod_cast card_biUnion_le

lemma supp_nonempty (hsp : ∀ g, (sp g).Nonempty) {Γ : Finset Ed} (hΓ : Γ.Nonempty) :
    (supp sp Γ).Nonempty := by
  obtain ⟨g, hg⟩ := hΓ
  obtain ⟨b, hb⟩ := hsp g
  exact ⟨b, mem_biUnion.2 ⟨g, hg, hb⟩⟩

/-- `|w(Γ)| e^{C|supp Γ|} ≤ ∏_{g∈Γ} ζ(g) e^{C|supp g|}`. -/
lemma tw_le_prod {C : ℝ} (hC : 0 ≤ C) {ζ : Ed → ℝ} {w : Finset Ed → ℂ} {Γ : Finset Ed}
    (hw : ‖w Γ‖ ≤ ∏ g ∈ Γ, ζ g) :
    tw w (aw sp C) Γ ≤ ∏ g ∈ Γ, (ζ g * Real.exp (C * (sp g).card)) := by
  rw [prod_mul_distrib, ← Real.exp_sum, tw, aw]
  refine mul_le_mul hw (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    ((norm_nonneg _).trans hw)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (card_supp_le Γ) hC

open Classical in
/-- Per-block bound on the activities (consequence of Eq. (381)). -/
theorem block_sum_le {𝓔 : Finset Ed} {ζ : Ed → ℝ} (hζ : ∀ g, 0 ≤ ζ g) {C : ℝ} (hC : 0 ≤ C)
    {w : Finset Ed → ℂ} (hw : ∀ Γ ∈ Pol sp 𝓔, ‖w Γ‖ ≤ ∏ g ∈ Γ, ζ g)
    (hyp : ∀ b, ∑ g ∈ 𝓔.filter (fun g => b ∈ sp g), ζ g * Real.exp (2 * C * (sp g).card) ≤ C)
    (b : V) :
    ∑ Γ ∈ (Pol sp 𝓔).filter (fun Γ => b ∈ supp sp Γ), tw w (aw sp C) Γ ≤ C := by
  set x : Ed → ℝ := fun g => ζ g * Real.exp (C * (sp g).card)
  have hx : ∀ g, 0 ≤ x g := fun g => mul_nonneg (hζ g) (Real.exp_pos _).le
  have hyp' : ∀ b, ∑ g ∈ 𝓔.filter (fun g => b ∈ sp g), x g * Real.exp (C * (sp g).card) ≤ C := by
    intro b
    refine le_of_eq_of_le (sum_congr rfl fun g _ => ?_) (hyp b)
    simp only [x, mul_assoc, ← Real.exp_add]; ring_nf
  have hPhi := Phi_le (sp := sp) hx 𝓔 hyp' 𝓔 le_rfl b
  refine le_trans ?_ hPhi
  unfold Phi
  have hset : (Pol sp 𝓔).filter (fun Γ => b ∈ supp sp Γ) =
      𝓔.powerset.filter (fun Γ => Γ.Nonempty ∧ Conn sp Γ ∧ b ∈ supp sp Γ) := by
    ext Γ; simp [Pol, and_assoc]
  rw [hset]
  refine sum_le_sum fun Γ hΓ => tw_le_prod hC (hw Γ ?_)
  obtain ⟨h1, h2, h3, -⟩ := mem_filter.1 hΓ
  exact mem_filter.2 ⟨h1, h2, h3⟩

open Classical in
/-- **Lemma KP**: the Kotecký–Preiss criterion with `a(Γ) = C |supp Γ|`, for every set `S` of
polymers built from `𝓔`. -/
theorem KP_criterion {𝓔 : Finset Ed} (hsp : ∀ g, (sp g).Nonempty) {ζ : Ed → ℝ}
    (hζ : ∀ g, 0 ≤ ζ g) {C : ℝ} (hC : 0 ≤ C) {w : Finset Ed → ℂ}
    (hw : ∀ Γ ∈ Pol sp 𝓔, ‖w Γ‖ ≤ ∏ g ∈ Γ, ζ g)
    (hyp : ∀ b, ∑ g ∈ 𝓔.filter (fun g => b ∈ sp g), ζ g * Real.exp (2 * C * (sp g).card) ≤ C)
    {S : Finset (Finset Ed)} (hS : S ⊆ Pol sp 𝓔) :
    KPHyp (Inc sp) w (aw sp C) S := by
  intro Γ₀ hΓ₀
  have hΓ₀ne : Γ₀.Nonempty := (mem_filter.1 (hS hΓ₀)).2.1
  have hnn : ∀ Γ, 0 ≤ tw w (aw sp C) Γ := tw_nonneg w _
  calc ∑ Γ ∈ S.filter (Inc sp Γ₀), tw w (aw sp C) Γ
      ≤ ∑ Γ ∈ S.filter (Inc sp Γ₀),
          ∑ b ∈ (supp sp Γ₀).filter (fun b => b ∈ supp sp Γ), tw w (aw sp C) Γ := by
        refine sum_le_sum fun Γ hΓ => ?_
        obtain ⟨-, hinc⟩ := mem_filter.1 hΓ
        obtain ⟨b, hb⟩ : (supp sp Γ₀ ∩ supp sp Γ).Nonempty := by
          rcases hinc with rfl | h
          · rw [inter_self]; exact supp_nonempty hsp hΓ₀ne
          · exact h
        exact single_le_sum (f := fun _ => tw w (aw sp C) Γ) (fun _ _ => hnn Γ)
          (mem_filter.2 (mem_inter.1 hb))
    _ = ∑ b ∈ supp sp Γ₀, ∑ Γ ∈ (S.filter (Inc sp Γ₀)).filter (fun Γ => b ∈ supp sp Γ),
          tw w (aw sp C) Γ := by
        refine sum_comm' fun Γ b => ?_
        simp only [mem_filter]
        tauto
    _ ≤ ∑ _b ∈ supp sp Γ₀, C := by
        refine sum_le_sum fun b _ => le_trans ?_ (block_sum_le hζ hC hw hyp b)
        refine sum_le_sum_of_subset_of_nonneg ?_ fun Γ _ _ => hnn Γ
        intro Γ hΓ
        simp only [mem_filter] at hΓ ⊢
        exact ⟨hS hΓ.1.1, hΓ.2⟩
    _ = aw sp C Γ₀ := by rw [sum_const, nsmul_eq_mul, aw, mul_comm]

open Classical in
/-- Total activity: `∑_{Γ∈S} |w(Γ)| e^{a(Γ)} ≤ C · #blocks`. -/
theorem total_le {𝓔 : Finset Ed} {ζ : Ed → ℝ} (hζ : ∀ g, 0 ≤ ζ g) {C : ℝ} (hC : 0 ≤ C)
    {w : Finset Ed → ℂ} (hw : ∀ Γ ∈ Pol sp 𝓔, ‖w Γ‖ ≤ ∏ g ∈ Γ, ζ g)
    (hyp : ∀ b, ∑ g ∈ 𝓔.filter (fun g => b ∈ sp g), ζ g * Real.exp (2 * C * (sp g).card) ≤ C)
    (hsp : ∀ g, (sp g).Nonempty) {S : Finset (Finset Ed)} (hS : S ⊆ Pol sp 𝓔) :
    ∑ Γ ∈ S, tw w (aw sp C) Γ ≤ C * (supp sp 𝓔).card := by
  have hnn : ∀ Γ, 0 ≤ tw w (aw sp C) Γ := tw_nonneg w _
  calc ∑ Γ ∈ S, tw w (aw sp C) Γ
      ≤ ∑ Γ ∈ S, ∑ b ∈ (supp sp 𝓔).filter (fun b => b ∈ supp sp Γ), tw w (aw sp C) Γ := by
        refine sum_le_sum fun Γ hΓ => ?_
        obtain ⟨hΓ𝓔, hne, -⟩ := mem_filter.1 (hS hΓ)
        obtain ⟨b, hb⟩ := supp_nonempty hsp hne
        have hb𝓔 : b ∈ supp sp 𝓔 := by
          obtain ⟨g, hg, hbg⟩ := mem_biUnion.1 hb
          exact mem_biUnion.2 ⟨g, mem_powerset.1 hΓ𝓔 hg, hbg⟩
        exact single_le_sum (f := fun _ => tw w (aw sp C) Γ) (fun _ _ => hnn Γ)
          (mem_filter.2 ⟨hb𝓔, hb⟩)
    _ = ∑ b ∈ supp sp 𝓔, ∑ Γ ∈ S.filter (fun Γ => b ∈ supp sp Γ), tw w (aw sp C) Γ := by
        refine sum_comm' fun Γ b => ?_
        simp only [mem_filter]
        tauto
    _ ≤ ∑ _b ∈ supp sp 𝓔, C := by
        refine sum_le_sum fun b _ => le_trans ?_ (block_sum_le hζ hC hw hyp b)
        refine sum_le_sum_of_subset_of_nonneg ?_ fun Γ _ _ => hnn Γ
        intro Γ hΓ
        simp only [mem_filter] at hΓ ⊢
        exact ⟨hS hΓ.1, hΓ.2⟩
    _ = C * (supp sp 𝓔).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- **Zero-freeness and holomorphic logarithm of the polymer gas** under the hypotheses of
Lemma KP, uniformly on the parameter set `U`. -/
theorem log_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    {𝓔 : Finset Ed} (hsp : ∀ g, (sp g).Nonempty) {ζ : E → Ed → ℝ} (hζ : ∀ z g, 0 ≤ ζ z g)
    {C : ℝ} (hC : 0 ≤ C) {w : Finset Ed → E → ℂ} (hwd : ∀ Γ, DifferentiableOn ℂ (w Γ) U)
    (hw : ∀ z ∈ U, ∀ Γ ∈ Pol sp 𝓔, ‖w Γ z‖ ≤ ∏ g ∈ Γ, ζ z g)
    (hyp : ∀ z ∈ U, ∀ b, ∑ g ∈ 𝓔.filter (fun g => b ∈ sp g),
      ζ z g * Real.exp (2 * C * (sp g).card) ≤ C)
    {S : Finset (Finset Ed)} (hS : S ⊆ Pol sp 𝓔) :
    ∃ L : E → ℂ, DifferentiableOn ℂ L U ∧
      ∀ z ∈ U, Complex.exp (L z) = Xi (Inc sp) (fun Γ => w Γ z) S ∧
        ‖L z‖ ≤ 3 / 2 * (C * (supp sp 𝓔).card) := by
  obtain ⟨L, hLd, hL⟩ := exists_log (inc := Inc sp) (a := aw sp C) (inc_symm sp) (inc_refl sp)
    hwd S fun z hz => KP_criterion hsp (hζ z) hC (hw z hz) (hyp z hz) hS
  refine ⟨L, hLd, fun z hz => ⟨(hL z hz).1, (hL z hz).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (total_le (hζ z) hC (hw z hz) (hyp z hz) hsp hS) (by norm_num)

end Analytic.Polymer
