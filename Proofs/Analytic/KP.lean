/-
# The Kotecký–Preiss theorem for a finite hard-core polymer gas

The paper cites the Kotecký–Preiss theorem from Friedli–Velenik.  Here it is proved, for a
finite set of polymers, by Dobrushin's induction; no cluster expansion is needed.

* `Xi inc w S` is the hard-core polymer partition function on the finite polymer set `S`:
  the sum over pairwise compatible subfamilies `T ⊆ S` of `∏_{γ∈T} w γ`.
* `KPHyp` is the Kotecký–Preiss criterion
  `∑_{γ' ∈ S, γ' ≁ γ} |w γ'| e^{a γ'} ≤ a γ` for every `γ ∈ S`.

Main results.
* `Xi_ne_zero`, `norm_Xi_ge`: under `KPHyp`, `Ξ ≠ 0` and `|Ξ| ≥ exp(-∑ |w| e^{a})`.
* `exists_log`: if the activities depend holomorphically on a parameter `z` in a set `U`
  of a complex normed space (several variables allowed), and `KPHyp` holds at every `z ∈ U`,
  then `Ξ` has a holomorphic logarithm `L` on `U` with `|L| ≤ (3/2) ∑_γ |w γ| e^{a γ}`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset Complex

namespace Analytic.KP

variable {P : Type*} [DecidableEq P] (inc : P → P → Prop)

/-- Pairwise compatibility of a family of polymers. -/
def Compat (T : Finset P) : Prop := ∀ γ ∈ T, ∀ γ' ∈ T, γ ≠ γ' → ¬ inc γ γ'

open Classical in
/-- The hard-core polymer partition function on the finite polymer set `S`. -/
noncomputable def Xi (w : P → ℂ) (S : Finset P) : ℂ :=
  ∑ T ∈ S.powerset, if Compat inc T then ∏ γ ∈ T, w γ else 0

variable {inc}

lemma Xi_empty (w : P → ℂ) : Xi inc w ∅ = 1 := by
  classical
  simp [Xi, Compat]

open Classical in
lemma compat_insert {γ : P} {t : Finset P} (hsymm : Symmetric inc) (hγ : γ ∉ t) :
    Compat inc (insert γ t) ↔ Compat inc t ∧ ∀ γ' ∈ t, ¬ inc γ γ' := by
  constructor
  · intro h
    refine ⟨fun x hx y hy hxy => h x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy,
      fun γ' hγ' => h γ (mem_insert_self _ _) γ' (mem_insert_of_mem hγ') ?_⟩
    rintro rfl; exact hγ hγ'
  · rintro ⟨h1, h2⟩ x hx y hy hxy
    rcases mem_insert.1 hx with ex | tx <;> rcases mem_insert.1 hy with ey | ty
    · exact absurd (ex.trans ey.symm) hxy
    · rw [ex]; exact h2 y ty
    · rw [ey]; exact fun h => h2 x tx (hsymm h)
    · exact h1 x tx y ty hxy

open Classical in
/-- The deletion–contraction recursion `Ξ(S ∪ {γ}) = Ξ(S) + w γ · Ξ(S ∖ N[γ])`. -/
lemma Xi_insert (w : P → ℂ) (hsymm : Symmetric inc) {γ : P} {S : Finset P} (hγ : γ ∉ S) :
    Xi inc w (insert γ S) = Xi inc w S + w γ * Xi inc w (S.filter fun γ' => ¬ inc γ γ') := by
  classical
  unfold Xi
  rw [sum_powerset_insert hγ]
  congr 1
  rw [mul_sum]
  symm
  rw [← sum_subset (powerset_mono.2 (filter_subset (fun γ' => ¬ inc γ γ') S))]
  · refine sum_congr rfl fun t ht => ?_
    have htS : t ⊆ S.filter fun γ' => ¬ inc γ γ' := mem_powerset.1 ht
    have hγt : γ ∉ t := fun h => hγ (mem_filter.1 (htS h)).1
    have hq : ∀ γ' ∈ t, ¬ inc γ γ' := fun γ' h => (mem_filter.1 (htS h)).2
    rw [compat_insert hsymm hγt, prod_insert hγt]
    by_cases hc : Compat inc t
    · rw [if_pos hc, if_pos ⟨hc, hq⟩]
    · rw [if_neg hc, if_neg (fun h => hc h.1), mul_zero]
  · intro t ht hnot
    have htS : t ⊆ S := mem_powerset.1 ht
    have hγt : γ ∉ t := fun h => hγ (htS h)
    rw [compat_insert hsymm hγt]
    have : ¬ ∀ γ' ∈ t, ¬ inc γ γ' := by
      intro hq
      exact hnot (mem_powerset.2 fun x hx => mem_filter.2 ⟨htS hx, hq x hx⟩)
    simp [this]

/-- `t γ = |w γ| e^{a γ}`. -/
noncomputable def tw (w : P → ℂ) (a : P → ℝ) (γ : P) : ℝ := ‖w γ‖ * Real.exp (a γ)

lemma tw_nonneg (w : P → ℂ) (a : P → ℝ) (γ : P) : 0 ≤ tw w a γ :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

open Classical in
/-- The Kotecký–Preiss criterion on the finite polymer set `S`. -/
def KPHyp (inc : P → P → Prop) (w : P → ℂ) (a : P → ℝ) (S : Finset P) : Prop :=
  ∀ γ ∈ S, ∑ γ' ∈ S.filter (inc γ), tw w a γ' ≤ a γ

lemma KPHyp.mono {w : P → ℂ} {a : P → ℝ} {S S' : Finset P} (h : KPHyp inc w a S)
    (hS : S' ⊆ S) : KPHyp inc w a S' := by
  classical
  intro γ hγ
  refine le_trans ?_ (h γ (hS hγ))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
    fun _ _ _ => tw_nonneg w a _

/-- One-step property: removing one polymer changes `|Ξ|` by at most `e^{t γ}`. -/
def OneStep (inc : P → P → Prop) (w : P → ℂ) (a : P → ℝ) (S : Finset P) : Prop :=
  ∀ γ ∈ S, ‖Xi inc w (S.erase γ)‖ ≤ Real.exp (tw w a γ) * ‖Xi inc w S‖

/-- Iterating `OneStep`. -/
lemma telescope {w : P → ℂ} {a : P → ℝ} (n : ℕ) :
    ∀ (S U : Finset P), U ⊆ S → (S \ U).card = n → (∀ T ⊆ S, OneStep inc w a T) →
      ‖Xi inc w U‖ ≤ Real.exp (∑ γ ∈ S \ U, tw w a γ) * ‖Xi inc w S‖ := by
  classical
  induction n with
  | zero =>
    intro S U hUS hcard _
    have : S \ U = ∅ := card_eq_zero.1 hcard
    have hSU : S = U := le_antisymm (sdiff_eq_empty_iff_subset.1 this) hUS
    subst hSU; simp
  | succ n ih =>
    intro S U hUS hcard hstep
    obtain ⟨γ, hγ⟩ : (S \ U).Nonempty := card_pos.1 (by omega)
    have hγS : γ ∈ S := (mem_sdiff.1 hγ).1
    have hγU : γ ∉ U := (mem_sdiff.1 hγ).2
    have hU' : U ⊆ S.erase γ := fun x hx => mem_erase.2 ⟨fun h => hγU (h ▸ hx), hUS hx⟩
    have hsd : (S.erase γ) \ U = (S \ U).erase γ := by
      ext x; simp [mem_sdiff, mem_erase]; tauto
    have hcard' : ((S.erase γ) \ U).card = n := by
      rw [hsd, card_erase_of_mem hγ]; omega
    have h1 := ih (S.erase γ) U hU' hcard' fun T hT => hstep T (hT.trans (erase_subset _ _))
    have h2 := hstep S le_rfl γ hγS
    have hsum : ∑ x ∈ S \ U, tw w a x = tw w a γ + ∑ x ∈ (S.erase γ) \ U, tw w a x := by
      rw [hsd, add_sum_erase _ _ hγ]
    calc ‖Xi inc w U‖ ≤ Real.exp (∑ x ∈ (S.erase γ) \ U, tw w a x) * ‖Xi inc w (S.erase γ)‖ := h1
      _ ≤ Real.exp (∑ x ∈ (S.erase γ) \ U, tw w a x) *
            (Real.exp (tw w a γ) * ‖Xi inc w S‖) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (∑ x ∈ S \ U, tw w a x) * ‖Xi inc w S‖ := by
          rw [hsum, Real.exp_add]; ring

/-- The key estimate of Dobrushin's induction. -/
lemma step_bound {w : P → ℂ} {a : P → ℝ} (hsymm : Symmetric inc) {γ : P} {S₀ : Finset P}
    (hγ : γ ∉ S₀) (hrefl : inc γ γ) (hyp : KPHyp inc w a (insert γ S₀))
    (hR : ∀ T ⊆ S₀, OneStep inc w a T) :
    ‖Xi inc w (insert γ S₀) - Xi inc w S₀‖ ≤
      tw w a γ * Real.exp (-tw w a γ) * ‖Xi inc w S₀‖ := by
  classical
  rw [Xi_insert w hsymm hγ, add_sub_cancel_left]
  set N₀ := S₀.filter fun γ' => ¬ inc γ γ'
  have hN : N₀ ⊆ S₀ := filter_subset _ _
  have hdiff : S₀ \ N₀ = S₀.filter (inc γ) := by
    ext x; simp only [N₀, mem_sdiff, mem_filter]; tauto
  have h1 := telescope (S₀ \ N₀).card S₀ N₀ hN rfl hR
  rw [hdiff] at h1
  have hsum : tw w a γ + ∑ x ∈ S₀.filter (inc γ), tw w a x ≤ a γ := by
    have := hyp γ (mem_insert_self _ _)
    rwa [filter_insert, if_pos hrefl, sum_insert (fun h => hγ (mem_filter.1 h).1)] at this
  have hexp : Real.exp (∑ x ∈ S₀.filter (inc γ), tw w a x) ≤ Real.exp (a γ - tw w a γ) :=
    Real.exp_le_exp.2 (by linarith)
  calc ‖w γ * Xi inc w N₀‖ = ‖w γ‖ * ‖Xi inc w N₀‖ := norm_mul _ _
    _ ≤ ‖w γ‖ * (Real.exp (a γ - tw w a γ) * ‖Xi inc w S₀‖) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _)))
          (norm_nonneg _)
    _ = tw w a γ * Real.exp (-tw w a γ) * ‖Xi inc w S₀‖ := by
        rw [tw, sub_eq_add_neg, Real.exp_add]; ring

lemma one_sub_mul_exp_neg (t : ℝ) (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t * Real.exp (-t) := by
  have h := Real.add_one_le_exp t
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t)]

lemma mul_exp_neg_le_half (t : ℝ) (ht : 0 ≤ t) : t * Real.exp (-t) ≤ 1 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg ht
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-t)
  nlinarith [sq_nonneg (t - 1)]

/-- **Dobrushin's induction**: the one-step property holds on every set satisfying the
Kotecký–Preiss criterion. -/
theorem oneStep_of_KP {w : P → ℂ} {a : P → ℝ} (hsymm : Symmetric inc)
    (hrefl : ∀ γ, inc γ γ) :
    ∀ S : Finset P, KPHyp inc w a S → ∀ T ⊆ S, OneStep inc w a T := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hyp T hT
    by_cases hTS : T = S
    · subst hTS
      intro γ hγ
      have hR : ∀ T' ⊆ T.erase γ, OneStep inc w a T' := fun T' hT' =>
        ih (T.erase γ) (erase_ssubset hγ) (hyp.mono (erase_subset _ _)) T' hT'
      have hins : insert γ (T.erase γ) = T := insert_erase hγ
      have hb := step_bound hsymm (notMem_erase γ T) (hrefl γ) (by rwa [hins]) hR
      rw [hins] at hb
      set t := tw w a γ
      have ht : 0 ≤ t := tw_nonneg w a γ
      -- `|Ξ(T)| ≥ (1 - t e^{-t}) |Ξ(T∖γ)| ≥ e^{-t} |Ξ(T∖γ)|`
      have hlow : (1 - t * Real.exp (-t)) * ‖Xi inc w (T.erase γ)‖ ≤ ‖Xi inc w T‖ := by
        have := norm_sub_norm_le (Xi inc w (T.erase γ)) (Xi inc w T)
        rw [norm_sub_rev] at this
        nlinarith
      have h2 : Real.exp (-t) * ‖Xi inc w (T.erase γ)‖ ≤ ‖Xi inc w T‖ :=
        le_trans (mul_le_mul_of_nonneg_right (one_sub_mul_exp_neg t ht) (norm_nonneg _)) hlow
      have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      calc ‖Xi inc w (T.erase γ)‖ = Real.exp t * (Real.exp (-t) * ‖Xi inc w (T.erase γ)‖) := by
            rw [← mul_assoc, he, one_mul]
        _ ≤ Real.exp t * ‖Xi inc w T‖ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    · exact ih T (lt_of_le_of_ne hT hTS) (hyp.mono hT) T le_rfl

/-- Lower bound and zero-freeness. -/
theorem norm_Xi_ge {w : P → ℂ} {a : P → ℝ} (hsymm : Symmetric inc) (hrefl : ∀ γ, inc γ γ)
    {S : Finset P} (hyp : KPHyp inc w a S) :
    Real.exp (-∑ γ ∈ S, tw w a γ) ≤ ‖Xi inc w S‖ := by
  have h := telescope (S \ ∅).card S ∅ (empty_subset _) rfl (oneStep_of_KP hsymm hrefl S hyp)
  rw [Xi_empty, norm_one, sdiff_empty] at h
  have he : Real.exp (-∑ γ ∈ S, tw w a γ) * Real.exp (∑ γ ∈ S, tw w a γ) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-∑ γ ∈ S, tw w a γ)]

theorem Xi_ne_zero {w : P → ℂ} {a : P → ℝ} (hsymm : Symmetric inc) (hrefl : ∀ γ, inc γ γ)
    {S : Finset P} (hyp : KPHyp inc w a S) : Xi inc w S ≠ 0 := by
  intro h
  have := norm_Xi_ge hsymm hrefl hyp
  rw [h, norm_zero] at this
  exact absurd this (not_le.2 (Real.exp_pos _))

/-- Ratio bound used to build the logarithm. -/
lemma ratio_bound {w : P → ℂ} {a : P → ℝ} (hsymm : Symmetric inc) (hrefl : ∀ γ, inc γ γ)
    {γ : P} {S₀ : Finset P} (hγ : γ ∉ S₀) (hyp : KPHyp inc w a (insert γ S₀)) :
    ‖Xi inc w (insert γ S₀) / Xi inc w S₀ - 1‖ ≤ tw w a γ * Real.exp (-tw w a γ) := by
  have hne : Xi inc w S₀ ≠ 0 := Xi_ne_zero hsymm hrefl (hyp.mono (subset_insert _ _))
  have hb := step_bound hsymm hγ (hrefl γ) hyp fun T hT =>
    oneStep_of_KP hsymm hrefl S₀ (hyp.mono (subset_insert _ _)) T hT
  rw [div_sub_one hne, norm_div]
  rwa [div_le_iff₀ (norm_pos_iff.2 hne)]

section Holo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma differentiableOn_prod' {ι : Type*} {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i, DifferentiableOn ℂ (f i) U) (T : Finset ι) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ T, f i z) U := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using differentiableOn_const (1 : ℂ)
  | @insert i T hi ih =>
    simp only [prod_insert hi]
    exact (hf i).mul ih

lemma differentiableOn_Xi {w : P → E → ℂ} {U : Set E} (hw : ∀ γ, DifferentiableOn ℂ (w γ) U)
    (S : Finset P) : DifferentiableOn ℂ (fun z => Xi inc (fun γ => w γ z) S) U := by
  classical
  unfold Xi
  refine DifferentiableOn.fun_sum fun T _ => ?_
  split_ifs
  · exact differentiableOn_prod' hw T
  · exact differentiableOn_const _

/-- **Holomorphic logarithm** of the polymer partition function, with the bound
`|log Ξ| ≤ (3/2) ∑_γ |w γ| e^{a γ}`. -/
theorem exists_log {w : P → E → ℂ} {a : P → ℝ} (hsymm : Symmetric inc) (hrefl : ∀ γ, inc γ γ)
    {U : Set E} (hw : ∀ γ, DifferentiableOn ℂ (w γ) U) (S : Finset P)
    (hyp : ∀ z ∈ U, KPHyp inc (fun γ => w γ z) a S) :
    ∃ L : E → ℂ, DifferentiableOn ℂ L U ∧
      ∀ z ∈ U, exp (L z) = Xi inc (fun γ => w γ z) S ∧
        ‖L z‖ ≤ 3 / 2 * ∑ γ ∈ S, tw (fun γ => w γ z) a γ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, differentiableOn_const _, fun z _ => by simp [Xi_empty]⟩
  | @insert γ S₀ hγ ih =>
    obtain ⟨L₀, hL₀d, hL₀⟩ := ih fun z hz => (hyp z hz).mono (subset_insert _ _)
    set r : E → ℂ := fun z => Xi inc (fun γ => w γ z) (insert γ S₀) / Xi inc (fun γ => w γ z) S₀
    have hne : ∀ z ∈ U, Xi inc (fun γ => w γ z) S₀ ≠ 0 := fun z hz =>
      Xi_ne_zero hsymm hrefl ((hyp z hz).mono (subset_insert _ _))
    have hr : ∀ z ∈ U, ‖r z - 1‖ ≤ 1 / 2 ∧
        ‖r z - 1‖ ≤ tw (fun γ => w γ z) a γ := fun z hz => by
      have h := ratio_bound hsymm hrefl hγ (hyp z hz)
      have ht := tw_nonneg (fun γ => w γ z) a γ
      refine ⟨h.trans (mul_exp_neg_le_half _ ht), h.trans ?_⟩
      exact mul_le_of_le_one_right ht (Real.exp_le_one_iff.2 (by linarith))
    have hslit : ∀ z ∈ U, r z ∈ slitPlane := fun z hz => by
      rw [mem_slitPlane_iff]
      left
      have h1 := (hr z hz).1
      have h2 := abs_re_le_norm (r z - 1)
      rw [sub_re, one_re] at h2
      have := (abs_le.1 (h2.trans h1)).1
      linarith
    have hrd : DifferentiableOn ℂ r U := by
      have := (differentiableOn_Xi (inc := inc) hw (insert γ S₀)).mul
        ((differentiableOn_Xi (inc := inc) hw S₀).inv hne)
      refine this.congr fun z _ => ?_
      simp [r, div_eq_mul_inv]
    refine ⟨fun z => L₀ z + log (r z), hL₀d.add (hrd.clog hslit), fun z hz => ⟨?_, ?_⟩⟩
    · have hr0 : r z ≠ 0 := slitPlane_ne_zero (hslit z hz)
      rw [exp_add, (hL₀ z hz).1, exp_log hr0]
      simp only [r]
      field_simp [hne z hz]
    · have hlog : ‖log (r z)‖ ≤ 3 / 2 * ‖r z - 1‖ := by
        have := norm_log_one_add_half_le_self (z := r z - 1) (hr z hz).1
        rwa [add_sub_cancel] at this
      rw [sum_insert hγ]
      calc ‖L₀ z + log (r z)‖ ≤ ‖L₀ z‖ + ‖log (r z)‖ := norm_add_le _ _
        _ ≤ 3 / 2 * ∑ γ ∈ S₀, tw (fun γ => w γ z) a γ + 3 / 2 * tw (fun γ => w γ z) a γ :=
            add_le_add (hL₀ z hz).2 (hlog.trans (by linarith [(hr z hz).2]))
        _ = _ := by ring

end Holo

end Analytic.KP
