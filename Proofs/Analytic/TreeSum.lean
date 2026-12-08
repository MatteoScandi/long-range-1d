/-
# The tree-sum induction of Eq. (381)

Blocks are the vertices (`V`); hyperedges (`Ed`) carry a support `sp g ⊆ V`.  A polymer is a
non-empty, connected finite set of hyperedges.  Two hyperedges are adjacent if their supports
meet.  With `x g ≥ 0`, put

  `Φ(S, b) = ∑_{Γ ⊆ S polymer, b ∈ supp Γ} ∏_{g∈Γ} x g`.

**Theorem (`Phi_le`).**  If `∑_{g ∋ b} x g · e^{C|sp g|} ≤ C` for every block `b`, then
`Φ(S, b) ≤ C` for every finite `S` and every `b`.

This is Eq. (381) of the notes, with `x g = ζ(g) e^{C|supp g|}`.  The notes' induction on
`|Γ|` is replaced by strong induction on the edge set `S`.  The decomposition "remove `g₀`,
split the rest into connected components touching `supp g₀`" is made exact:
`Ψ(T, W) ≤ ∏_{v∈W} (1 + Φ(T, v))` (`Psi_le_prod`), peeling one vertex at a time.  This avoids
choosing a minimal vertex for each component.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Logic.Relation

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset Relation

namespace Analytic.Tree

variable {V Ed : Type*} [DecidableEq V] [DecidableEq Ed] (sp : Ed → Finset V)

/-- Two hyperedges are adjacent if their supports meet. -/
def Adj (g g' : Ed) : Prop := (sp g ∩ sp g').Nonempty

/-- Reachability through adjacent hyperedges of `Γ`. -/
def Reach (Γ : Finset Ed) : Ed → Ed → Prop :=
  ReflTransGen fun x y => x ∈ Γ ∧ y ∈ Γ ∧ Adj sp x y

/-- Connectedness of a set of hyperedges. -/
def Conn (Γ : Finset Ed) : Prop := ∀ g ∈ Γ, ∀ g' ∈ Γ, Reach sp Γ g g'

/-- Support of a family of hyperedges. -/
def supp (Γ : Finset Ed) : Finset V := Γ.biUnion sp

/-- Every connected component of `Γ` touches `W`. -/
def Touch (Γ : Finset Ed) (W : Finset V) : Prop :=
  ∀ g ∈ Γ, ∃ g' ∈ Γ, (sp g' ∩ W).Nonempty ∧ Reach sp Γ g g'

open Classical in
/-- `Φ(S, b)`: polymers in `S` containing the block `b`. -/
noncomputable def Phi (x : Ed → ℝ) (S : Finset Ed) (b : V) : ℝ :=
  ∑ Γ ∈ S.powerset.filter (fun Γ => Γ.Nonempty ∧ Conn sp Γ ∧ b ∈ supp sp Γ), ∏ g ∈ Γ, x g

open Classical in
/-- `Ψ(T, W)`: families in `T` whose components all touch `W`. -/
noncomputable def Psi (x : Ed → ℝ) (T : Finset Ed) (W : Finset V) : ℝ :=
  ∑ Γ ∈ T.powerset.filter (fun Γ => Touch sp Γ W), ∏ g ∈ Γ, x g

variable {sp}

lemma adj_symm {g g' : Ed} (h : Adj sp g g') : Adj sp g' g := by
  unfold Adj at *; rwa [inter_comm]

lemma reach_symm {Γ : Finset Ed} {g g' : Ed} (h : Reach sp Γ g g') : Reach sp Γ g' g := by
  unfold Reach at *
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hyz ih => exact ReflTransGen.head ⟨hyz.2.1, hyz.1, adj_symm hyz.2.2⟩ ih

lemma reach_trans {Γ : Finset Ed} {a b c : Ed} (h1 : Reach sp Γ a b) (h2 : Reach sp Γ b c) :
    Reach sp Γ a c := ReflTransGen.trans h1 h2

lemma reach_mono {Γ Γ' : Finset Ed} (hΓ : Γ ⊆ Γ') {g g' : Ed} (h : Reach sp Γ g g') :
    Reach sp Γ' g g' := by
  unfold Reach at *
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hyz ih => exact ReflTransGen.tail ih ⟨hΓ hyz.1, hΓ hyz.2.1, hyz.2.2⟩

lemma reach_single {Γ : Finset Ed} {g g' : Ed} (hg : g ∈ Γ) (hg' : g' ∈ Γ) (h : Adj sp g g') :
    Reach sp Γ g g' := ReflTransGen.single ⟨hg, hg', h⟩

lemma prod_nonneg' {x : Ed → ℝ} (hx : ∀ g, 0 ≤ x g) (Γ : Finset Ed) : 0 ≤ ∏ g ∈ Γ, x g :=
  prod_nonneg fun g _ => hx g

lemma Phi_nonneg {x : Ed → ℝ} (hx : ∀ g, 0 ≤ x g) (S : Finset Ed) (b : V) :
    0 ≤ Phi sp x S b :=
  sum_nonneg fun Γ _ => prod_nonneg' hx Γ

/-! ### Cutting a path at `g₀` -/

lemma path_cut {Γ : Finset Ed} {g₀ a : Ed} (h : Reach sp Γ a g₀) :
    a ≠ g₀ → a ∈ Γ → ∃ g' ∈ Γ.erase g₀, Adj sp g' g₀ ∧ Reach sp (Γ.erase g₀) a g' := by
  unfold Reach at h
  induction h using ReflTransGen.head_induction_on with
  | refl => intro h; exact absurd rfl h
  | head hac hcg ih =>
    rename_i a c
    intro ha haΓ
    by_cases hc : c = g₀
    · subst hc
      exact ⟨a, mem_erase.2 ⟨ha, haΓ⟩, hac.2.2, ReflTransGen.refl⟩
    · obtain ⟨g', hg', hadj, hreach⟩ := ih hc hac.2.1
      refine ⟨g', hg', hadj, ReflTransGen.head ⟨mem_erase.2 ⟨ha, haΓ⟩,
        mem_erase.2 ⟨hc, hac.2.1⟩, hac.2.2⟩ hreach⟩

lemma touch_erase {Γ : Finset Ed} (hc : Conn sp Γ) {g₀ : Ed} (hg₀ : g₀ ∈ Γ) :
    Touch sp (Γ.erase g₀) (sp g₀) := by
  intro g hg
  obtain ⟨hne, hgΓ⟩ := mem_erase.1 hg
  obtain ⟨g', hg', hadj, hreach⟩ := path_cut (hc g hgΓ g₀ hg₀) hne hgΓ
  exact ⟨g', hg', hadj, hreach⟩

/-! ### Peeling one vertex: `Ψ(T, W ∪ {v}) ≤ (1 + Φ(T, v)) Ψ(T, W)` -/

section Peel

open Classical

variable (v : V)

variable (sp) in
/-- The component of `Γ` at the vertex `v`. -/
noncomputable def Kc (Γ : Finset Ed) : Finset Ed :=
  Γ.filter fun g => ∃ g' ∈ Γ, v ∈ sp g' ∧ Reach sp Γ g' g

lemma mem_Kc_of_reach {Γ : Finset Ed} {g' g : Ed} (hg' : g' ∈ Γ) (hv : v ∈ sp g')
    (h : Reach sp Γ g' g) (hg : g ∈ Γ) : g ∈ Kc sp v Γ :=
  mem_filter.2 ⟨hg, g', hg', hv, h⟩

lemma reach_Kc {Γ : Finset Ed} {g' g : Ed} (hg' : g' ∈ Γ) (hv : v ∈ sp g')
    (h : Reach sp Γ g' g) : Reach sp (Kc sp v Γ) g' g := by
  unfold Reach at h
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hy hyz ih =>
    rename_i y z
    refine ReflTransGen.tail ih ⟨?_, ?_, hyz.2.2⟩
    · exact mem_Kc_of_reach v hg' hv hy hyz.1
    · exact mem_Kc_of_reach v hg' hv (ReflTransGen.tail hy hyz) hyz.2.1

lemma Kc_subset (Γ : Finset Ed) : Kc sp v Γ ⊆ Γ := filter_subset _ _

lemma Kc_conn (Γ : Finset Ed) : Conn sp (Kc sp v Γ) := by
  intro g₁ h₁ g₂ h₂
  obtain ⟨-, g₁', hg₁', hv₁, hr₁⟩ := mem_filter.1 h₁
  obtain ⟨-, g₂', hg₂', hv₂, hr₂⟩ := mem_filter.1 h₂
  have k₁ := reach_Kc v hg₁' hv₁ hr₁
  have k₂ := reach_Kc v hg₂' hv₂ hr₂
  have m₁ : g₁' ∈ Kc sp v Γ := mem_Kc_of_reach v hg₁' hv₁ ReflTransGen.refl hg₁'
  have m₂ : g₂' ∈ Kc sp v Γ := mem_Kc_of_reach v hg₂' hv₂ ReflTransGen.refl hg₂'
  have hadj : Adj sp g₁' g₂' := ⟨v, mem_inter.2 ⟨hv₁, hv₂⟩⟩
  exact reach_trans (reach_symm k₁) (reach_trans (reach_single m₁ m₂ hadj) k₂)

variable (sp) in
/-- The rest. -/
noncomputable def Rc (Γ : Finset Ed) : Finset Ed :=
  Γ.filter fun g => ¬ ∃ g' ∈ Γ, v ∈ sp g' ∧ Reach sp Γ g' g

lemma not_Kc_of_reach {Γ : Finset Ed} {g g'' : Ed} (hg : g ∉ Kc sp v Γ) (hgΓ : g ∈ Γ)
    (h : Reach sp Γ g g'') (hg'' : g'' ∈ Γ) : g'' ∉ Kc sp v Γ := by
  intro hK
  obtain ⟨-, h', hh', hv, hr⟩ := mem_filter.1 hK
  exact hg (mem_Kc_of_reach v hh' hv (reach_trans hr (reach_symm h)) hgΓ)

lemma reach_Rc {Γ : Finset Ed} {g g'' : Ed} (hg : g ∉ Kc sp v Γ) (hgΓ : g ∈ Γ)
    (h : Reach sp Γ g g'') : Reach sp (Rc sp v Γ) g g'' := by
  have hR : ∀ y, y ∈ Γ → y ∉ Kc sp v Γ → y ∈ Rc sp v Γ := fun y hy hyK => by
    refine mem_filter.2 ⟨hy, fun ⟨g', hg', hv, hr⟩ => hyK (mem_Kc_of_reach v hg' hv hr hy)⟩
  have h' := h
  unfold Reach at h
  induction h with
  | refl => exact ReflTransGen.refl
  | tail hy hyz ih =>
    rename_i y z
    refine ReflTransGen.tail (ih hy) ⟨hR y hyz.1 ?_, hR z hyz.2.1 ?_, hyz.2.2⟩
    · exact not_Kc_of_reach v hg hgΓ hy hyz.1
    · exact not_Kc_of_reach v hg hgΓ (ReflTransGen.tail hy hyz) hyz.2.1

lemma Rc_touch {Γ : Finset Ed} {W : Finset V} (hv : v ∉ W) (ht : Touch sp Γ (insert v W)) :
    Touch sp (Rc sp v Γ) W := by
  intro g hg
  obtain ⟨hgΓ, hgK'⟩ := mem_filter.1 hg
  have hgK : g ∉ Kc sp v Γ := fun hK => hgK' (mem_filter.1 hK).2
  obtain ⟨g', hg', ⟨u, hu⟩, hr⟩ := ht g hgΓ
  have hg'K : g' ∉ Kc sp v Γ := not_Kc_of_reach v hgK hgΓ hr hg'
  have hg'R : g' ∈ Rc sp v Γ :=
    mem_filter.2 ⟨hg', fun ⟨h, hh, hv', hr'⟩ => hg'K (mem_Kc_of_reach v hh hv' hr' hg')⟩
  obtain ⟨hu1, hu2⟩ := mem_inter.1 hu
  rcases mem_insert.1 hu2 with rfl | hu2
  · exact absurd (mem_Kc_of_reach u hg' hu1 ReflTransGen.refl hg') hg'K
  · exact ⟨g', hg'R, ⟨u, mem_inter.2 ⟨hu1, hu2⟩⟩, reach_Rc v hgK hgΓ hr⟩

lemma Kc_union_Rc (Γ : Finset Ed) : Kc sp v Γ ∪ Rc sp v Γ = Γ :=
  filter_union_filter_not_eq _ _

lemma prod_Kc_Rc (x : Ed → ℝ) (Γ : Finset Ed) :
    (∏ g ∈ Kc sp v Γ, x g) * ∏ g ∈ Rc sp v Γ, x g = ∏ g ∈ Γ, x g := by
  unfold Kc Rc; exact prod_filter_mul_prod_filter_not _ _ _

theorem Psi_insert {x : Ed → ℝ} (hx : ∀ g, 0 ≤ x g) (T : Finset Ed) {W : Finset V}
    (hv : v ∉ W) : Psi sp x T (insert v W) ≤ (1 + Phi sp x T v) * Psi sp x T W := by
  set A := T.powerset.filter fun Γ => Touch sp Γ (insert v W)
  set A' := T.powerset.filter fun Γ => Touch sp Γ W
  set Cn := T.powerset.filter fun Γ => Γ.Nonempty ∧ Conn sp Γ ∧ v ∈ supp sp Γ
  set B := insert (∅ : Finset Ed) Cn
  set φ : Finset Ed → Finset Ed × Finset Ed := fun Γ => (Kc sp v Γ, Rc sp v Γ)
  have hinj : Set.InjOn φ A := by
    intro Γ₁ _ Γ₂ _ h
    simp only [φ, Prod.mk.injEq] at h
    rw [← Kc_union_Rc v Γ₁, ← Kc_union_Rc v Γ₂, h.1, h.2]
  have hmaps : A.image φ ⊆ B ×ˢ A' := by
    intro q hq
    obtain ⟨Γ, hΓ, rfl⟩ := mem_image.1 hq
    obtain ⟨hΓT, ht⟩ := mem_filter.1 hΓ
    have hΓT' : Γ ⊆ T := mem_powerset.1 hΓT
    refine mem_product.2 ⟨?_, ?_⟩
    · by_cases hK : (Kc sp v Γ).Nonempty
      · refine mem_insert_of_mem (mem_filter.2 ⟨mem_powerset.2 ((Kc_subset v Γ).trans hΓT'),
          hK, Kc_conn v Γ, ?_⟩)
        obtain ⟨g, hg⟩ := hK
        obtain ⟨-, g', hg', hv', hr⟩ := mem_filter.1 hg
        exact mem_biUnion.2 ⟨g', mem_Kc_of_reach v hg' hv' ReflTransGen.refl hg', hv'⟩
      · rw [not_nonempty_iff_eq_empty] at hK
        simp [φ, hK, B]
    · exact mem_filter.2 ⟨mem_powerset.2 ((filter_subset _ _).trans hΓT'), Rc_touch v hv ht⟩
  have hnn : ∀ q ∈ B ×ˢ A', 0 ≤ (∏ g ∈ q.1, x g) * ∏ g ∈ q.2, x g := fun q _ =>
    mul_nonneg (prod_nonneg' hx _) (prod_nonneg' hx _)
  have hB : ∑ K ∈ B, ∏ g ∈ K, x g = 1 + Phi sp x T v := by
    have : (∅ : Finset Ed) ∉ Cn := fun h => by simpa using (mem_filter.1 h).2.1
    rw [sum_insert this, prod_empty]; rfl
  calc Psi sp x T (insert v W) = ∑ Γ ∈ A, ∏ g ∈ Γ, x g := rfl
    _ = ∑ Γ ∈ A, (∏ g ∈ (φ Γ).1, x g) * ∏ g ∈ (φ Γ).2, x g :=
        sum_congr rfl fun Γ _ => (prod_Kc_Rc v x Γ).symm
    _ = ∑ q ∈ A.image φ, (∏ g ∈ q.1, x g) * ∏ g ∈ q.2, x g := (sum_image (f := fun q : Finset Ed × Finset Ed => (∏ g ∈ q.1, x g) * ∏ g ∈ q.2, x g) hinj).symm
    _ ≤ ∑ q ∈ B ×ˢ A', (∏ g ∈ q.1, x g) * ∏ g ∈ q.2, x g :=
        sum_le_sum_of_subset_of_nonneg hmaps fun q hq _ => hnn q hq
    _ = (∑ K ∈ B, ∏ g ∈ K, x g) * ∑ R ∈ A', ∏ g ∈ R, x g := by
        rw [sum_product, sum_mul_sum]
    _ = (1 + Phi sp x T v) * Psi sp x T W := by rw [hB]; rfl

end Peel

open Classical in
lemma Psi_empty (x : Ed → ℝ) (T : Finset Ed) : Psi sp x T ∅ = 1 := by
  unfold Psi
  have : T.powerset.filter (fun Γ => Touch sp Γ ∅) = {∅} := by
    ext Γ
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨-, ht⟩
      rw [eq_empty_iff_forall_notMem]
      intro g hg
      obtain ⟨g', -, ⟨u, hu⟩, -⟩ := ht g hg
      simp at hu
    · rintro rfl; exact ⟨empty_subset _, fun g hg => absurd hg (notMem_empty g)⟩
  rw [this, sum_singleton, prod_empty]

theorem Psi_le_prod {x : Ed → ℝ} (hx : ∀ g, 0 ≤ x g) (T : Finset Ed) (W : Finset V) :
    Psi sp x T W ≤ ∏ v ∈ W, (1 + Phi sp x T v) := by
  classical
  induction W using Finset.induction_on with
  | empty => rw [Psi_empty, prod_empty]
  | @insert v W hv ih =>
    rw [prod_insert hv]
    exact (Psi_insert v hx T hv).trans
      (mul_le_mul_of_nonneg_left ih (by linarith [Phi_nonneg (sp := sp) hx T v]))

/-! ### Rooting a polymer at a hyperedge through `b` -/

open Classical in
theorem Phi_le_root {x : Ed → ℝ} (hx : ∀ g, 0 ≤ x g) (S : Finset Ed) (b : V) :
    Phi sp x S b ≤ ∑ g₀ ∈ S.filter (fun g => b ∈ sp g), x g₀ * Psi sp x (S.erase g₀) (sp g₀) := by
  set Cn := S.powerset.filter fun Γ => Γ.Nonempty ∧ Conn sp Γ ∧ b ∈ supp sp Γ
  have h1 : Phi sp x S b ≤
      ∑ Γ ∈ Cn, ∑ g₀ ∈ Γ.filter (fun g => b ∈ sp g), ∏ g ∈ Γ, x g := by
    refine sum_le_sum fun Γ hΓ => ?_
    obtain ⟨-, -, -, hb⟩ := mem_filter.1 hΓ
    obtain ⟨g, hg, hbg⟩ := mem_biUnion.1 hb
    exact single_le_sum (f := fun _ => ∏ g ∈ Γ, x g) (fun _ _ => prod_nonneg' hx Γ)
      (mem_filter.2 ⟨hg, hbg⟩)
  have h2 : ∑ Γ ∈ Cn, ∑ g₀ ∈ Γ.filter (fun g => b ∈ sp g), ∏ g ∈ Γ, x g =
      ∑ g₀ ∈ S.filter (fun g => b ∈ sp g), ∑ Γ ∈ Cn.filter (fun Γ => g₀ ∈ Γ), ∏ g ∈ Γ, x g := by
    refine sum_comm' fun Γ g₀ => ?_
    simp only [mem_filter, Cn, mem_powerset]
    constructor
    · rintro ⟨⟨hΓS, h⟩, hg₀, hb⟩; exact ⟨⟨⟨hΓS, h⟩, hg₀⟩, hΓS hg₀, hb⟩
    · rintro ⟨⟨⟨hΓS, h⟩, hg₀⟩, -, hb⟩; exact ⟨⟨hΓS, h⟩, hg₀, hb⟩
  rw [h2] at h1
  refine h1.trans (sum_le_sum fun g₀ hg₀ => ?_)
  have hg₀S : g₀ ∈ S := (mem_filter.1 hg₀).1
  calc ∑ Γ ∈ Cn.filter (fun Γ => g₀ ∈ Γ), ∏ g ∈ Γ, x g
      = ∑ Γ ∈ Cn.filter (fun Γ => g₀ ∈ Γ), x g₀ * ∏ g ∈ Γ.erase g₀, x g :=
        sum_congr rfl fun Γ hΓ => (mul_prod_erase _ _ (mem_filter.1 hΓ).2).symm
    _ = x g₀ * ∑ Γ ∈ Cn.filter (fun Γ => g₀ ∈ Γ), ∏ g ∈ Γ.erase g₀, x g := by rw [mul_sum]
    _ = x g₀ * ∑ Γ' ∈ (Cn.filter (fun Γ => g₀ ∈ Γ)).image (fun Γ : Finset Ed => Γ.erase g₀), ∏ g ∈ Γ', x g := by
        congr 1
        refine (sum_image (f := fun Γ' : Finset Ed => ∏ g ∈ Γ', x g)
          (g := fun Γ : Finset Ed => Γ.erase g₀) fun Γ₁ h₁ Γ₂ h₂ h => ?_).symm
        rw [← insert_erase (mem_filter.1 h₁).2, ← insert_erase (mem_filter.1 h₂).2]
        exact congrArg (insert g₀) h
    _ ≤ x g₀ * Psi sp x (S.erase g₀) (sp g₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (hx g₀)
        refine sum_le_sum_of_subset_of_nonneg ?_ fun Γ _ _ => prod_nonneg' hx Γ
        intro Γ' hΓ'
        obtain ⟨Γ, hΓ, rfl⟩ := mem_image.1 hΓ'
        obtain ⟨hΓC, hg₀Γ⟩ := mem_filter.1 hΓ
        obtain ⟨hΓS, -, hconn, -⟩ := mem_filter.1 hΓC
        exact mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase _ (mem_powerset.1 hΓS)),
          touch_erase hconn hg₀Γ⟩

/-- **Eq. (381).** -/
theorem Phi_le {x : Ed → ℝ} (hx : ∀ g, 0 ≤ x g) {C : ℝ} (𝓔 : Finset Ed)
    (hyp : ∀ b, ∑ g ∈ 𝓔.filter (fun g => b ∈ sp g), x g * Real.exp (C * (sp g).card) ≤ C) :
    ∀ S ⊆ 𝓔, ∀ b, Phi sp x S b ≤ C := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS b
    refine (Phi_le_root hx S b).trans ?_
    refine le_trans ?_ (hyp b)
    refine le_trans (sum_le_sum fun g₀ hg₀ => ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
        fun g _ _ => mul_nonneg (hx g) (Real.exp_pos _).le)
    have hg₀S : g₀ ∈ S := (mem_filter.1 hg₀).1
    refine mul_le_mul_of_nonneg_left ?_ (hx g₀)
    refine (Psi_le_prod hx _ _).trans ?_
    have hT : S.erase g₀ ⊂ S := erase_ssubset hg₀S
    calc ∏ v ∈ sp g₀, (1 + Phi sp x (S.erase g₀) v) ≤ ∏ _v ∈ sp g₀, Real.exp C :=
          prod_le_prod₀ (fun v _ => by linarith [Phi_nonneg (sp := sp) hx (S.erase g₀) v])
            fun v _ => by
              have := ih _ hT ((erase_subset _ _).trans hS) v
              have := Real.add_one_le_exp C
              linarith
      _ = Real.exp (C * (sp g₀).card) := by
          rw [prod_const, ← Real.exp_nat_mul, mul_comm]

end Analytic.Tree
