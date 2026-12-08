import LiebRobinson.Dynamics

/-!
# The Lieb–Robinson bound for exponentially decaying interactions

Setting:
* `V` is a (pseudo)metric space of sites.
* `𝔄` is a C*-algebra. `loc : Set V → Set 𝔄` assigns to each region the operators supported
  there, and operators with disjoint supports commute (`hloc`).
* The interaction is a finite family `Φ i`, `i : ι`, of self-adjoint operators with
  `Φ i ∈ loc (S i)`, where `S i` is a nonempty finite set of sites. The Hamiltonian is
  `H = ∑ i, Φ i`.
* Decay: `∑_{i : x ∈ S i} ‖Φ i‖ |S i| e^{μ diam (S i)} ≤ K` for every site `x`
  (the Nachtergaele–Sims norm `‖Φ‖_μ ≤ K`).

Main result (`lieb_robinson`): for `A ∈ loc X`, `B ∈ loc Y` with `X ∩ Y = ∅`,
`‖[A, τ_t B]‖ ≤ 2 ‖A‖ ‖B‖ (e^{2K|t|} - 1) ∑_{x ∈ X} e^{-μ d(x, Y)}`.
-/

open NormedSpace Complex Metric Finset
open scoped Classical

noncomputable section

namespace LiebRobinson

variable {𝔄 : Type*} [CStarAlgebra 𝔄]
variable {V : Type*} [PseudoMetricSpace V] {ι : Type*} [Fintype ι]

/-- Interaction terms whose support meets `X`. -/
def meet (S : ι → Finset V) (X : Finset V) : Finset ι :=
  univ.filter (fun j => ¬ Disjoint (S j) X)

omit [PseudoMetricSpace V] in
/-- A counting lemma: the interaction terms meeting `X` can be charged to the sites of `X`. -/
lemma sum_meet_le (S : ι → Finset V) (X : Finset V) (w : ι → ℝ) (w' : ι → V → ℝ)
    (hw' : ∀ j x, 0 ≤ w' j x) (h : ∀ j x, x ∈ X → x ∈ S j → w j ≤ w' j x) :
    ∑ j ∈ meet S X, w j ≤ ∑ x ∈ X, ∑ j ∈ univ.filter (fun j => x ∈ S j), w' j x := by
  have hswap : ∑ x ∈ X, ∑ j ∈ univ.filter (fun j => x ∈ S j), w' j x
      = ∑ j, ∑ x ∈ X.filter (fun x => x ∈ S j), w' j x := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ j ∈ meet S X, w j
      ≤ ∑ j ∈ meet S X, ∑ x ∈ X.filter (fun x => x ∈ S j), w' j x := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [meet, mem_filter, mem_univ, true_and] at hj
        obtain ⟨x, hxS, hxX⟩ := Finset.not_disjoint_iff.mp hj
        calc w j ≤ w' j x := h j x hxX hxS
          _ ≤ _ := Finset.single_le_sum (fun y _ => hw' j y)
                (Finset.mem_filter.mpr ⟨hxX, hxS⟩)
    _ ≤ ∑ j, ∑ x ∈ X.filter (fun x => x ∈ S j), w' j x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => Finset.sum_nonneg (fun y _ => hw' j y))

omit [PseudoMetricSpace V] in
/-- **Interaction picture.** Let `A` commute with every `Φ j` whose support misses `X`. Then
`[A, τ_t B]` has the same norm as a function `F t` with `F 0 = [A, B]`, whose derivative is
bounded by `2 ‖A‖ ∑_{j : S j ∩ X ≠ ∅} ‖[Φ j, τ_t B]‖`. Explicitly,
`F t = e^{-itH₁} [A, τ_t B] e^{itH₁}`, with `H₁` the part of `H` that commutes with `A`. -/
lemma interaction_picture (Φ : ι → 𝔄) (S : ι → Finset V) (hsa : ∀ i, IsSelfAdjoint (Φ i))
    (A B : 𝔄) (X : Finset V) (hA : ∀ j, Disjoint (S j) X → Commute (Φ j) A) :
    ∃ F D : ℝ → 𝔄, F 0 = comm A B ∧
      (∀ t, ‖F t‖ = ‖comm A (τ (∑ i, Φ i) t B)‖) ∧
      (∀ t, HasDerivAt F (D t) t) ∧
      (∀ t, ‖D t‖ ≤ 2 * ‖A‖ * ∑ j ∈ meet S X, ‖comm (Φ j) (τ (∑ i, Φ i) t B)‖) := by
  set H := ∑ i, Φ i with hHdef
  set H1 := ∑ j ∈ univ.filter (fun j => Disjoint (S j) X), Φ j with hH1def
  set Vt := ∑ j ∈ meet S X, Φ j with hVtdef
  have hsplit : H = H1 + Vt := by
    rw [hHdef, hH1def, hVtdef, meet]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hH1A : Commute H1 A :=
    Commute.sum_left _ _ _ (fun j hj => hA j (Finset.mem_filter.mp hj).2)
  have hH1sa : IsSelfAdjoint H1 := isSelfAdjoint_sum _ (fun j _ => hsa j)
  have hHsa : IsSelfAdjoint H := isSelfAdjoint_sum _ (fun j _ => hsa j)
  refine ⟨fun t => U H1 (-t) * comm A (τ H t B) * U H1 t,
    fun t => U H1 (-t) * comm A (comm (I • Vt) (τ H t B)) * U H1 t, ?_, ?_, ?_, ?_⟩
  · simp
  · intro t
    exact norm_conj_unitary (U_mem_unitary hH1sa (-t)) (U_mem_unitary hH1sa t) _
  · intro t
    set x1 : 𝔄 := I • H1 with hx1
    set xv : 𝔄 := I • Vt with hxv
    have hx : I • H = x1 + xv := by rw [hsplit, smul_add]
    have hc : x1 * A = A * x1 := (hH1A.smul_left I).eq
    have hfun : (fun s : ℝ => U H1 (-s) * comm A (τ H s B) * U H1 s)
        = fun s => NormedSpace.exp (s • -x1) * (A * (NormedSpace.exp (s • (x1 + xv)) * B * NormedSpace.exp (s • -(x1 + xv)))
            - NormedSpace.exp (s • (x1 + xv)) * B * NormedSpace.exp (s • -(x1 + xv)) * A) * NormedSpace.exp (s • x1) := by
      funext s
      simp only [comm, τ, U, hx, ← hx1, neg_smul, smul_neg]
    rw [hfun]
    have hQ := ((hasDerivAt_exp_smul' (x1 + xv) t).mul_const B).mul
      (hasDerivAt_exp_smul (-(x1 + xv)) t)
    have hC := ((hasDerivAt_const t A).mul hQ).sub (hQ.mul (hasDerivAt_const t A))
    have hF := ((hasDerivAt_exp_smul (-x1) t).mul hC).mul (hasDerivAt_exp_smul' x1 t)
    convert hF using 1
    simp only [Pi.mul_apply, Pi.sub_apply, τ, U, hx, ← hx1, neg_smul, smul_neg]
    have hid := interaction_identity (NormedSpace.exp (-(t • x1))) (NormedSpace.exp (t • x1))
      (NormedSpace.exp (t • (x1 + xv))) (NormedSpace.exp (-(t • (x1 + xv)))) A B x1 xv hc
    rw [← hid]
  · intro t
    rw [norm_conj_unitary (U_mem_unitary hH1sa (-t)) (U_mem_unitary hH1sa t)]
    calc ‖comm A (comm (I • Vt) (τ H t B))‖
        ≤ 2 * ‖A‖ * ‖comm (I • Vt) (τ H t B)‖ := norm_comm_le _ _
      _ = 2 * ‖A‖ * ‖∑ j ∈ meet S X, comm (Φ j) (τ H t B)‖ := by
          rw [comm_smul_left, norm_smul, Complex.norm_I, one_mul, hVtdef, comm_sum_left]
      _ ≤ 2 * ‖A‖ * ∑ j ∈ meet S X, ‖comm (Φ j) (τ H t B)‖ := by
          gcongr
          exact norm_sum_le _ _

/-- Distance from the support `S` to `Y`, i.e. `min_{x ∈ S} d(x, Y)`. -/
def dist' (S : Finset V) (hS : S.Nonempty) (Y : Finset V) : ℝ :=
  S.inf' hS (fun x => infDist x (Y : Set V))

lemma dist'_le {S : Finset V} (hS : S.Nonempty) (Y : Finset V) {x : V} (hx : x ∈ S) :
    dist' S hS Y ≤ infDist x (Y : Set V) :=
  Finset.inf'_le _ hx

lemma dist'_nonneg {S : Finset V} (hS : S.Nonempty) (Y : Finset V) : 0 ≤ dist' S hS Y :=
  (Finset.le_inf'_iff _ _).mpr (fun _ _ => infDist_nonneg)

/-- `d(x, Y) ≤ d(S, Y) + diam S` for `x ∈ S`. -/
lemma infDist_le_dist'_add_diam {S : Finset V} (hS : S.Nonempty) (Y : Finset V) {x : V}
    (hx : x ∈ S) : infDist x (Y : Set V) ≤ dist' S hS Y + diam (S : Set V) := by
  obtain ⟨x0, hx0, he⟩ := Finset.exists_mem_eq_inf' hS (fun x => infDist x (Y : Set V))
  rw [dist', he]
  calc infDist x (Y : Set V) ≤ infDist x0 (Y : Set V) + dist x x0 := infDist_le_infDist_add_dist
    _ ≤ infDist x0 (Y : Set V) + diam (S : Set V) := by
        gcongr
        exact dist_le_diam_of_mem (S.finite_toSet.isBounded) hx hx0

lemma dist'_eq_zero {S : Finset V} (hS : S.Nonempty) {Y : Finset V} (h : ¬ Disjoint S Y) :
    dist' S hS Y = 0 := by
  obtain ⟨z, hzS, hzY⟩ := Finset.not_disjoint_iff.mp h
  apply le_antisymm _ (dist'_nonneg hS Y)
  calc dist' S hS Y ≤ infDist z (Y : Set V) := dist'_le hS Y hzS
    _ = 0 := infDist_zero_of_mem (by exact_mod_cast hzY)

/-- Weight of the interaction term `j`: `‖Φ j‖ |S j| e^{μ diam S j}`. -/
def wt (Φ : ι → 𝔄) (S : ι → Finset V) (μ : ℝ) (j : ι) : ℝ :=
  ‖Φ j‖ * (S j).card * Real.exp (μ * diam (S j : Set V))

omit [Fintype ι] in
lemma wt_nonneg (Φ : ι → 𝔄) (S : ι → Finset V) (μ : ℝ) (j : ι) : 0 ≤ wt Φ S μ j := by
  unfold wt; positivity

/-- **Step 1 (vector Grönwall).** For each interaction term,
`‖[Φ j, τ_t B]‖ ≤ ‖Φ j‖ |S j| e^{-μ d(S j, Y)} · 2 ‖B‖ e^{2Kt}` for `t ≥ 0`. -/
lemma term_bound (Φ : ι → 𝔄) (S : ι → Finset V) (hsa : ∀ i, IsSelfAdjoint (Φ i))
    (hne : ∀ i, (S i).Nonempty)
    (hΦΦ : ∀ i j, Disjoint (S j) (S i) → Commute (Φ j) (Φ i))
    (μ K : ℝ) (hμ : 0 ≤ μ) (hK0 : 0 ≤ K)
    (hK : ∀ x : V, ∑ j ∈ univ.filter (fun j => x ∈ S j), wt Φ S μ j ≤ K)
    (B : 𝔄) (Y : Finset V) (hB : ∀ j, Disjoint (S j) Y → Commute (Φ j) B)
    (t : ℝ) (ht : 0 ≤ t) (j : ι) :
    ‖comm (Φ j) (τ (∑ i, Φ i) t B)‖ ≤
      ‖Φ j‖ * (S j).card * Real.exp (-(μ * dist' (S j) (hne j) Y)) *
        (2 * ‖B‖ * Real.exp (2 * K * t)) := by
  have hIP := fun i => interaction_picture Φ S hsa (Φ i) B (S i) (hΦΦ i)
  choose F D hF0 hFn hFd hDb using hIP
  set H := ∑ i, Φ i
  set d : ι → ℝ := fun i => dist' (S i) (hne i) Y with hd
  set c : ι → ℝ := fun i => ((S i).card : ℝ) with hc
  have hcpos : ∀ i, 0 < c i := fun i => by
    simp only [hc]; exact_mod_cast (hne i).card_pos
  -- scaling factors (equal to 0 when `Φ i = 0`)
  set s : ι → ℝ := fun i => Real.exp (μ * d i) / (‖Φ i‖ * c i) with hs
  have hs0 : ∀ i, 0 ≤ s i := fun i => by
    simp only [hs]; exact div_nonneg (Real.exp_pos _).le
      (mul_nonneg (norm_nonneg _) (hcpos i).le)
  let G : ℝ → (ι → 𝔄) := fun u i => s i • F i u
  let G' : ℝ → (ι → 𝔄) := fun u i => s i • D i u
  have hG : ∀ u, HasDerivAt G (G' u) u := fun u =>
    hasDerivAt_pi.mpr (fun i => (hFd i u).const_smul (s i))
  -- a_j(u) ≤ ‖Φ j‖ c_j e^{-μ d_j} ‖G u‖
  have ha : ∀ u i, ‖comm (Φ i) (τ H u B)‖ ≤
      ‖Φ i‖ * c i * Real.exp (-(μ * d i)) * ‖G u‖ := by
    intro u i
    by_cases hρ : ‖Φ i‖ = 0
    · rw [norm_eq_zero.mp hρ]; simp
    · have hρpos : 0 < ‖Φ i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hρ)
      have hGi : ‖G u i‖ ≤ ‖G u‖ := norm_le_pi_norm (G u) i
      have hGi' : ‖G u i‖ = s i * ‖comm (Φ i) (τ H u B)‖ := by
        simp only [G, norm_smul, Real.norm_of_nonneg (hs0 i), hFn i u]
      rw [hGi'] at hGi
      have hspos : 0 < s i := div_pos (Real.exp_pos _) (mul_pos hρpos (hcpos i))
      have key : ‖comm (Φ i) (τ H u B)‖ ≤ ‖G u‖ / s i := by
        rw [le_div_iff₀ hspos]; linarith
      calc ‖comm (Φ i) (τ H u B)‖ ≤ ‖G u‖ / s i := key
        _ = ‖Φ i‖ * c i * Real.exp (-(μ * d i)) * ‖G u‖ := by
          simp only [hs, Real.exp_neg]
          field_simp
  -- derivative bound ‖G'‖ ≤ 2K ‖G‖
  have hG'b : ∀ u, 0 ≤ u → ‖G' u‖ ≤ 2 * K * ‖G u‖ := by
    intro u _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    simp only [G', norm_smul, Real.norm_of_nonneg (hs0 i)]
    have hsum : ∑ j ∈ meet S (S i), ‖comm (Φ j) (τ H u B)‖ ≤
        (∑ j ∈ meet S (S i), ‖Φ j‖ * c j * Real.exp (-(μ * d j))) * ‖G u‖ := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun j _ => ha u j)
    by_cases hρ : ‖Φ i‖ = 0
    · have : s i = 0 := by simp [hs, hρ]
      rw [this, zero_mul]; positivity
    · have hρpos : 0 < ‖Φ i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hρ)
      -- the overlap estimate
      have hover : Real.exp (μ * d i) *
          ∑ j ∈ meet S (S i), ‖Φ j‖ * c j * Real.exp (-(μ * d j)) ≤ c i * K := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ meet S (S i), Real.exp (μ * d i) * (‖Φ j‖ * c j * Real.exp (-(μ * d j)))
            ≤ ∑ x ∈ S i, ∑ j ∈ univ.filter (fun j => x ∈ S j), wt Φ S μ j := by
              apply sum_meet_le S (S i) _ (fun j _ => wt Φ S μ j) (fun j _ => wt_nonneg Φ S μ j)
              intro j x hxi hxj
              have h1 : d i ≤ d j + diam (S j : Set V) := by
                calc d i ≤ infDist x (Y : Set V) := dist'_le (hne i) Y hxi
                  _ ≤ _ := infDist_le_dist'_add_diam (hne j) Y hxj
              have h2 : Real.exp (μ * d i) * Real.exp (-(μ * d j)) ≤
                  Real.exp (μ * diam (S j : Set V)) := by
                rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
              calc Real.exp (μ * d i) * (‖Φ j‖ * c j * Real.exp (-(μ * d j)))
                  = ‖Φ j‖ * c j * (Real.exp (μ * d i) * Real.exp (-(μ * d j))) := by ring
                _ ≤ ‖Φ j‖ * c j * Real.exp (μ * diam (S j : Set V)) := by
                    gcongr
                _ = wt Φ S μ j := by simp [wt, hc]
          _ ≤ ∑ x ∈ S i, K := Finset.sum_le_sum (fun x _ => hK x)
          _ = c i * K := by simp [hc]
      calc s i * ‖D i u‖
          ≤ s i * (2 * ‖Φ i‖ * ∑ j ∈ meet S (S i), ‖comm (Φ j) (τ H u B)‖) :=
            mul_le_mul_of_nonneg_left (hDb i u) (hs0 i)
        _ ≤ s i * (2 * ‖Φ i‖ *
              ((∑ j ∈ meet S (S i), ‖Φ j‖ * c j * Real.exp (-(μ * d j))) * ‖G u‖)) := by
            gcongr
        _ = 2 * ‖G u‖ / c i * (Real.exp (μ * d i) *
              ∑ j ∈ meet S (S i), ‖Φ j‖ * c j * Real.exp (-(μ * d j))) := by
            simp only [hs]; field_simp
        _ ≤ 2 * ‖G u‖ / c i * (c i * K) := by
            gcongr
        _ = 2 * K * ‖G u‖ := by
            field_simp [(hcpos i).ne']
  -- initial value ‖G 0‖ ≤ 2 ‖B‖
  have hG0 : ‖G 0‖ ≤ 2 * ‖B‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    simp only [G, norm_smul, Real.norm_of_nonneg (hs0 i), hF0]
    by_cases hdis : Disjoint (S i) Y
    · rw [comm_eq_zero_of_commute (hB i hdis)]; simp
    · have hdi : d i = 0 := dist'_eq_zero (hne i) hdis
      by_cases hρ : ‖Φ i‖ = 0
      · have : s i = 0 := by simp [hs, hρ]
        rw [this, zero_mul]; positivity
      · have hρpos : 0 < ‖Φ i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hρ)
        have hc1 : 1 ≤ c i := by
          simp only [hc]; exact_mod_cast (hne i).card_pos
        calc s i * ‖comm (Φ i) B‖ ≤ s i * (2 * ‖Φ i‖ * ‖B‖) :=
              mul_le_mul_of_nonneg_left (norm_comm_le _ _) (hs0 i)
          _ = 2 * ‖B‖ / c i := by
              simp only [hs, hdi, mul_zero, Real.exp_zero]; field_simp
          _ ≤ 2 * ‖B‖ := div_le_self (by positivity) hc1
  -- Grönwall
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := G) (f' := G')
    (δ := ‖G 0‖) (K := 2 * K) (ε := 0) (a := 0) (b := t)
    (fun u _ => (hG u).continuousAt.continuousWithinAt)
    (fun u _ => (hG u).hasDerivWithinAt) le_rfl
    (fun u hu => by simpa using hG'b u hu.1) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hgr
  calc ‖comm (Φ j) (τ H t B)‖ ≤ ‖Φ j‖ * c j * Real.exp (-(μ * d j)) * ‖G t‖ := ha t j
    _ ≤ ‖Φ j‖ * c j * Real.exp (-(μ * d j)) * (2 * ‖B‖ * Real.exp (2 * K * t)) := by
        gcongr
        calc ‖G t‖ ≤ ‖G 0‖ * Real.exp (2 * K * t) := hgr
          _ ≤ 2 * ‖B‖ * Real.exp (2 * K * t) := by gcongr

end LiebRobinson
