import QTO.Contraction

/-!
# Right-localised segments and the telescoping estimate

`ℛ^{(i,j)}_k` replaces every map of the segment `𝓜^{(i,j)}` by a right approximant, the first
acting one with index `k + (j−1)N` and the last acting one with index `k`. Then

* `ℛ^{(i,j)}_k` maps `𝒜_{[1,k+jN]}` into `𝒜_{[1,k]}` and `ℛ(W T_{k+jN}Y) = ℛ(W) T_k Y`;
* if `4B S_N(k) / Λ₋ ≤ 1`:
  `Λ_{i,j}^{-1} ‖(𝓜^{(i,j)} − ℛ^{(i,j)}_k) X‖ ≤ (8B²/Λ₋) S_N(k) ‖X‖` and
  `Λ_{i,j}^{-1} ‖ℛ^{(i,j)}_k X‖ ≤ 4B ‖X‖`.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]

namespace Tilt

variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ} (T : Tilt C N ℓ K Ξ)

/-- Right-localised segments. -/
def Rseg : ℕ → ℕ → ℕ → PMap 𝔄
  | _, 0, _ => PMap.id
  | i, j + 1, k => (Rseg (i + 1) j k).comp ((T.q i).Mr (k + j * N))

lemma Rseg_zero (i k : ℕ) (X : 𝔄) : T.Rseg i 0 k X = X := rfl

lemma Rseg_succ (i j k : ℕ) (X : 𝔄) :
    T.Rseg i (j + 1) k X = T.Rseg (i + 1) j k ((T.q i).Mr (k + j * N) X) := rfl

/-- Peeling the last map. -/
lemma Rseg_succ' (i j k : ℕ) (X : 𝔄) :
    T.Rseg i (j + 1) k X = (T.q (i + j)).Mr k (T.Rseg i j (k + N) X) := by
  induction j generalizing i X with
  | zero => simp [Rseg_succ, Rseg_zero]
  | succ j ih =>
    rw [Rseg_succ, ih (i + 1), Rseg_succ]
    congr 2
    · ring_nf
    · congr 1; ring

/-- (F4) for segments: mapping property. -/
lemma Rseg_loc (i j k : ℕ) {X : 𝔄} (hX : X ∈ C.loc (I1 (k + j * N))) :
    T.Rseg i j k X ∈ C.loc (I1 k) := by
  induction j generalizing i X with
  | zero => rw [Rseg_zero]; simpa using hX
  | succ j ih =>
    rw [Rseg_succ]
    apply ih
    apply (T.q i).Mr_loc
    convert hX using 3; push_cast; ring

/-- (F4) for segments: factorisation. -/
lemma Rseg_factor (i j k : ℕ) (W Y : 𝔄) :
    T.Rseg i j k (W * C.T (k + j * N) Y) = T.Rseg i j k W * C.T k Y := by
  induction j generalizing i W with
  | zero => simp [Rseg_zero]
  | succ j ih =>
    rw [Rseg_succ, Rseg_succ]
    have : C.T (k + (j + 1) * N) Y = C.T (N + (k + j * N)) Y := by congr 1; ring
    rw [this, (T.q i).Mr_factor, ih]

/-- `Λ_{i,a+b} = Λ_{i,a} Λ_{i+a,b}`. -/
lemma Lam_add (i a b : ℕ) : T.Lam i (a + b) = T.Lam i a * T.Lam (i + a) b := by
  unfold Lam
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl; intro t _; congr 1; ring

/-- The `s`-th term of the telescoping sum (`j' = j − 1 − s` maps act before the replaced one). -/
def term (i k : ℕ) (X : 𝔄) (j s : ℕ) : 𝔄 :=
  T.Rseg (i + (j - 1 - s) + 1) s k
    ((T.q (i + (j - 1 - s))).M (T.Mseg i (j - 1 - s) X) -
      (T.q (i + (j - 1 - s))).Mr (k + s * N) (T.Mseg i (j - 1 - s) X))

/-- The telescoping identity. -/
lemma tele_identity (i j : ℕ) : ∀ (k : ℕ) (X : 𝔄),
    T.Mseg i j X - T.Rseg i j k X = ∑ s ∈ range j, T.term i k X j s := by
  induction j with
  | zero => intro k X; simp [Mseg_zero, Rseg_zero]
  | succ j ih =>
    intro k X
    rw [Mseg_succ', Rseg_succ', sum_range_succ']
    have h0 : T.term i k X (j + 1) 0 = (T.q (i + j)).M (T.Mseg i j X) -
        (T.q (i + j)).Mr k (T.Mseg i j X) := by
      simp [term, Rseg_zero]
    have hs : ∀ s ∈ range j, T.term i k X (j + 1) (s + 1) =
        (T.q (i + j)).Mr k (T.term i (k + N) X j s) := by
      intro s hs
      have hsj : s < j := mem_range.mp hs
      unfold term
      have e1 : j + 1 - 1 - (s + 1) = j - 1 - s := by omega
      rw [e1, Rseg_succ']
      have e2 : i + (j - 1 - s) + 1 + s = i + j := by omega
      rw [e2]
      congr 3
      ring
    rw [sum_congr rfl hs, ← PMap.map_sum, ← ih (k + N) X, h0, PMap.map_sub]
    abel

/-- Partial sums of `Ξ` along an arithmetic progression are bounded by `S_N(k)`. -/
lemma partial_le_S (hΞ : TailFn Ξ N) (k j : ℕ) :
    ∑ s ∈ range j, Ξ (k + s * N) ≤ Ssum Ξ N k :=
  (hΞ.summ k).sum_le_tsum _ (fun s _ => hΞ.nonneg _)

/-- **Telescoping estimate.** -/
theorem telescope (hS : Standing Ξ N ℓ K) (k : ℕ)
    (hk : 4 * T.B * Ssum Ξ N k / T.Lm ≤ 1) (j : ℕ) : ∀ (i : ℕ) (X : 𝔄),
    ‖T.Mseg i j X - T.Rseg i j k X‖ ≤ 8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * ‖X‖ ∧
    ‖T.Rseg i j k X‖ ≤ 4 * T.B * T.Lam i j * ‖X‖ := by
  have hK0 : 0 < K := by linarith [hS.K1]
  have hB := T.B_pos
  have hB1 := T.one_le_B
  have hLm := T.Lm_pos
  have hZ := C.Z_pos N
  have hS0 := hS.tail.S_nonneg k
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i X
  have hdiff : ‖T.Mseg i j X - T.Rseg i j k X‖ ≤
      8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * ‖X‖ := by
    rw [T.tele_identity i j k X]
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ s ∈ range j, ‖T.term i k X j s‖ ≤
        8 * T.B ^ 2 / T.Lm * Ξ (k + s * N) * T.Lam i j * ‖X‖ := by
      intro s hs
      have hsj : s < j := mem_range.mp hs
      set j' := j - 1 - s
      set t := i + j'
      set Y := T.Mseg i j' X
      have hR := (ih s hsj (t + 1) ((T.q t).M Y - (T.q t).Mr (k + s * N) Y)).2
      have hF3 := (T.q t).F3r hK0 (k + s * N) Y
      have hY := T.norm_Mseg i j' X
      have hZlam : C.Z N ≤ T.lam t / T.Lm := by
        rw [le_div_iff₀ hLm]; linarith [T.lam_lo t]
      have hLam : T.Lam (t + 1) s * T.lam t * T.Lam i j' = T.Lam i j := by
        have : j = j' + 1 + s := by omega
        rw [this, Lam_add, Lam_succ']
        simp only [t]; ring
      unfold term
      calc ‖T.Rseg (t + 1) s k ((T.q t).M Y - (T.q t).Mr (k + s * N) Y)‖
          ≤ 4 * T.B * T.Lam (t + 1) s * ‖(T.q t).M Y - (T.q t).Mr (k + s * N) Y‖ := hR
        _ ≤ 4 * T.B * T.Lam (t + 1) s * (C.Z N * Ξ (k + s * N) * ‖Y‖) :=
            mul_le_mul_of_nonneg_left hF3 (by have := T.Lam_pos (t + 1) s; positivity)
        _ ≤ 4 * T.B * T.Lam (t + 1) s * (T.lam t / T.Lm * Ξ (k + s * N) *
              (2 * T.B * T.Lam i j' * ‖X‖)) := by
            have hΞ := hS.tail.nonneg (k + s * N)
            have := T.Lam_pos (t + 1) s
            have := T.lam_pos t
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hZlam hΞ) hY (norm_nonneg _)
              (by positivity)
        _ = 8 * T.B ^ 2 / T.Lm * Ξ (k + s * N) *
              (T.Lam (t + 1) s * T.lam t * T.Lam i j') * ‖X‖ := by ring
        _ = 8 * T.B ^ 2 / T.Lm * Ξ (k + s * N) * T.Lam i j * ‖X‖ := by rw [hLam]
    refine le_trans (sum_le_sum hterm) ?_
    rw [← sum_mul, ← sum_mul, ← mul_sum]
    have := partial_le_S hS.tail k j
    have := T.Lam_pos i j
    gcongr
  refine ⟨hdiff, ?_⟩
  have hM := T.norm_Mseg i j X
  calc ‖T.Rseg i j k X‖ ≤ ‖T.Mseg i j X‖ + ‖T.Mseg i j X - T.Rseg i j k X‖ := by
        have := norm_sub_le (T.Mseg i j X) (T.Mseg i j X - T.Rseg i j k X)
        rwa [sub_sub_cancel] at this
    _ ≤ 2 * T.B * T.Lam i j * ‖X‖ + 8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * ‖X‖ :=
        add_le_add hM hdiff
    _ ≤ 4 * T.B * T.Lam i j * ‖X‖ := by
        have h1 : 8 * T.B ^ 2 / T.Lm * Ssum Ξ N k ≤ 2 * T.B := by
          have : 8 * T.B ^ 2 / T.Lm * Ssum Ξ N k = 2 * T.B * (4 * T.B * Ssum Ξ N k / T.Lm) := by
            field_simp; ring
          rw [this]; nlinarith
        have hΛ := T.Lam_pos i j
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hΛ.le (norm_nonneg X))
        have e1 : 8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * (T.Lam i j * ‖X‖) =
            8 * T.B ^ 2 / T.Lm * Ssum Ξ N k * T.Lam i j * ‖X‖ := by ring
        have e2 : 2 * T.B * (T.Lam i j * ‖X‖) = 2 * T.B * T.Lam i j * ‖X‖ := by ring
        linarith

end Tilt

end QTO
