import QTO.DecayCorr

/-!
# Finite-volume decay of correlations (Eq. (finiteClustering) of the analyticity section)

For `X ∈ 𝒜_{[1,b]}`, `Y ∈ 𝒜_{[1,c]}` and every volume `a ≥ b + r + c`:

  `|ω^{[1,a]}(X T_{b+r}Y) − ω^{[1,a]}(X) ω^{[1,a]}(T_{b+r}Y)| ≤ Δ_fin(r) ‖X‖ ‖Y‖`,

**uniformly in `a`, `b` and `c`**.  Here
`Δ_fin(r) = min{6, 128 D⁶ E(r)}` when `r ≥ 2N` and `S_ε(⌊r/2⌋)` is small, and `6` otherwise, with

  `E(r) = 8K²D⁶ S_ε(⌊r/2⌋) + 16K²D⁶ S_N(⌊r/2⌋) + η_N(⌊r/2N⌋ − 1)`.

`Δ_fin` is antitone and `Δ_fin(r) → 0` (`Δfin_anti`, `Δfin_tendsto`).

The transfer operators eat the chain from the left, so `X` is integrated out first and
`T_{b+r}Y`, which may touch the right end of `[1,a]`, survives to the end.  After `j ≈ (b + r/2)/N`
steps, with `m = a − jN ≥ r/2` sites left, three estimates combine:

1. finite volume → infinite volume (`finiteVolume`, error `S_ε(m)`);
2. decoupling of `W` from `T_{b+r}Y` (`Tilt.decouple`, error `S_N(k)`, `k ≥ r/2`);
3. forgetting `μ^{-j}L^jW → ρ_H(W) h_N` (`forget`, error `η_N`).

This gives, for `W ∈ {X, 𝟙}` and `Y' ∈ {Y, 𝟙}` (`core`),

  `‖μ^{-j} L^{[j]}(W T_{b+r}Y') − ρ_H(W) h_N T_kY'‖ ≤ E(r)`.

By the Hastings ratio formula `ω^{[1,a]}(Q) = ω^{[1,m]}(L^{[j]}Q)/ω^{[1,m]}(L^{[j]}𝟙)`, all four
expectations are ratios of numbers `u(W,Y') ≈ ρ_H(W) g(Y')` with the **same** `g(Y') = ω^{[1,m]}(h_N T_kY')`.
In the covariance the leading terms cancel exactly: `ρ_H(X)g(Y)g(𝟙) − ρ_H(X)g(𝟙)g(Y) = 0`.
-/

open Set Filter Topology Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace QTO

variable {𝔄 : Type*} [CStarAlgebra 𝔄] [PartialOrder 𝔄] [StarOrderedRing 𝔄] [Nontrivial 𝔄]
variable {C : Chain 𝔄} {N ℓ : ℕ} {K : ℝ} {Ξ : ℕ → ℝ}

namespace Hastings

variable {G : Gibbs C} {q : QBPType C N ℓ K Ξ}
variable (H : Hastings G q) (hS : Standing Ξ N ℓ K) (hTH : q.Thresh hS)

/-- The error function `E(r)`. -/
def Efin (r : ℕ) : ℝ :=
  8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N (r / 2) + 16 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N (r / 2) +
    q.forget hS hTH (r / (2 * N) - 1)

open Classical in
/-- The finite-volume correlation profile `Δ_fin(r)`. -/
def Δfin (r : ℕ) : ℝ :=
  if 2 * N ≤ r ∧ H.Small (r / 2) then min 6 (128 * Dc K ^ 6 * H.Efin hS hTH r) else 6

lemma Efin_nonneg (r : ℕ) : 0 ≤ H.Efin hS hTH r := by
  have hK : 0 < K := by linarith [hS.K1]
  have hD := Dc_pos hS.K1
  have := H.ε_tail.S_nonneg (r / 2)
  have := hS.tail.S_nonneg (r / 2)
  have := q.forget_nonneg hS hTH (r / (2 * N) - 1)
  unfold Efin; positivity

include hS hTH

/-- **Core estimate.**  After `j` transfer steps the observable `W T_{b+r}Y` is, up to `E(r)`,
`ρ_H(W) h_N T_kY`. -/
lemma core {b r c a j0 j k m : ℕ} (hb : b ≤ j0 * N) (hj : j = j0 + (r / (2 * N) - 1))
    (hk : k + j * N = b + r) (hk2 : r / 2 ≤ k) (hm : m + j * N = a) (hmk : r / 2 ≤ m)
    (habc : b + r + c ≤ a) (hsm : H.Small (r / 2))
    {W Y : 𝔄} (hW : W ∈ C.loc (I1 b)) (hWn : ‖W‖ ≤ 1) (hY : Y ∈ C.loc (I1 c)) (hYn : ‖Y‖ ≤ 1) :
    ‖(q.mu ^ j)⁻¹ • H.Fseq m j (W * C.T (b + r) Y) -
      q.rhoH hS hTH W • (q.hN hS hTH * C.T k Y)‖ ≤ H.Efin hS hTH r := by
  have hμ := q.mu_pos hS hTH
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  set c' : ℝ := (q.mu ^ j)⁻¹
  have hc : 0 < c' := by positivity
  set Q := W * C.T (b + r) Y
  have hQ : Q ∈ C.loc (I1 (m + j * N)) := by
    rw [hm]
    refine C.mul_mem (C.loc_I1_mono (by omega) hW) ?_
    exact C.loc_I1_mono habc (C.T_loc (b + r) c Y hY)
  have hQn : ‖Q‖ ≤ 1 := by
    have := norm_mul_le W (C.T (b + r) Y)
    rw [C.T_norm] at this
    nlinarith [norm_nonneg W, norm_nonneg Y]
  -- (1) finite volume
  have f1 := H.finiteVolume hS hTH j m (H.Small_mono hS hmk hsm) Q hQ
  have hSε : Ssum H.ε N m ≤ Ssum H.ε N (r / 2) := H.ε_tail.S_anti hmk
  have hSε0 := H.ε_tail.S_nonneg m
  have e1 : ‖c' • H.Fseq m j Q - c' • q.Lit j Q‖ ≤ 8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N (r / 2) := by
    refine le_trans f1 ?_
    calc 8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N m * ‖Q‖ ≤ 8 * K ^ 2 * Dc K ^ 6 * Ssum H.ε N m * 1 := by
          gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  -- (2) decoupling
  set T := q.hTilt hS hTH
  have hdec := T.decouple hS 0 j k W Y
  rw [q.Mseg_eq_Lit T (fun _ => rfl), q.Mseg_eq_Lit T (fun _ => rfl), q.hTilt_Lam, q.hTilt_B] at hdec
  have hLm : T.Lm = (K ^ 2 * Dc K ^ 2)⁻¹ := rfl
  rw [hLm, hk] at hdec
  have hSΞ : Ssum Ξ N k ≤ Ssum Ξ N (r / 2) := hS.tail.S_anti hk2
  have hSΞ0 := hS.tail.S_nonneg k
  have e2 : ‖c' • (q.Lit j Q - q.Lit j W * C.T k Y)‖ ≤ 16 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N (r / 2) := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    have hWY : ‖W‖ * ‖Y‖ ≤ 1 := by nlinarith [norm_nonneg W, norm_nonneg Y]
    have h16 : 16 * (Dc K ^ 2) ^ 2 / (K ^ 2 * Dc K ^ 2)⁻¹ = 16 * K ^ 2 * Dc K ^ 6 := by
      rw [div_inv_eq_mul]; ring
    rw [h16] at hdec
    calc c' * ‖q.Lit j Q - q.Lit j W * C.T k Y‖
        ≤ c' * (16 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N k * q.mu ^ j * (‖W‖ * ‖Y‖)) :=
          mul_le_mul_of_nonneg_left hdec hc.le
      _ = 16 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N k * (‖W‖ * ‖Y‖) := by
          simp only [c']; field_simp
      _ ≤ 16 * K ^ 2 * Dc K ^ 6 * Ssum Ξ N (r / 2) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSΞ (by positivity)) hWY
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (by positivity) (hS.tail.S_nonneg _))
      _ = _ := mul_one _
  -- (3) forgetting
  have hF := q.le_forget hS hTH (n := r / (2 * N) - 1) (j := j) hb (by omega) hW hWn
  have e3 : ‖(c' • q.Lit j W - q.rhoH hS hTH W • q.hN hS hTH) * C.T k Y‖ ≤
      q.forget hS hTH (r / (2 * N) - 1) := by
    refine le_trans (norm_mul_le _ _) ?_
    rw [C.T_norm]
    calc _ ≤ q.forget hS hTH (r / (2 * N) - 1) * 1 :=
          mul_le_mul hF hYn (norm_nonneg _) (q.forget_nonneg hS hTH _)
      _ = _ := mul_one _
  -- assemble
  have e : c' • H.Fseq m j Q - q.rhoH hS hTH W • (q.hN hS hTH * C.T k Y) =
      (c' • H.Fseq m j Q - c' • q.Lit j Q) + c' • (q.Lit j Q - q.Lit j W * C.T k Y) +
        (c' • q.Lit j W - q.rhoH hS hTH W • q.hN hS hTH) * C.T k Y := by
    rw [sub_mul, smul_mul_assoc, smul_mul_assoc, smul_sub]
    abel
  rw [e]
  unfold Efin
  calc _ ≤ ‖c' • H.Fseq m j Q - c' • q.Lit j Q‖ + ‖c' • (q.Lit j Q - q.Lit j W * C.T k Y)‖ +
        ‖(c' • q.Lit j W - q.rhoH hS hTH W • q.hN hS hTH) * C.T k Y‖ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add e1 e2) e3

omit hS hTH in
/-- Six-term estimate for the numerator of the covariance. -/
lemma num_bound {ρ gY g1 α β γ δ : ℂ} {E D : ℝ} (hD : 1 ≤ D) (hE : 0 ≤ E) (hE4 : E ≤ D)
    (hρ : ‖ρ‖ ≤ 2) (hgY : ‖gY‖ ≤ 2 * D) (hg1 : ‖g1‖ ≤ 2 * D)
    (hα : ‖α‖ ≤ 2 * E) (hβ : ‖β‖ ≤ 2 * E) (hγ : ‖γ‖ ≤ 2 * E) (hδ : ‖δ‖ ≤ 2 * E) :
    ‖(ρ * gY + α) * (g1 + β) - (ρ * g1 + γ) * (gY + δ)‖ ≤ 32 * D * E := by
  have e : (ρ * gY + α) * (g1 + β) - (ρ * g1 + γ) * (gY + δ) =
      ρ * gY * β + α * g1 + α * β - ρ * g1 * δ - γ * gY - γ * δ := by ring
  rw [e]
  have b1 : ‖ρ * gY * β‖ ≤ 2 * (2 * D) * (2 * E) := by
    rw [norm_mul, norm_mul]; gcongr
  have b2 : ‖α * g1‖ ≤ 2 * E * (2 * D) := by rw [norm_mul]; gcongr
  have b3 : ‖α * β‖ ≤ 2 * E * (2 * E) := by rw [norm_mul]; gcongr
  have b4 : ‖ρ * g1 * δ‖ ≤ 2 * (2 * D) * (2 * E) := by
    rw [norm_mul, norm_mul]; gcongr
  have b5 : ‖γ * gY‖ ≤ 2 * E * (2 * D) := by rw [norm_mul]; gcongr
  have b6 : ‖γ * δ‖ ≤ 2 * E * (2 * E) := by rw [norm_mul]; gcongr
  have := norm_sub_le (ρ * gY * β + α * g1 + α * β - ρ * g1 * δ - γ * gY) (γ * δ)
  have := norm_sub_le (ρ * gY * β + α * g1 + α * β - ρ * g1 * δ) (γ * gY)
  have := norm_sub_le (ρ * gY * β + α * g1 + α * β) (ρ * g1 * δ)
  have := norm_add₃_le (a := ρ * gY * β) (b := α * g1) (c := α * β)
  nlinarith

/-- **Finite-volume clustering** for normalised observables. -/
theorem corr_fin_unit {b r c a : ℕ} (habc : b + r + c ≤ a) {X Y : 𝔄} (hX : X ∈ C.loc (I1 b))
    (hXn : ‖X‖ ≤ 1) (hY : Y ∈ C.loc (I1 c)) (hYn : ‖Y‖ ≤ 1) :
    ‖G.ω a (X * C.T (b + r) Y) - G.ω a X * G.ω a (C.T (b + r) Y)‖ ≤ H.Δfin hS hTH r := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have hD1 := one_le_Dc hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  -- the trivial bound
  have htriv : ‖G.ω a (X * C.T (b + r) Y) - G.ω a X * G.ω a (C.T (b + r) Y)‖ ≤ 6 := by
    have h1 : ‖G.ω a (X * C.T (b + r) Y)‖ ≤ 2 := by
      refine le_trans (G.norm_ω_le a _) ?_
      have := norm_mul_le X (C.T (b + r) Y)
      rw [C.T_norm] at this
      nlinarith [norm_nonneg X, norm_nonneg Y]
    have h2 : ‖G.ω a X‖ ≤ 2 := le_trans (G.norm_ω_le a X) (by linarith)
    have h3 : ‖G.ω a (C.T (b + r) Y)‖ ≤ 2 :=
      le_trans (G.norm_ω_le a _) (by rw [C.T_norm]; linarith)
    calc _ ≤ ‖G.ω a (X * C.T (b + r) Y)‖ + ‖G.ω a X * G.ω a (C.T (b + r) Y)‖ := norm_sub_le _ _
      _ ≤ 2 + 2 * 2 := by rw [norm_mul]; gcongr
      _ = 6 := by norm_num
  unfold Δfin
  split_ifs with hcond
  swap
  · exact htriv
  obtain ⟨hr, hsm⟩ := hcond
  refine le_min htriv ?_
  set E := H.Efin hS hTH r
  have hE0 : 0 ≤ E := H.Efin_nonneg hS hTH r
  by_cases hEs : (Dc K ^ 2)⁻¹ / 4 < E
  · -- `E` is not small: the trivial bound suffices
    refine le_trans htriv ?_
    have h1 : 6 ≤ 32 * Dc K ^ 4 := by nlinarith [one_le_pow₀ (n := 4) hD1]
    have h2 : 32 * Dc K ^ 4 ≤ 128 * Dc K ^ 6 * E := by
      have h3 : (Dc K ^ 2)⁻¹ * Dc K ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
      have : 128 * Dc K ^ 6 * ((Dc K ^ 2)⁻¹ / 4) = 32 * Dc K ^ 4 := by field_simp; ring
      nlinarith [pow_pos hD 6]
    linarith
  push_neg at hEs
  -- choice of the number of transfer steps
  set t := r / (2 * N)
  set u := b / N
  set n := t - 1
  set j := u + 1 + n
  have ht1 : 1 ≤ t := (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have htN : t * (2 * N) ≤ r := Nat.div_mul_le_self r (2 * N)
  have huN : u * N ≤ b := Nat.div_mul_le_self b N
  have hbu : b < u * N + N := Nat.lt_div_mul_add hN
  have hjN : j * N ≤ b + r / 2 := by
    have e : j * N = u * N + t * N := by
      simp only [j, n]; rw [show u + 1 + (t - 1) = u + t by omega]; ring
    rw [e]
    have : t * N ≤ r / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; linarith [show t * (2 * N) = t * N * 2 by ring]
    omega
  set k := b + r - j * N
  set m := a - j * N
  have hk : k + j * N = b + r := by omega
  have hk2 : r / 2 ≤ k := by omega
  have hm : m + j * N = a := by omega
  have hmk : r / 2 ≤ m := by omega
  have hb0 : b ≤ (u + 1) * N := by nlinarith
  have hjj : j = (u + 1) + (r / (2 * N) - 1) := rfl
  -- the four core estimates
  have hc1 : (1 : 𝔄) ∈ C.loc (I1 b) := C.one_mem _
  have hc1' : (1 : 𝔄) ∈ C.loc (I1 c) := C.one_mem _
  have hn1 : ‖(1 : 𝔄)‖ ≤ 1 := by rw [norm_one]
  have cXY := H.core hS hTH hb0 hjj hk hk2 hm hmk habc hsm hX hXn hY hYn
  have cX1 := H.core hS hTH hb0 hjj hk hk2 hm hmk habc hsm hX hXn hc1' hn1
  have c1Y := H.core hS hTH hb0 hjj hk hk2 hm hmk habc hsm hc1 hn1 hY hYn
  have c11 := H.core hS hTH hb0 hjj hk hk2 hm hmk habc hsm hc1 hn1 hc1' hn1
  set cμ : ℝ := (q.mu ^ j)⁻¹
  have hcμ : 0 < cμ := by have := q.mu_pos hS hTH; positivity
  set V : 𝔄 → 𝔄 := fun Q => cμ • H.Fseq m j Q
  set hN' := q.hN hS hTH
  set ρ := q.rhoH hS hTH
  have hρ1 : ρ 1 = 1 := q.rhoH_one hS hTH
  set g : 𝔄 → ℂ := fun Y' => G.ω m (hN' * C.T k Y')
  -- numbers
  have hT1 : ∀ s, C.T s (1 : 𝔄) = 1 := fun s => map_one (C.T s)
  have hu : ∀ W Y', ‖V (W * C.T (b + r) Y') - ρ W • (hN' * C.T k Y')‖ ≤ E →
      ‖G.ω m (V (W * C.T (b + r) Y')) - ρ W * g Y'‖ ≤ 2 * E := by
    intro W Y' h
    have := G.norm_ω_le m (V (W * C.T (b + r) Y') - ρ W • (hN' * C.T k Y'))
    rw [G.ω_sub, G.ω_smul] at this
    linarith
  have aXY := hu X Y cXY
  have aX1 := hu X 1 cX1
  have a1Y := hu 1 Y c1Y
  have a11 := hu 1 1 c11
  rw [hT1, mul_one] at aX1 a11
  rw [one_mul] at a1Y
  rw [hρ1, one_mul] at a1Y a11
  -- `g(𝟙) = ω^{[1,m]}(h_N) ≥ D^{-2}`
  obtain ⟨w, hw0, hw1⟩ := G.ω_lower m (q.hN_ge hS hTH)
  have hg1 : g 1 = w := by simp only [g, hT1, mul_one]; exact hw0
  have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hw1
  have hgn : ∀ Y', ‖Y'‖ ≤ 1 → ‖g Y'‖ ≤ 2 * Dc K ^ 2 := by
    intro Y' hY'
    refine le_trans (G.norm_ω_le m _) ?_
    have := norm_mul_le hN' (C.T k Y')
    rw [C.T_norm] at this
    have := q.norm_hN_le hS hTH
    nlinarith [norm_nonneg hN', norm_nonneg Y']
  have hρX : ‖ρ X‖ ≤ 2 := le_trans (q.norm_rhoH_le hS hTH X) (by linarith)
  -- ratios
  have hratio : ∀ Q, Q ∈ C.loc (I1 (m + j * N)) →
      G.ω a Q = G.ω m (V Q) / G.ω m (V 1) := by
    intro Q hQ
    rw [← hm, H.ratio m j Q hQ]
    have hcc : (cμ : ℂ) ≠ 0 := by exact_mod_cast hcμ.ne'
    simp only [V, ← Complex.coe_smul, G.ω_smul]
    field_simp
  have hloc : ∀ W Y', W ∈ C.loc (I1 b) → Y' ∈ C.loc (I1 c) →
      W * C.T (b + r) Y' ∈ C.loc (I1 (m + j * N)) := by
    intro W Y' hW hY'
    rw [hm]
    exact C.mul_mem (C.loc_I1_mono (by omega) hW) (C.loc_I1_mono habc (C.T_loc (b + r) c Y' hY'))
  have rXY := hratio _ (hloc X Y hX hY)
  have rX := hratio _ (hloc X 1 hX hc1')
  have rY := hratio _ (hloc 1 Y hc1 hY)
  rw [hT1, mul_one] at rX
  rw [one_mul] at rY
  -- denominators
  set u11 := G.ω m (V 1)
  set uXY := G.ω m (V (X * C.T (b + r) Y))
  set uX1 := G.ω m (V X)
  set u1Y := G.ω m (V (C.T (b + r) Y))
  have hu11low : (Dc K ^ 2)⁻¹ / 2 ≤ ‖u11‖ := by
    have h1 : ‖u11 - w‖ ≤ 2 * E := by rw [← hg1]; exact a11
    have h2 : (Dc K ^ 2)⁻¹ ≤ ‖(w : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hwpos.le]; exact hw1
    have := norm_sub_norm_le (w : ℂ) u11
    rw [norm_sub_rev] at this
    linarith
  have hu110 : u11 ≠ 0 := by
    intro h; rw [h, norm_zero] at hu11low
    have : 0 < (Dc K ^ 2)⁻¹ := by positivity
    linarith
  rw [rXY, rX, rY]
  have e : uXY / u11 - uX1 / u11 * (u1Y / u11) = (uXY * u11 - uX1 * u1Y) / u11 ^ 2 := by
    field_simp
  rw [e, norm_div, norm_pow]
  -- numerator
  have hnum : ‖uXY * u11 - uX1 * u1Y‖ ≤ 32 * Dc K ^ 2 * E := by
    have hE4 : E ≤ Dc K ^ 2 := by
      have : (Dc K ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
      have : 1 ≤ Dc K ^ 2 := one_le_pow₀ hD1
      linarith
    have key := num_bound (ρ := ρ X) (gY := g Y) (g1 := g 1) (α := uXY - ρ X * g Y)
      (β := u11 - g 1) (γ := uX1 - ρ X * g 1) (δ := u1Y - g Y) (one_le_pow₀ hD1) hE0 hE4 hρX
      (hgn Y hYn) (hgn 1 hn1) aXY a11 aX1 a1Y
    have e2 : (ρ X * g Y + (uXY - ρ X * g Y)) * (g 1 + (u11 - g 1)) -
        (ρ X * g 1 + (uX1 - ρ X * g 1)) * (g Y + (u1Y - g Y)) = uXY * u11 - uX1 * u1Y := by ring
    rwa [e2] at key
  rw [div_le_iff₀ (by positivity)]
  have hsq : ((Dc K ^ 2)⁻¹ / 2) ^ 2 ≤ ‖u11‖ ^ 2 := by
    have : 0 ≤ (Dc K ^ 2)⁻¹ / 2 := by positivity
    gcongr
  have e3 : 128 * Dc K ^ 6 * E * ((Dc K ^ 2)⁻¹ / 2) ^ 2 = 32 * Dc K ^ 2 * E := by
    field_simp; ring
  calc ‖uXY * u11 - uX1 * u1Y‖ ≤ 32 * Dc K ^ 2 * E := hnum
    _ = 128 * Dc K ^ 6 * E * ((Dc K ^ 2)⁻¹ / 2) ^ 2 := e3.symm
    _ ≤ 128 * Dc K ^ 6 * E * ‖u11‖ ^ 2 := by
        have : 0 ≤ 128 * Dc K ^ 6 * E := by positivity
        gcongr

omit hS hTH in
lemma cov_smul (a s : ℕ) (x y : ℂ) (X Y : 𝔄) :
    G.ω a ((x • X) * C.T s (y • Y)) - G.ω a (x • X) * G.ω a (C.T s (y • Y)) =
      (x * y) * (G.ω a (X * C.T s Y) - G.ω a X * G.ω a (C.T s Y)) := by
  simp only [map_smul, smul_mul_smul_comm, G.ω_smul]
  ring

/-- **Finite-volume clustering, Eq. (finiteClustering).**  For `X ∈ 𝒜_{[1,b]}`, `Y ∈ 𝒜_{[1,c]}`
and every `a ≥ b + r + c`:
`|ω^{[1,a]}(X T_{b+r}Y) − ω^{[1,a]}(X) ω^{[1,a]}(T_{b+r}Y)| ≤ Δ_fin(r) ‖X‖ ‖Y‖`,
uniformly in `a`, `b`, `c`. -/
theorem corr_fin {b r c a : ℕ} (habc : b + r + c ≤ a) {X Y : 𝔄} (hX : X ∈ C.loc (I1 b))
    (hY : Y ∈ C.loc (I1 c)) :
    ‖G.ω a (X * C.T (b + r) Y) - G.ω a X * G.ω a (C.T (b + r) Y)‖ ≤
      H.Δfin hS hTH r * ‖X‖ * ‖Y‖ := by
  have hω0 : G.ω a 0 = 0 := by unfold Gibbs.ω; simp
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [hω0]
  rcases eq_or_ne Y 0 with rfl | hY0
  · simp [hω0]
  have hx : 0 < ‖X‖ := norm_pos_iff.mpr hX0
  have hy : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
  obtain ⟨X', hX'def⟩ : ∃ X', X' = ((‖X‖ : ℂ)⁻¹) • X := ⟨_, rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y', Y' = ((‖Y‖ : ℂ)⁻¹) • Y := ⟨_, rfl⟩
  have hX' : X' ∈ C.loc (I1 b) := hX'def ▸ (C.loc _).smul_mem hX _
  have hY' : Y' ∈ C.loc (I1 c) := hY'def ▸ (C.loc _).smul_mem hY _
  have hn : ∀ Z : 𝔄, 0 < ‖Z‖ → ‖((‖Z‖ : ℂ)⁻¹) • Z‖ ≤ 1 := by
    intro Z hZ
    simp only [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hZ.le]
    rw [inv_mul_cancel₀ hZ.ne']
  have h := H.corr_fin_unit hS hTH habc hX' (hX'def ▸ hn X hx) hY' (hY'def ▸ hn Y hy)
  have eX : ((‖X‖ : ℂ)) • X' = X := by
    rw [hX'def, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hx.ne'), one_smul]
  have eY : ((‖Y‖ : ℂ)) • Y' = Y := by
    rw [hY'def, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hy.ne'), one_smul]
  have e := cov_smul (G := G) a (b + r) (‖X‖ : ℂ) (‖Y‖ : ℂ) X' Y'
  rw [eX, eY] at e
  rw [e, norm_mul]
  have : ‖((‖X‖ : ℂ) * ‖Y‖)‖ = ‖X‖ * ‖Y‖ := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.le,
      Real.norm_of_nonneg hy.le]
  rw [this]
  calc ‖X‖ * ‖Y‖ * _ ≤ ‖X‖ * ‖Y‖ * H.Δfin hS hTH r := by gcongr
    _ = _ := by ring

omit hS hTH in
include hS in
lemma Small_eventually : ∃ m0, H.Small m0 := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  have h := (H.ε_tail.S_tendsto hN).const_mul (2 * Dc K ^ 2 * (K ^ 2 * Dc K ^ 2))
  rw [mul_zero] at h
  obtain ⟨m0, hm0⟩ := (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨m0, hm0.le⟩

lemma Δfin_anti : Antitone (H.Δfin hS hTH) := by
  intro r r' hrr
  have hD := Dc_pos hS.K1
  have hK : 0 < K := by linarith [hS.K1]
  unfold Δfin
  split_ifs with h1 h2 h2
  · apply min_le_min le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Efin
    have hs := hS.tail.S_anti (Nat.div_le_div_right (c := 2) hrr)
    have hε := H.ε_tail.S_anti (Nat.div_le_div_right (c := 2) hrr)
    have hf := q.forget_anti hS hTH (Nat.sub_le_sub_right (Nat.div_le_div_right (c := 2 * N) hrr) 1)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hε (by positivity))
      (mul_le_mul_of_nonneg_left hs (by positivity))) hf
  · exact min_le_left _ _
  · exact absurd ⟨by omega, H.Small_mono hS (Nat.div_le_div_right hrr) h2.2⟩ h1
  · exact le_rfl

/-- `Δ_fin(r) → 0`. -/
theorem Δfin_tendsto : Tendsto (H.Δfin hS hTH) atTop (𝓝 0) := by
  have hN : 0 < N := by have := hS.hℓ; omega
  have hD := Dc_pos hS.K1
  have h1 : Tendsto (fun r : ℕ => r / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun a ha => by omega⟩
  have h2 : Tendsto (fun r : ℕ => r / (2 * N) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨(b + 1) * (2 * N), fun a ha => by
      have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * N)).mpr ha; omega⟩
  have hE : Tendsto (H.Efin hS hTH) atTop (𝓝 0) := by
    have := ((((H.ε_tail.S_tendsto hN).comp h1).const_mul (8 * K ^ 2 * Dc K ^ 6)).add
      (((hS.tail.S_tendsto hN).comp h1).const_mul (16 * K ^ 2 * Dc K ^ 6))).add
      ((q.forget_tendsto hS hTH).comp h2)
    unfold Efin
    simpa using this
  have hm : Tendsto (fun r => min 6 (128 * Dc K ^ 6 * H.Efin hS hTH r)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (6 : ℝ))).min (hE.const_mul (128 * Dc K ^ 6))
    simpa using this
  obtain ⟨m0, hm0⟩ := H.Small_eventually hS
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * N), eventually_ge_atTop (2 * m0)] with r hr hr'
  unfold Δfin
  rw [if_pos ⟨hr, H.Small_mono hS (by omega) hm0⟩]

end Hastings

end QTO
