module

public import RieszChaos.Estimates.MicroDefs
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace ContDiff

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Item 1 of PART S: smooth cut-off symbols with polynomial-scale bounds

`gfs_bump` is a fixed smooth bump on `Phase`, equal to one on `‖z‖ ≤ 1` and zero
on `‖z‖ ≥ 2`. The scaled cut-off `gfs_cut R z = gfs_bump (R⁻¹ • z)` equals one on
`‖z‖ ≤ R` and vanishes on `‖z‖ ≥ 2R`. For a symbol `A` with polynomial bounds the
cut symbol `gfs_sym A R z = gfs_cut R z • A z` is bounded and Lipschitz (for the
phase distance) with constants polynomial in `R`; with `R = N^δ` and `δ` small,
the constants are `≤ C N^ε`. -/

/-- The fixed bump: `1` on the unit ball, `0` outside the ball of radius `2`. -/
noncomputable def gfs_bump : ContDiffBump (0 : Phase) := ⟨1, 2, one_pos, one_lt_two⟩

lemma gfs_bump_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => gfs_bump z) :=
  gfs_bump.contDiff

lemma gfs_bump_nonneg (z : Phase) : 0 ≤ gfs_bump z := gfs_bump.nonneg

lemma gfs_bump_le_one (z : Phase) : gfs_bump z ≤ 1 := gfs_bump.le_one

lemma gfs_bump_eq_zero {z : Phase} (h : 2 ≤ ‖z‖) : gfs_bump z = 0 := by
  apply gfs_bump.zero_of_le_dist
  rw [dist_zero_right]
  exact h

/-- The Lipschitz constant of the fixed bump (it is smooth with compact support). -/
lemma gfs_bump_lip : ∃ M : NNReal, LipschitzWith M (fun z : Phase => gfs_bump z) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    gfs_bump.hasCompactSupport gfs_bump_contDiff (by simp)
  exact ⟨C, hC⟩

/-- The scaled cut-off. -/
noncomputable def gfs_cut (R : ℝ) (z : Phase) : ℝ := gfs_bump ((R⁻¹) • z)

/-- The cut symbol `gfs_cut R z • A z`. -/
noncomputable def gfs_sym (A : Phase → Pos) (R : ℝ) (z : Phase) : Pos :=
  gfs_cut R z • A z

lemma gfs_cut_nonneg (R : ℝ) (z : Phase) : 0 ≤ gfs_cut R z := gfs_bump_nonneg _

lemma gfs_cut_le_one (R : ℝ) (z : Phase) : gfs_cut R z ≤ 1 := gfs_bump_le_one _

lemma gfs_cut_eq_zero {R : ℝ} (hR : 0 < R) {z : Phase} (h : 2 * R ≤ ‖z‖) :
    gfs_cut R z = 0 := by
  unfold gfs_cut
  apply gfs_bump_eq_zero
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_eq_div]
  rw [le_div_iff₀ hR]
  linarith

lemma gfs_cut_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gfs_cut R) := by
  unfold gfs_cut
  have hl : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => R⁻¹ • z) :=
    (contDiff_id.const_smul R⁻¹)
  exact gfs_bump_contDiff.comp hl

/-- The scaled cut-off is `M/R`-Lipschitz. -/
lemma gfs_cut_lipschitz {M : NNReal} (hM : LipschitzWith M (fun z : Phase => gfs_bump z))
    {R : ℝ} (hR : 0 < R) :
    LipschitzWith (Real.toNNReal ((M : ℝ) * R⁻¹)) (gfs_cut R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold gfs_cut
  have h1 := hM.dist_le_mul (R⁻¹ • x) (R⁻¹ • y)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at h1
  rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg M) (inv_pos.mpr hR).le)]
  calc dist (gfs_bump (R⁻¹ • x)) (gfs_bump (R⁻¹ • y))
      ≤ (M : ℝ) * (R⁻¹ * dist x y) := h1
    _ = ((M : ℝ) * R⁻¹) * dist x y := by ring

/-- Pointwise derivative bound of the scaled cut-off. -/
lemma gfs_fderiv_cut_le {M : NNReal} (hM : LipschitzWith M (fun z : Phase => gfs_bump z))
    {R : ℝ} (hR : 0 < R) (z : Phase) :
    ‖fderiv ℝ (gfs_cut R) z‖ ≤ (M : ℝ) * R⁻¹ := by
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (gfs_cut_lipschitz hM hR) (x₀ := z)
  refine h.trans (le_of_eq ?_)
  rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg M) (inv_pos.mpr hR).le)]

/-- Operator-norm bound for `c.smulRight v`. -/
lemma gfs_smulRight_norm_le (c : Phase →L[ℝ] ℝ) (v : Pos) :
    ‖c.smulRight v‖ ≤ ‖c‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  have h1 := c.le_opNorm x
  rw [Real.norm_eq_abs] at h1
  have h2 : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith [mul_le_mul_of_nonneg_right h1 h2]

/-- The derivative of the cut symbol. -/
lemma gfs_hasFDerivAt (A : Phase → Pos) (hA : Differentiable ℝ A) (R : ℝ) (z : Phase) :
    HasFDerivAt (gfs_sym A R)
      (gfs_cut R z • fderiv ℝ A z + (fderiv ℝ (gfs_cut R) z).smulRight (A z)) z := by
  have hc : HasFDerivAt (gfs_cut R) (fderiv ℝ (gfs_cut R) z) z :=
    ((gfs_cut_contDiff R).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact hc.smul (hA z).hasFDerivAt

/-- Outside `2R` the cut symbol vanishes near the point, so its derivative is zero. -/
lemma gfs_fderiv_sym_eq_zero {A : Phase → Pos} {R : ℝ} (hR : 0 < R) {z : Phase}
    (h : 2 * R < ‖z‖) : fderiv ℝ (gfs_sym A R) z = 0 := by
  have hopen : {w : Phase | 2 * R < ‖w‖} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds h
  have hev : gfs_sym A R =ᶠ[𝓝 z] (fun _ => (0 : Pos)) := by
    filter_upwards [hopen] with w hw
    unfold gfs_sym
    rw [gfs_cut_eq_zero hR (le_of_lt hw), zero_smul]
  rw [hev.fderiv_eq]
  simp

/-- The bracket on the ball of radius `2R`. -/
lemma gfs_bracket_le {R : ℝ} (hR : 1 ≤ R) {z : Phase} (h : ‖z‖ ≤ 2 * R) :
    japaneseBracket z ≤ 3 * R := by
  unfold japaneseBracket
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have h1 : ‖z.1‖ ≤ 2 * R := (norm_fst_le z).trans h
  have h2 : ‖z.2‖ ≤ 2 * R := (norm_snd_le z).trans h
  have h3 : 0 ≤ ‖z.1‖ := norm_nonneg _
  have h4 : 0 ≤ ‖z.2‖ := norm_nonneg _
  unfold phaseNormSq
  nlinarith

/-- The norm on `Phase` is bounded by the phase distance. -/
lemma gfs_norm_le_phaseDist (z w : Phase) : ‖z - w‖ ≤ phaseDist z w := by
  unfold phaseDist phaseNorm
  have h : ‖z - w‖ ^ 2 ≤ phaseNormSq (z - w) := by
    unfold phaseNormSq
    rw [Prod.norm_def]
    rcases le_total ‖(z - w).1‖ ‖(z - w).2‖ with h | h
    · rw [max_eq_right h]; nlinarith [norm_nonneg (z - w).1]
    · rw [max_eq_left h]; nlinarith [norm_nonneg (z - w).2]
  calc ‖z - w‖ = Real.sqrt (‖z - w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (phaseNormSq (z - w)) := Real.sqrt_le_sqrt h

/-- Bounds for the cut symbol built from polynomial bounds on `A` and `DA`. -/
lemma gfs_sym_bounds {M : NNReal} (hM : LipschitzWith M (fun z : Phase => gfs_bump z))
    {A : Phase → Pos} (hAd : Differentiable ℝ A)
    {C0 C1 : ℝ} {k0 k1 K : ℕ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hb0 : ∀ z, ‖A z‖ ≤ C0 * japaneseBracket z ^ k0)
    (hb1 : ∀ z, ‖fderiv ℝ A z‖ ≤ C1 * japaneseBracket z ^ k1)
    (hk0 : k0 ≤ K) (hk1 : k1 ≤ K)
    {R : ℝ} (hR : 1 ≤ R) :
    (∀ z, ‖gfs_sym A R z‖ ≤ C0 * (3 * R) ^ K) ∧
    (∀ z w, ‖gfs_sym A R z - gfs_sym A R w‖ ≤ (C1 + M * C0) * (3 * R) ^ K * ‖z - w‖) := by
  have hR0 : 0 < R := by linarith
  have h3R : (1 : ℝ) ≤ 3 * R := by linarith
  have hK0 : 0 ≤ (3 * R) ^ K := by positivity
  have hpow : ∀ k : ℕ, k ≤ K → ∀ z : Phase, ‖z‖ ≤ 2 * R →
      japaneseBracket z ^ k ≤ (3 * R) ^ K := by
    intro k hk z hz
    calc japaneseBracket z ^ k ≤ (3 * R) ^ k :=
          pow_le_pow_left₀ (japaneseBracket_pos z).le (gfs_bracket_le hR hz) k
      _ ≤ (3 * R) ^ K := pow_le_pow_right₀ h3R hk
  have hMnn : (0 : ℝ) ≤ M := NNReal.coe_nonneg M
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have hMR : (M : ℝ) * R⁻¹ ≤ M := by
    calc (M : ℝ) * R⁻¹ ≤ (M : ℝ) * 1 := mul_le_mul_of_nonneg_left hRinv hMnn
      _ = M := mul_one _
  have hA0 : ∀ z, ‖z‖ ≤ 2 * R → ‖A z‖ ≤ C0 * (3 * R) ^ K := fun z hz => by
    calc ‖A z‖ ≤ C0 * japaneseBracket z ^ k0 := hb0 z
      _ ≤ C0 * (3 * R) ^ K := mul_le_mul_of_nonneg_left (hpow k0 hk0 z hz) hC0
  have hA1 : ∀ z, ‖z‖ ≤ 2 * R → ‖fderiv ℝ A z‖ ≤ C1 * (3 * R) ^ K := fun z hz => by
    calc ‖fderiv ℝ A z‖ ≤ C1 * japaneseBracket z ^ k1 := hb1 z
      _ ≤ C1 * (3 * R) ^ K := mul_le_mul_of_nonneg_left (hpow k1 hk1 z hz) hC1
  -- the value bound
  have hval : ∀ z, ‖gfs_sym A R z‖ ≤ C0 * (3 * R) ^ K := by
    intro z
    by_cases hz : ‖z‖ ≤ 2 * R
    · unfold gfs_sym
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gfs_cut_nonneg R z)]
      calc gfs_cut R z * ‖A z‖ ≤ 1 * (C0 * (3 * R) ^ K) :=
            mul_le_mul (gfs_cut_le_one R z) (hA0 z hz) (norm_nonneg _) zero_le_one
        _ = C0 * (3 * R) ^ K := one_mul _
    · unfold gfs_sym
      rw [gfs_cut_eq_zero hR0 (le_of_lt (lt_of_not_ge hz)), zero_smul, norm_zero]
      positivity
  -- the derivative bound
  have hder : ∀ z, ‖fderiv ℝ (gfs_sym A R) z‖ ≤ (C1 + M * C0) * (3 * R) ^ K := by
    intro z
    by_cases hz : ‖z‖ ≤ 2 * R
    · rw [(gfs_hasFDerivAt A hAd R z).fderiv]
      have hsm : ‖(fderiv ℝ (gfs_cut R) z).smulRight (A z)‖ ≤
          ‖fderiv ℝ (gfs_cut R) z‖ * ‖A z‖ := gfs_smulRight_norm_le _ _
      have hcutA : ‖fderiv ℝ (gfs_cut R) z‖ * ‖A z‖ ≤
          ((M : ℝ) * R⁻¹) * (C0 * (3 * R) ^ K) :=
        mul_le_mul (gfs_fderiv_cut_le hM hR0 z) (hA0 z hz) (norm_nonneg _)
          (mul_nonneg hMnn (inv_pos.mpr hR0).le)
      have hy : ((M : ℝ) * R⁻¹) * (C0 * (3 * R) ^ K) ≤ M * C0 * (3 * R) ^ K := by
        have := mul_le_mul_of_nonneg_right hMR (mul_nonneg hC0 hK0)
        nlinarith
      have hx : ‖gfs_cut R z • fderiv ℝ A z‖ ≤ C1 * (3 * R) ^ K := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (gfs_cut_nonneg R z)]
        exact (mul_le_mul (gfs_cut_le_one R z) (le_refl _) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul]; exact hA1 z hz)
      calc ‖gfs_cut R z • fderiv ℝ A z + (fderiv ℝ (gfs_cut R) z).smulRight (A z)‖
          ≤ ‖gfs_cut R z • fderiv ℝ A z‖ + ‖(fderiv ℝ (gfs_cut R) z).smulRight (A z)‖ :=
            norm_add_le _ _
        _ ≤ C1 * (3 * R) ^ K + M * C0 * (3 * R) ^ K := add_le_add hx (hsm.trans hcutA |>.trans hy)
        _ = (C1 + M * C0) * (3 * R) ^ K := by ring
    · rw [gfs_fderiv_sym_eq_zero hR0 (lt_of_not_ge hz), norm_zero]
      have : 0 ≤ (C1 + M * C0) := by positivity
      positivity
  refine ⟨hval, ?_⟩
  intro z w
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := gfs_sym A R) (s := univ)
    (fun x _ => (gfs_hasFDerivAt A hAd R x).differentiableAt)
    (fun x _ => hder x) convex_univ (mem_univ w) (mem_univ z)
  exact this

/-- The main cut-off estimate (item 1): for every `ε > 0` there is `δ > 0` such that
the cut symbols `gfs_sym (A t) (N^δ)` are smooth, bounded and Lipschitz (for
`phaseDist`) with constants `≤ C N^ε`, uniformly in `N ≥ 1` and `t ∈ [0, T+1]`. -/
theorem gfs_cut_bdd_lip {T : ℝ} {A : ℝ → Phase → Pos}
    (hA : UniformPolynomialSymbolBounds T A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ (1 : ℕ∞) (gfs_sym (A t) ((N : ℝ) ^ δ)) ∧
      (∀ z, ‖gfs_sym (A t) ((N : ℝ) ^ δ) z‖ ≤ C * (N : ℝ) ^ ε) ∧
      (∀ z w, ‖gfs_sym (A t) ((N : ℝ) ^ δ) z - gfs_sym (A t) ((N : ℝ) ^ δ) w‖ ≤
        C * (N : ℝ) ^ ε * phaseDist z w) := by
  obtain ⟨k0, C0, hC0, hb0⟩ := hA.bound 0
  obtain ⟨k1, C1, hC1, hb1⟩ := hA.bound 1
  obtain ⟨M, hM⟩ := gfs_bump_lip
  set K : ℕ := k0 + k1 with hKdef
  have hk0 : k0 ≤ K := by omega
  have hk1 : k1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set δ : ℝ := ε / ((K : ℝ) + 1) with hδdef
  have hδ : 0 < δ := div_pos hε hKpos
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := NNReal.coe_nonneg M
  set Cc : ℝ := C1 + ((M : ℝ) + 1) * C0 with hCcdef
  have hCcpos : (0 : ℝ) ≤ Cc := by rw [hCcdef]; positivity
  refine ⟨δ, hδ, Cc * 3 ^ K, by positivity, ?_⟩
  intro N hN t ht
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  set R : ℝ := (N : ℝ) ^ δ with hRdef
  have hR1 : 1 ≤ R := Real.one_le_rpow hN' hδ.le
  -- the key comparison `R^K ≤ N^ε`
  have hRK : R ^ K = (N : ℝ) ^ (δ * K) := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hN0]
  have hdK : δ * K ≤ ε := by
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ hKpos]
    nlinarith
  have hNe : (N : ℝ) ^ (δ * K) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hN' hdK
  have h3K : (3 * R) ^ K ≤ 3 ^ K * (N : ℝ) ^ ε := by
    rw [mul_pow, hRK]
    exact mul_le_mul_of_nonneg_left hNe (by positivity)
  have hb0' : ∀ z, ‖A t z‖ ≤ C0 * japaneseBracket z ^ k0 := by
    intro z
    have := hb0 t ht z
    rwa [norm_iteratedFDeriv_zero] at this
  have hb1' : ∀ z, ‖fderiv ℝ (A t) z‖ ≤ C1 * japaneseBracket z ^ k1 := by
    intro z
    have := hb1 t ht z
    rwa [norm_iteratedFDeriv_one] at this
  have hAd : Differentiable ℝ (A t) :=
    ((hA.smooth t ht).differentiable (by simp))
  obtain ⟨hval, hlip⟩ := gfs_sym_bounds hM hAd hC0 hC1 hb0' hb1' hk0 hk1 hR1
  have hCe : C1 + (M : ℝ) * C0 ≤ Cc := by rw [hCcdef]; nlinarith
  have hCle : C0 ≤ Cc := by rw [hCcdef]; nlinarith
  have hCpos0 : (0 : ℝ) ≤ C1 + (M : ℝ) * C0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hsm : ContDiff ℝ (⊤ : ℕ∞) (gfs_sym (A t) R) := by
      unfold gfs_sym
      exact (gfs_cut_contDiff R).smul (hA.smooth t ht)
    exact hsm.of_le (by simp)
  · intro z
    refine (hval z).trans ?_
    calc C0 * (3 * R) ^ K ≤ Cc * (3 ^ K * (N : ℝ) ^ ε) :=
          mul_le_mul hCle h3K (by positivity) hCcpos
      _ = Cc * 3 ^ K * (N : ℝ) ^ ε := by ring
  · intro z w
    have hd := hlip z w
    have hd2 := gfs_norm_le_phaseDist z w
    have hnorm : 0 ≤ ‖z - w‖ := norm_nonneg _
    have h1 : (C1 + M * C0) * (3 * R) ^ K ≤ Cc * (3 ^ K * (N : ℝ) ^ ε) :=
      mul_le_mul hCe h3K (by positivity) hCcpos
    calc ‖gfs_sym (A t) R z - gfs_sym (A t) R w‖
        ≤ (C1 + M * C0) * (3 * R) ^ K * ‖z - w‖ := hd
      _ ≤ Cc * (3 ^ K * (N : ℝ) ^ ε) * ‖z - w‖ := mul_le_mul_of_nonneg_right h1 hnorm
      _ ≤ Cc * (3 ^ K * (N : ℝ) ^ ε) * phaseDist z w :=
          mul_le_mul_of_nonneg_left hd2 (by positivity)
      _ = Cc * 3 ^ K * (N : ℝ) ^ ε * phaseDist z w := by ring

end RieszChaos.ProofsB
