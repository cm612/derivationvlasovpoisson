module

public import CoulombCutoff.Long.S7Fluct.BallCount
public import CoulombCutoff.Long.S7Fluct.Regularity

/-!
# The mean square error in the shear coordinates (rev3 §7, B.7.6 support)

Support for `fluct_rate_mean_square` (rev3 L2254-2259, L2289-2305; node B.7.6): "Let us work in
the coordinates `S_t(x,v) := (x - tv, v)` ... these shears act continuously on `H^{-r}` with
uniformly bounded norms on `[0,T]`".

* `zSharp_eq`, `ySharp_eq`: `Z^♯(t, ξ) = 𝒵̂_N(t)(S_tᵀ ξ)` and `Y^♯(t, ξ) = 𝒴̂_N(t)(S_tᵀ ξ)`,
  `S_tᵀ ξ = vShear (-t) id ξ = (ξ_x, ξ_v - t ξ_x)` (`e^{-iξ·S_t z} = e^{-i S_tᵀξ · z}`);
* `hNeg_sq_le_sharp`: `‖u - w‖²_{H^{-r}} ≤ (1 + |t|)^{2r} ∫ |û - ŵ|(S_tᵀ ξ)² ⟨ξ⟩^{-2r} dξ` for
  continuous Fourier transforms `û, ŵ ∈ L²(⟨ξ⟩^{-2r} dξ)` (change of variables `ξ ↦ S_tᵀ ξ`, which
  preserves Lebesgue measure, and `⟨S_tᵀ ξ⟩^{-2r} ≤ (1 + |t|)^{2r} ⟨ξ⟩^{-2r}`, `shAux_weight`).

* `rStar_facts`: `1 ≤ R_* ≤ N^{1/4}` and `R_*^{-4} = p²/N` for `R_* = (N/p²)^{1/4}`;
* `lintegral_weight_tail`, `lintegral_weight_ball`: the radial integrals
  `∫_{|ξ|>R} ⟨ξ⟩^{-2r} ≲ R^{6-2r}` and `∫_{|ξ|≤R} ⟨ξ⟩^{4-2r} ≲ (1 + log R) R^{max(0,10-2r)}` on `ℝ⁶`
  (dyadic shells);
* `sharp_sup_measurable`: joint measurability of `sup_{t ∈ [0,T]} |Z^♯ - Y^♯|²` and
  `sup_{t ∈ [0,T]} |Y^♯|²` in `(Z₀, ξ)` (the sup over `[0,T]` is a sup over rationals by continuity
  in `t`);
* `rate_combine`: the final arithmetic combining the low-frequency, high-frequency and
  ball-count-failure contributions into `C p²/N`.

Differs from the paper: none in substance (the paper's "uniformly bounded norms" is the explicit
factor `(1 + T)^{2r}`; the radial integrals are done by dyadic shells instead of polar
coordinates).

Main declarations: `zSharp_eq`, `ySharp_eq`, `linFluctFourier_zero`, `hNeg_sq_le_sharp`,
`lintegral_weight_tail`, `lintegral_weight_ball`, `sharp_sup_measurable`, `rate_combine`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `⟨ξ, S_t z⟩ = ⟨S_tᵀ ξ, z⟩`, `S_t = xShear (-t)`, `S_tᵀ = vShear (-t) id` (B.7.6 helper). -/
theorem inner_xShear_eq (t : ℝ) (ξ z : Phase) :
    inner ℝ ξ.1 (xShear (-t) z).1 + inner ℝ ξ.2 (xShear (-t) z).2 =
      inner ℝ (vShear (-t) id ξ).1 z.1 + inner ℝ (vShear (-t) id ξ).2 z.2 := by
  simp only [xShear, vShear, id, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_left]
  ring

/-- `cos(ξ · S_t z) = cos(S_tᵀ ξ · z)` (B.7.6 helper). -/
theorem shearCos_eq (t : ℝ) (ξ : Phase) : shearCos t ξ = cosTest (vShear (-t) id ξ) := by
  funext z
  unfold shearCos cosTest
  rw [inner_xShear_eq]

/-- `sin(ξ · S_t z) = sin(S_tᵀ ξ · z)` (B.7.6 helper). -/
theorem shearSin_eq (t : ℝ) (ξ : Phase) : shearSin t ξ = sinTest (vShear (-t) id ξ) := by
  funext z
  unfold shearSin sinTest
  rw [inner_xShear_eq]

/-- `Y^♯(t, ξ) = 𝒴̂_N(t)(S_tᵀ ξ)` (rev3 L2256-2257; B.7.6 helper). -/
theorem ySharp_eq (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ) {N : ℕ}
    (Z₀ : Config N) (ξ : Phase) :
    ySharp f b t Z₀ ξ = linFluctFourier f b t Z₀ (vShear (-t) id ξ) := by
  unfold ySharp linFluctFourier
  rw [shearCos_eq, shearSin_eq]

/-- `e^{-i⟨ξ, z⟩} = cos⟨ξ, z⟩ - i sin⟨ξ, z⟩` (B.7.6 helper). -/
theorem phaseExp_eq_cos_sub_sin (ξ z : Phase) :
    phaseExp ξ z = (cosTest ξ z : ℂ) - Complex.I * (sinTest ξ z : ℂ) := by
  unfold phaseExp cosTest sinTest
  rw [show -(Complex.I * ((inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2 : ℝ) : ℂ)) =
      ((-(inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- `⟨𝒵_N(t), cos⟨η,·⟩⟩ - i ⟨𝒵_N(t), sin⟨η,·⟩⟩ = 𝒵̂_N(t)(η)` (B.7.6 helper). -/
theorem fluctPairing_cos_sub_sin {f : ℝ → Phase → ℝ} {t : ℝ}
    (hμ : IsFiniteMeasure (vlasovMeasure f t)) {N : ℕ} (Z : Config N) (η : Phase) :
    (fluctPairing f (cosTest η) t Z : ℂ) - Complex.I * (fluctPairing f (sinTest η) t Z : ℂ) =
      fluctFourier f t Z η := by
  have hcc : Continuous (cosTest η) := by unfold cosTest; fun_prop
  have hsc : Continuous (sinTest η) := by unfold sinTest; fun_prop
  have hci : Integrable (cosTest η) (vlasovMeasure f t) :=
    Integrable.of_bound hcc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_cosTest_le_one η z)
  have hsi : Integrable (sinTest η) (vlasovMeasure f t) :=
    Integrable.of_bound hsc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact abs_sinTest_le_one η z)
  have hint : ∫ z, phaseExp η z ∂vlasovMeasure f t =
      ((∫ z, cosTest η z ∂vlasovMeasure f t : ℝ) : ℂ) -
        Complex.I * ((∫ z, sinTest η z ∂vlasovMeasure f t : ℝ) : ℂ) := by
    simp_rw [phaseExp_eq_cos_sub_sin]
    rw [integral_sub ?_ ?_, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    · exact hci.ofReal
    · exact hsi.ofReal.const_mul Complex.I
  rw [fluctFourier_eq, hint]
  unfold fluctPairing fluctSum
  simp only [phaseExp_eq_cos_sub_sin]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Sanity check of the definitions (B.1.13): `𝒴_N(0) = 𝒵_N(0)` on the Fourier side, since
`b_0^{0,φ} = φ`. -/
theorem linFluctFourier_zero {ω T : ℝ} (hT : 0 ≤ T) {f : ℝ → Phase → ℝ}
    (hf : Integrable (f 0)) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {N : ℕ} (Z₀ : Config N) (ξ : Phase) :
    linFluctFourier f b 0 Z₀ ξ = fluctFourier f 0 Z₀ ξ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hc := (hb 0 h0 (cosTest ξ) (isC2Bounded_cosTest ξ)).1.terminal
  have hs := (hb 0 h0 (sinTest ξ) (isC2Bounded_sinTest ξ)).1.terminal
  simp only [linFluctFourier, linFluctPairing, hc, hs]
  exact fluctPairing_cos_sub_sin (isFiniteMeasure_vlasovMeasure hf) Z₀ ξ

/-- `Z^♯(t, ξ) = 𝒵̂_N(t)(S_tᵀ ξ)` (rev3 L2256-2257; B.7.6 helper). -/
theorem zSharp_eq {f : ℝ → Phase → ℝ} {t : ℝ} (hμ : IsFiniteMeasure (vlasovMeasure f t)) {N : ℕ}
    (Z : Config N) (ξ : Phase) :
    zSharp f t Z ξ = fluctFourier f t Z (vShear (-t) id ξ) := by
  unfold zSharp
  rw [shearCos_eq, shearSin_eq]
  exact fluctPairing_cos_sub_sin hμ Z _

/-- **Shear form of the `H^{-r}` norm** (rev3 L2254-2259; B.7.6 helper): for continuous
`û, ŵ ∈ L²(⟨ξ⟩^{-2r} dξ)`, `‖u - w‖²_{H^{-r}} ≤ (1 + |t|)^{2r} ∫ |û - ŵ|²(S_tᵀ ξ) ⟨ξ⟩^{-2r} dξ`. -/
theorem hNeg_sq_le_sharp {r : ℝ} (hr : 0 ≤ r) (t : ℝ) {F G : Phase → ℂ}
    (hF : MemLp F 2 (hNegWeight r)) (hG : MemLp G 2 (hNegWeight r)) (hFc : Continuous F)
    (hGc : Continuous G) :
    ENNReal.ofReal (‖hF.toLp F - hG.toLp G‖ ^ 2) ≤
      ENNReal.ofReal (((1 + |t|) ^ r) ^ 2) * ∫⁻ ξ, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) *
        ENNReal.ofReal (‖F (vShear (-t) id ξ) - G (vShear (-t) id ξ)‖ ^ 2) := by
  rw [← MemLp.toLp_sub hF hG, Lp.norm_toLp]
  have hm : AEStronglyMeasurable (F - G) (hNegWeight r) := (hFc.sub hGc).aestronglyMeasurable
  have hfin : eLpNorm (F - G) 2 (hNegWeight r) ≠ ⊤ := (hF.sub hG).eLpNorm_ne_top
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have e2 : (1 / (2 : ENNReal).toReal * ((2 : ℕ) : ℝ)) = 1 := by norm_num
  rw [e2, ENNReal.rpow_one]
  have hρ : Measurable (fun ξ : Phase => ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r))) :=
    ENNReal.measurable_ofReal.comp (shAux_measurable_wt r)
  have hgm : Measurable fun ξ => ‖(F - G) ξ‖ₑ ^ (2 : ENNReal).toReal :=
    (hFc.sub hGc).measurable.eNorm.pow_const _
  rw [hNegWeight, lintegral_withDensity_eq_lintegral_mul _ hρ hgm]
  have hmp := measurePreserving_vShear (E := Pos) (-t) (G := id) measurable_id
  rw [← hmp.lintegral_comp (hρ.mul hgm), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  · have := shAux_weight hr (-t) ξ
    rwa [abs_neg] at this
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_num

/-- **The scale `R_*`** (rev3 L2282, B.7.5-B.7.6 helper): for `N ≥ 1`, `1 ≤ R_* ≤ N^{1/4}` and
`R_*^{-4} = p²/N`. -/
theorem rStar_facts {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ rStar β κ N ∧ rStar β κ N ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
      rStar β κ N ^ (-(4 : ℝ)) = pLong β κ N ^ 2 / N := by
  obtain ⟨hβ1, hβ2⟩ := hβ
  obtain ⟨hκ1, hκ2⟩ := hκ
  have ha_lo : (168 * β - 42) / 11 ≤ aExp β κ := by
    have : aStar β ≤ aZero β := le_max_left _ _
    have h2 : aStar β = (168 * β - 42) / 11 := by unfold aStar yExp; ring
    unfold aExp; linarith
  have ha_hi : aExp β κ ≤ 6 := by
    have : aZero β ≤ 11 / 2 := by
      unfold aZero aStar yExp
      refine max_le ?_ ?_ <;> linarith
    unfold aExp; linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hp : pLong β κ N = (N : ℝ) ^ (aExp β κ / 42) := by
    unfold pLong lScale
    rw [← Real.rpow_mul hN0]; ring_nf
  have hR : rStar β κ N = (N : ℝ) ^ ((1 - aExp β κ / 21) / 4) := by
    unfold rStar
    rw [hp, ← Real.rpow_two, ← Real.rpow_mul hN0]
    have : (N : ℝ) / (N : ℝ) ^ (aExp β κ / 42 * 2) = (N : ℝ) ^ (1 - aExp β κ / 42 * 2) := by
      rw [Real.rpow_sub hNp, Real.rpow_one]
    rw [this, ← Real.rpow_mul hN0]
    congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]; exact Real.one_le_rpow hN' (by linarith)
  · rw [hR]; exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  · have hx : 0 ≤ (N : ℝ) / pLong β κ N ^ 2 := by
      have : 0 ≤ pLong β κ N := by unfold pLong lScale; positivity
      positivity
    unfold rStar
    rw [← Real.rpow_mul hx]
    norm_num
    rw [Real.rpow_neg_one, inv_div]

/-- The `ℝ⁶` ball `{|ξ| ≤ ρ}` (`|ξ|² = phaseNormSq ξ`) lies in the product-norm ball of radius `ρ`,
so its volume is at most `ρ⁶ vol(B(0,1))` (B.7.6 helper). -/
theorem volume_sqrt_phaseNormSq_le (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (volume : Measure Phase) {ξ | Real.sqrt (phaseNormSq ξ) ≤ ρ} ≤
      ENNReal.ofReal (ρ ^ 6) * volume (Metric.ball (0 : Phase) 1) := by
  have hsub : {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ ρ} ⊆ Metric.closedBall 0 ρ := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq] at hξ
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    have h1 : ‖ξ.1‖ ≤ Real.sqrt (phaseNormSq ξ) :=
      Real.le_sqrt_of_sq_le (by unfold phaseNormSq; nlinarith [sq_nonneg ‖ξ.2‖])
    have h2 : ‖ξ.2‖ ≤ Real.sqrt (phaseNormSq ξ) :=
      Real.le_sqrt_of_sq_le (by unfold phaseNormSq; nlinarith [sq_nonneg ‖ξ.1‖])
    exact max_le (h1.trans hξ) (h2.trans hξ)
  have hfin : Module.finrank ℝ Phase = 6 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  calc (volume : Measure Phase) {ξ | Real.sqrt (phaseNormSq ξ) ≤ ρ}
      ≤ (volume : Measure Phase) (Metric.closedBall 0 ρ) := measure_mono hsub
    _ = ENNReal.ofReal (ρ ^ 6) * volume (Metric.ball (0 : Phase) 1) := by
        rw [Measure.volume_eq_prod, Measure.addHaar_closedBall _ _ hρ, hfin]


/-- `(2^k)^y = (2^y)^k` (B.7.6 helper). -/
theorem two_pow_rpow_comm (k : ℕ) (y : ℝ) : ((2 : ℝ) ^ k) ^ y = ((2 : ℝ) ^ y) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast ((2 : ℝ) ^ y), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- `(1 + p)^{-a} ≤ x^{-2a}` when `0 < x ≤ √p` and `a ≥ 0` (B.7.6 helper). -/
theorem weight_le_of_le_sqrt {x p a : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hxp : x ≤ Real.sqrt p)
    (ha : 0 ≤ a) : (1 + p) ^ (-a) ≤ x ^ (-2 * a) := by
  have hx2 : x ^ 2 ≤ 1 + p := by
    have := (Real.le_sqrt hx.le hp).1 hxp
    linarith
  calc (1 + p) ^ (-a) ≤ (x ^ 2) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx2 (by linarith)
    _ = x ^ (-2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-- **Weighted tail integral** (B.7.6 helper): for `r > 3` and `R ≥ 1`,
`∫_{|ξ| > R} ⟨ξ⟩^{-2r} dξ ≤ C R^{6-2r}` on `ℝ⁶`.
Proof: cover `{|ξ| > R}` by the dyadic shells `{2^k R ≤ |ξ| ≤ 2^{k+1} R}` (volume
`≤ (2^{k+1} R)^6 vol(B(0,1))`, weight `≤ (2^k R)^{-2r}`) and sum the geometric series
`∑_k 2^{(6-2r)k}` (`|ξ|² = phaseNormSq ξ`). -/
theorem lintegral_weight_tail {r : ℝ} (hr : 3 < r) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ∫⁻ ξ in {ξ : Phase | R < Real.sqrt (phaseNormSq ξ)},
          ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) ≤ ENNReal.ofReal (C * R ^ (6 - 2 * r)) := by
  set V := (volume : Measure Phase) (Metric.ball (0 : Phase) 1) with hVdef
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  set q : ℝ := (2 : ℝ) ^ (6 - 2 * r) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine ⟨64 * V.toReal / (1 - q), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  set B : ℕ → Set Phase := fun k =>
    {ξ | (2 : ℝ) ^ k * R ≤ Real.sqrt (phaseNormSq ξ) ∧ Real.sqrt (phaseNormSq ξ) ≤ 2 ^ (k + 1) * R}
    with hBdef
  have hcover : {ξ : Phase | R < Real.sqrt (phaseNormSq ξ)} ⊆ ⋃ k, B k := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq] at hξ
    have hx : 1 ≤ Real.sqrt (phaseNormSq ξ) / R := by rw [le_div_iff₀ hR0]; linarith
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hx one_lt_two
    refine Set.mem_iUnion.2 ⟨n, ?_, ?_⟩
    · exact (le_div_iff₀ hR0).1 h1
    · exact ((div_lt_iff₀ hR0).1 h2).le
  have hshell : ∀ k : ℕ, ∫⁻ ξ in B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) ≤
      ENNReal.ofReal (64 * R ^ (6 - 2 * r) * q ^ k) * V := by
    intro k
    have hx : 0 < (2 : ℝ) ^ k * R := by positivity
    calc ∫⁻ ξ in B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r))
        ≤ ∫⁻ _ in B k, ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-2 * r)) := by
          refine setLIntegral_mono measurable_const fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
          exact weight_le_of_le_sqrt hx (by unfold phaseNormSq; positivity) hξ.1 (by linarith)
      _ = ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-2 * r)) * volume (B k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-2 * r)) *
            (ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * R) ^ 6) * V) := by
          refine mul_le_mul' le_rfl ((measure_mono ?_).trans
            (volume_sqrt_phaseNormSq_le _ (by positivity)))
          intro ξ hξ; exact hξ.2
      _ = ENNReal.ofReal (64 * R ^ (6 - 2 * r) * q ^ k) * V := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have e1 : ((2 : ℝ) ^ (k + 1) * R) ^ 6 = 64 * ((2 : ℝ) ^ k * R) ^ (6 : ℝ) := by
            rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
          rw [e1, mul_left_comm, ← Real.rpow_add hx, Real.mul_rpow (by positivity) hR0.le,
            two_pow_rpow_comm, hqdef]
          ring_nf
  calc ∫⁻ ξ in {ξ : Phase | R < Real.sqrt (phaseNormSq ξ)},
        ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r))
      ≤ ∫⁻ ξ in ⋃ k, B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) := lintegral_mono_set hcover
    _ ≤ ∑' k, ∫⁻ ξ in B k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) := lintegral_iUnion_le _ _
    _ ≤ ∑' k, ENNReal.ofReal (64 * R ^ (6 - 2 * r) * q ^ k) * V := tsum_le_tsum hshell
    _ = ENNReal.ofReal (64 * R ^ (6 - 2 * r) * (1 - q)⁻¹) * V := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0 hq1]
    _ = ENNReal.ofReal (64 * V.toReal / (1 - q) * R ^ (6 - 2 * r)) := by
        rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_mul (by
          have : 0 < 1 - q := by linarith
          positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        congr 1; ring

/-- **Weighted ball integral** (B.7.6 helper): for `r > 3` and `R ≥ 1`,
`∫_{|ξ| ≤ R} ⟨ξ⟩^{4-2r} dξ ≤ C (1 + log R) R^{max(0, 10-2r)}` on `ℝ⁶`.
Proof: the unit ball contributes `≤ vol(B(0,1))`; the dyadic shells `{2^k ≤ |ξ| ≤ 2^{k+1}}`,
`0 ≤ k ≤ log₂ R`, each contribute `≤ 64 · 2^{(10-2r)k} vol(B(0,1)) ≤ 64 R^{max(0,10-2r)} vol(B(0,1))`,
and there are at most `1 + log R / log 2` of them. -/
theorem lintegral_weight_ball {r : ℝ} (hr : 3 < r) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R →
      ∫⁻ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ R},
          ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) ≤
        ENNReal.ofReal (C * (1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) := by
  obtain ⟨v, hv0, hvV⟩ : ∃ v : ℝ, 0 ≤ v ∧
      (volume : Measure Phase) (Metric.ball (0 : Phase) 1) = ENNReal.ofReal v :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  set m : ℝ := max 0 (10 - 2 * r) with hmdef
  have hm : 0 ≤ m := le_max_left _ _
  refine ⟨v * (1 + 64 / Real.log 2), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRm : 1 ≤ R ^ m := Real.one_le_rpow hR hm
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hR one_lt_two
  set A : Fin (n + 1) → Set Phase := fun k =>
    {ξ | (2 : ℝ) ^ (k : ℕ) ≤ Real.sqrt (phaseNormSq ξ) ∧
      Real.sqrt (phaseNormSq ξ) ≤ 2 ^ ((k : ℕ) + 1)} with hAdef
  have hcover : {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ R} ⊆
      {ξ | Real.sqrt (phaseNormSq ξ) ≤ 1} ∪ ⋃ k, A k := by
    intro ξ hξ
    simp only [Set.mem_ofPred_eq] at hξ
    rcases le_or_gt (Real.sqrt (phaseNormSq ξ)) 1 with h | h
    · exact Or.inl h
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near h.le one_lt_two
      have hjn : j < n + 1 := (pow_lt_pow_iff_right₀ (one_lt_two : (1 : ℝ) < 2)).1 (by linarith)
      exact Or.inr (Set.mem_iUnion.2 ⟨⟨j, hjn⟩, hj1, hj2.le⟩)
  have hball : ∫⁻ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 1},
      ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) ≤ ENNReal.ofReal v := by
    calc ∫⁻ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 1},
          ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r))
        ≤ ∫⁻ _ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 1}, 1 := by
          refine setLIntegral_mono measurable_const fun ξ _ => ENNReal.ofReal_le_one.2 ?_
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (by have : 0 ≤ phaseNormSq ξ := by unfold phaseNormSq; positivity
                linarith) (by linarith)
      _ = volume {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 1} := by
          rw [setLIntegral_const, one_mul]
      _ ≤ ENNReal.ofReal v := by
          refine (volume_sqrt_phaseNormSq_le 1 zero_le_one).trans ?_
          rw [hvV]; simp
  have hshell : ∀ k : Fin (n + 1), ∫⁻ ξ in A k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) ≤
      ENNReal.ofReal (64 * R ^ m * v) := by
    intro k
    have hx : 0 < (2 : ℝ) ^ (k : ℕ) := by positivity
    have hreal : ((2 : ℝ) ^ (k : ℕ)) ^ (-2 * (r - 2)) * ((2 : ℝ) ^ ((k : ℕ) + 1)) ^ 6 ≤
        64 * R ^ m := by
      have e1 : ((2 : ℝ) ^ ((k : ℕ) + 1)) ^ 6 = 64 * ((2 : ℝ) ^ (k : ℕ)) ^ (6 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [e1, mul_left_comm, ← Real.rpow_add hx, two_pow_rpow_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc ((2 : ℝ) ^ (-2 * (r - 2) + 6)) ^ (k : ℕ) ≤ ((2 : ℝ) ^ m) ^ (k : ℕ) :=
            pow_le_pow_left₀ (by positivity)
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [hmdef]; apply le_max_of_le_right; linarith)) _
        _ = ((2 : ℝ) ^ (k : ℕ)) ^ m := (two_pow_rpow_comm _ _).symm
        _ ≤ ((2 : ℝ) ^ n) ^ m :=
            Real.rpow_le_rpow hx.le (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 k.2)) hm
        _ ≤ R ^ m := Real.rpow_le_rpow (by positivity) h1 hm
    calc ∫⁻ ξ in A k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r))
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (((2 : ℝ) ^ (k : ℕ)) ^ (-2 * (r - 2))) := by
          refine setLIntegral_mono measurable_const fun ξ hξ => ENNReal.ofReal_le_ofReal ?_
          rw [show 2 - r = -(r - 2) by ring]
          exact weight_le_of_le_sqrt hx (by unfold phaseNormSq; positivity) hξ.1 (by linarith)
      _ = ENNReal.ofReal (((2 : ℝ) ^ (k : ℕ)) ^ (-2 * (r - 2))) * volume (A k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ (k : ℕ)) ^ (-2 * (r - 2))) *
            (ENNReal.ofReal (((2 : ℝ) ^ ((k : ℕ) + 1)) ^ 6) * ENNReal.ofReal v) := by
          rw [← hvV]
          refine mul_le_mul' le_rfl ((measure_mono ?_).trans
            (volume_sqrt_phaseNormSq_le _ (by positivity)))
          intro ξ hξ; exact hξ.2
      _ ≤ ENNReal.ofReal (64 * R ^ m * v) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hreal hv0)
  have hn : (n : ℝ) * Real.log 2 ≤ Real.log R := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
  have hn1 : (n : ℝ) + 1 ≤ (1 + Real.log R) / Real.log 2 := by
    rw [le_div_iff₀ hl2]; nlinarith
  have hL : 0 ≤ Real.log R := Real.log_nonneg hR
  calc ∫⁻ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ R},
        ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r))
      ≤ ∫⁻ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 1} ∪ ⋃ k, A k,
          ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) := lintegral_mono_set hcover
    _ ≤ (∫⁻ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 1},
          ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r))) +
        ∫⁻ ξ in ⋃ k, A k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) :=
          lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal v + ∑' k, ∫⁻ ξ in A k, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (2 - r)) :=
          add_le_add hball (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal v + ∑' _ : Fin (n + 1), ENNReal.ofReal (64 * R ^ m * v) :=
          add_le_add le_rfl (tsum_le_tsum hshell)
    _ = ENNReal.ofReal (v + ((n + 1 : ℕ) : ℝ) * (64 * R ^ m * v)) := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_add hv0 (by positivity),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (v * (1 + 64 / Real.log 2) * (1 + Real.log R) * R ^ m) := by
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast
        have h64 : ((n : ℝ) + 1) * 64 ≤ 64 / Real.log 2 * (1 + Real.log R) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
          rw [le_div_iff₀ hl2] at hn1; nlinarith
        have h1L : 1 ≤ (1 + Real.log R) * R ^ m := by nlinarith
        have key : 1 + ((n : ℝ) + 1) * (64 * R ^ m) ≤
            (1 + 64 / Real.log 2) * (1 + Real.log R) * R ^ m := by
          nlinarith
        nlinarith

/-- A Lipschitz-type bound `‖g t - g u‖ ≤ L |t - u|` on `s` gives continuity on `s` (B.7.6
helper). -/
theorem continuousOn_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E} {s : Set ℝ}
    {L : ℝ} (h : ∀ t ∈ s, ∀ u ∈ s, ‖g t - g u‖ ≤ L * |t - u|) : ContinuousOn g s := by
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / (|L| + 1), by positivity, fun t ht htu => ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at htu
  calc ‖g t - g u‖ ≤ L * |t - u| := h t ht u hu
    _ ≤ |L| * |t - u| := mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)
    _ ≤ (|L| + 1) * |t - u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|L| + 1) * (ε / (|L| + 1)) := mul_lt_mul_of_pos_left htu (by positivity)
    _ = ε := by field_simp

/-- For `F` continuous on `[0,T]`, `T > 0`, the supremum over `[0,T]` is the supremum over the
rationals in `[0,T]` (B.7.6 helper). -/
theorem iSup_Icc_eq_iSup_rat {T : ℝ} (hT : 0 < T) {F : ℝ → ENNReal}
    (hF : ContinuousOn F (Set.Icc 0 T)) :
    ⨆ t ∈ Set.Icc (0 : ℝ) T, F t = ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Set.Icc (0 : ℝ) T), F q := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) (iSup₂_le fun q hq => le_iSup₂ (f := fun t
    (_ : t ∈ Set.Icc (0 : ℝ) T) => F t) (q : ℝ) hq)
  set M := ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Set.Icc (0 : ℝ) T), F q
  have hS : IsClosed (Set.Icc 0 T ∩ F ⁻¹' Set.Iic M) :=
    hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hD : Set.Icc 0 T ∩ Set.range ((↑) : ℚ → ℝ) ⊆ Set.Icc 0 T ∩ F ⁻¹' Set.Iic M := by
    rintro _ ⟨hq, q, rfl⟩
    exact ⟨hq, le_iSup₂ (f := fun (q : ℚ) (_ : (q : ℝ) ∈ Set.Icc (0 : ℝ) T) => F q) q hq⟩
  have hcl : Set.Icc 0 T ⊆ closure (Set.Icc 0 T ∩ Set.range ((↑) : ℚ → ℝ)) := by
    have h1 : Set.Ioo 0 T ⊆ closure (Set.Icc 0 T ∩ Set.range ((↑) : ℚ → ℝ)) :=
      (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo).trans
        (closure_mono (Set.inter_subset_inter_left _ Set.Ioo_subset_Icc_self))
    have h2 := closure_minimal h1 isClosed_closure
    rwa [closure_Ioo hT.ne] at h2
  exact (closure_minimal hD hS (hcl ht)).2

/-- Measurability of `x ↦ sup_{t ∈ [0,T]} g_t(x)` for `g_t` measurable and continuous in `t`
(B.7.6 helper). -/
theorem measurable_iSup_Icc {α : Type*} [MeasurableSpace α] {T : ℝ} (hT : 0 < T)
    {g : ℝ → α → ENNReal} (hm : ∀ t ∈ Set.Icc (0 : ℝ) T, Measurable (g t))
    (hc : ∀ x, ContinuousOn (fun t => g t x) (Set.Icc 0 T)) :
    Measurable (fun x => ⨆ t ∈ Set.Icc (0 : ℝ) T, g t x) := by
  have e : (fun x => ⨆ t ∈ Set.Icc (0 : ℝ) T, g t x) =
      fun x => ⨆ q : ℚ, ⨆ (_ : (q : ℝ) ∈ Set.Icc (0 : ℝ) T), g q x :=
    funext fun x => iSup_Icc_eq_iSup_rat hT (hc x)
  rw [e]
  refine Measurable.iSup fun q => ?_
  by_cases hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) T
  · exact Measurable.iSup_Prop _ (hm q hq)
  · have e2 : (fun x => ⨆ (_ : (q : ℝ) ∈ Set.Icc (0 : ℝ) T), g q x) = fun _ => ⊥ :=
      funext fun x => iSup_neg hq
    rw [e2]
    exact measurable_const

/-- Joint continuity of `(Z, η) ↦ 𝒵̂_N(t)(η)` (B.7.6 helper). -/
theorem continuous_fluctFourier_joint {f : ℝ → Phase → ℝ} {t : ℝ}
    (hμ : IsFiniteMeasure (vlasovMeasure f t)) (N : ℕ) :
    Continuous (fun p : Config N × Phase => fluctFourier f t p.1 p.2) := by
  have hint : Continuous fun ξ => ∫ z, phaseExp ξ z ∂vlasovMeasure f t :=
    continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun ξ => (continuous_phaseExp.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun ξ => ae_of_all _ fun z => (norm_phaseExp ξ z).le) (integrable_const 1)
      (ae_of_all _ fun z => continuous_phaseExp.comp (continuous_id.prodMk continuous_const))
  have e : (fun p : Config N × Phase => fluctFourier f t p.1 p.2) = fun p =>
      (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑ i, (phaseExp p.2 (p.1 i) - ∫ z, phaseExp p.2 z ∂vlasovMeasure f t) :=
    funext fun p => fluctFourier_eq f t p.1 p.2
  rw [e]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_phaseExp.comp (continuous_snd.prodMk
    ((continuous_apply i).comp continuous_fst))).sub (hint.comp continuous_snd)

/-- **Measurability of the suprema of the pairings** (rev3 L2271-2281; B.7.6 helper):
`(Z₀, ξ) ↦ sup_{t ≤ T} |Z^♯ - Y^♯|²` and `(Z₀, ξ) ↦ sup_{t ≤ T} |Y^♯|²` are measurable (needed
to integrate the bounds of `pairing_sup_bounds` over `ξ`, Tonelli). For fixed `t`,
`(Z₀, ξ) ↦ Z^♯(t, ξ) = 𝒵̂_N(t)(S_tᵀ ξ)` is continuous (`Φ_t` is continuous), and
`(Z₀, ξ) ↦ Y^♯(t, ξ)` is continuous in `ξ` and in `Z₀`, hence jointly measurable; both are
Lipschitz in `t ∈ [0,T]` (`pairing_bounds_sqrtN`), so the supremum over `[0,T]` is the supremum
over the rationals in `[0,T]`. -/
theorem sharp_sup_measurable {ω T β c κ : ℝ} {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    {ϕ : Phase → ℝ} {Cg : ℝ} (hD : LongData ω T β c κ W n fin ϕ Cg) (C₀ : ℝ)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hsol : LongSolution ω T β c fin f φ)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {N : ℕ} (hN : 2 ≤ N)
    {Kε : Pos → Pos} (hK : IsCutoffKernel ω (cutoffScale β N) C₀ Kε)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) :
    Measurable (fun p : Config N × Phase => ⨆ t ∈ Set.Icc (0 : ℝ) T,
        ENNReal.ofReal (‖zSharp f t (Φ t p.1) p.2 - ySharp f b t p.1 p.2‖ ^ 2)) ∧
      Measurable (fun p : Config N × Phase => ⨆ t ∈ Set.Icc (0 : ℝ) T,
        ENNReal.ofReal (‖ySharp f b t p.1 p.2‖ ^ 2)) := by
  have hω := hD.sign
  have hT := hD.time_pos
  have hfin := hD.datum
  have hf := hsol.solution
  have hf0 := hsol.initial
  obtain ⟨Cp, hCp⟩ := pairing_bounds_sqrtN ω T β c κ W n fin ϕ Cg hD C₀
  have hΦc := IsParticleFlow.continuous_uncurry hK hΦ
  have hS : ∀ t : ℝ, Continuous (vShear (E := Pos) (-t) id) := fun t => by
    unfold vShear; fun_prop
  -- measurability at fixed `t`
  have hZm : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun p : Config N × Phase => zSharp f t (Φ t p.1) p.2) := by
    intro t ht
    have hμt : IsFiniteMeasure (vlasovMeasure f t) := by
      have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 t; infer_instance
    have hΦt : Continuous (Φ t) :=
      hΦc.comp (continuous_const.prodMk continuous_id : Continuous fun Z : Config N => (t, Z))
    have e : (fun p : Config N × Phase => zSharp f t (Φ t p.1) p.2) =
        fun p => fluctFourier f t (Φ t p.1) (vShear (-t) id p.2) :=
      funext fun p => zSharp_eq hμt _ _
    rw [e]
    exact ((continuous_fluctFourier_joint hμt N).comp ((hΦt.comp continuous_fst).prodMk
      ((hS t).comp continuous_snd))).measurable
  have hYm : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun p : Config N × Phase => ySharp f b t p.1 p.2) := by
    intro t ht
    have hu : Measurable (Function.uncurry fun (ξ : Phase) (Z₀ : Config N) =>
        linFluctFourier f b t Z₀ (vShear (-t) id ξ)) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun Z₀ => (continuous_linFluctFourier_freq hω hT hfin hf hf0 hb ht Z₀).comp (hS t))
        (fun ξ => (continuous_linFluctFourier_config hb ht N _).measurable)
    have e : (fun p : Config N × Phase => ySharp f b t p.1 p.2) =
        (Function.uncurry fun (ξ : Phase) (Z₀ : Config N) =>
          linFluctFourier f b t Z₀ (vShear (-t) id ξ)) ∘ Prod.swap :=
      funext fun p => ySharp_eq f b t p.1 p.2
    rw [e]
    exact hu.comp measurable_swap
  -- continuity in `t`
  have hZc : ∀ p : Config N × Phase,
      ContinuousOn (fun t => zSharp f t (Φ t p.1) p.2) (Set.Icc 0 T) := fun p =>
    continuousOn_of_norm_sub_le fun t ht s hs =>
      (((hCp f φ hsol b hb N hN Kε hK Φ hΦ p.1 p.2).2 t ht s hs).1)
  have hYc : ∀ p : Config N × Phase,
      ContinuousOn (fun t => ySharp f b t p.1 p.2) (Set.Icc 0 T) := fun p =>
    continuousOn_of_norm_sub_le fun t ht s hs =>
      (((hCp f φ hsol b hb N hN Kε hK Φ hΦ p.1 p.2).2 t ht s hs).2)
  have hsq : Continuous (fun x : ℂ => ENNReal.ofReal (‖x‖ ^ 2)) :=
    ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
  refine ⟨measurable_iSup_Icc hT (fun t ht => ?_) (fun p => ?_),
    measurable_iSup_Icc hT (fun t ht => ?_) (fun p => ?_)⟩
  · exact hsq.measurable.comp ((hZm t ht).sub (hYm t ht))
  · exact hsq.comp_continuousOn ((hZc p).sub (hYc p))
  · exact hsq.measurable.comp (hYm t ht)
  · exact hsq.comp_continuousOn (hYc p)

/-- `⟨ξ⟩^{-2r} ⟨ξ⟩⁴ = ⟨ξ⟩^{4-2r}` (B.7.6 helper). -/
theorem weight_mul_phaseBr_four (r : ℝ) (ξ : Phase) :
    (1 + phaseNormSq ξ) ^ (-r) * phaseBr ξ ^ 4 = (1 + phaseNormSq ξ) ^ (2 - r) := by
  have hpos : 0 < 1 + phaseNormSq ξ := by unfold phaseNormSq; positivity
  have h4 : phaseBr ξ ^ 4 = (1 + phaseNormSq ξ) ^ (2 : ℝ) := by
    unfold phaseBr
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hpos.le, Real.rpow_two]
  rw [h4, ← Real.rpow_add hpos]
  ring_nf

/-- Combination of the five error terms in `ℝ≥0∞` (B.7.6 helper). -/
theorem ofReal_combo {k x1 y1 x2 x3 y3 x4 y4 x5 y5 : ℝ} (hk : 0 ≤ k) (hx1 : 0 ≤ x1)
    (hy1 : 0 ≤ y1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hy3 : 0 ≤ y3) (hx4 : 0 ≤ x4) (hy4 : 0 ≤ y4)
    (hx5 : 0 ≤ x5) (hy5 : 0 ≤ y5) :
    ENNReal.ofReal k * (ENNReal.ofReal x1 * ENNReal.ofReal y1 +
        2 * (ENNReal.ofReal x2 + ENNReal.ofReal x3 * ENNReal.ofReal y3) +
        2 * (ENNReal.ofReal x4 * ENNReal.ofReal y4 + ENNReal.ofReal x5 * ENNReal.ofReal y5)) =
      ENNReal.ofReal (k * (x1 * y1 + 2 * (x2 + x3 * y3) + 2 * (x4 * y4 + x5 * y5))) := by
  rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hx1,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_add hx2 (by positivity), ENNReal.ofReal_mul hx3,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hx4,
    ENNReal.ofReal_mul hx5, ENNReal.ofReal_ofNat]

/-- **The rate arithmetic** (rev3 L2302-2303; B.7.6 helper): with `R = R_* ∈ [1, N^{1/4}]`,
`R^{-4} = p²/N` and `m = min(4, 2r-6)`, the five error terms (low frequencies, high frequencies of
`Z^♯` on and off the ball-count event, high frequencies of `Y^♯` below and above `N^a`) are
`≲ (log N) R^{-m} + N^{1-a(2r-6)}`. -/
theorem rate_combine {r a : ℝ} (hr : 3 < r) {N : ℕ} (hN : 2 ≤ N) {R p : ℝ}
    (hR1 : 1 ≤ R) (hRle : R ≤ (N : ℝ) ^ (1 / 4 : ℝ)) (hR4 : R ^ (-(4 : ℝ)) = p ^ 2 / N)
    {K0 Cs Cl Ch Cp Wt Cbc Ct : ℝ} (hK0 : 0 ≤ K0) (hCs : 0 ≤ Cs) (hCl : 0 ≤ Cl) (hCh : 0 ≤ Ch)
    (hWt : 0 ≤ Wt) (hCbc : 0 ≤ Cbc) (hCt : 0 ≤ Ct) :
    K0 * (Cs * (p ^ 2 / N) * (Cl * (1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) +
        2 * (Ch * R ^ (6 - 2 * r) + Cp ^ 2 * N * Wt * (Cbc * (N : ℝ) ^ (-(2 : ℝ)))) +
        2 * (Cs * Real.log N * (Ct * R ^ (6 - 2 * r)) +
          Cp ^ 2 * N * (Ct * ((N : ℝ) ^ a) ^ (6 - 2 * r)))) ≤
      K0 * (Cs * Cl * (1 + 1 / Real.log 2) + 2 * (Ch / Real.log 2 + Cp ^ 2 * Wt * Cbc / Real.log 2) +
          2 * (Cs * Ct + Cp ^ 2 * Ct)) *
        (Real.log N * R ^ (-(min 4 (2 * r - 6))) + (N : ℝ) ^ (1 - a * (2 * r - 6))) := by
  set m := min 4 (2 * r - 6) with hm
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hR0 : 0 < R := by linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlogN0 : 0 ≤ Real.log N := hL2.le.trans hlogN
  have hm4 : m ≤ 4 := min_le_left _ _
  have hm0 : 0 ≤ m := le_min (by norm_num) (by linarith)
  have hmr : m ≤ 2 * r - 6 := min_le_right _ _
  set X := Real.log N * R ^ (-m) with hX
  set Y := (N : ℝ) ^ (1 - a * (2 * r - 6)) with hY
  have hRm0 : 0 ≤ R ^ (-m) := Real.rpow_nonneg hR0.le _
  have hX0 : 0 ≤ X := mul_nonneg hlogN0 hRm0
  have hY0 : 0 ≤ Y := Real.rpow_nonneg hN0.le _
  have hone : 1 ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hL2]; linarith
  -- `R^{6-2r} ≤ R^{-m}` and `R^{-m} ≤ X / log 2`
  have hRe : R ^ (6 - 2 * r) ≤ R ^ (-m) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hRX : R ^ (-m) ≤ X / Real.log 2 := by
    rw [hX, mul_div_right_comm]
    calc R ^ (-m) = 1 * R ^ (-m) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hone hRm0
  -- the low-frequency term
  have hmx : R ^ (-(4 : ℝ)) * R ^ (max 0 (10 - 2 * r)) = R ^ (-m) := by
    rw [← Real.rpow_add hR0]
    congr 1
    rw [hm]
    rcases le_total (10 - 2 * r) 0 with h | h
    · rw [max_eq_left h, min_eq_left (by linarith)]; ring
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  have hlogR : Real.log R ≤ Real.log N := by
    refine Real.log_le_log hR0 (hRle.trans ?_)
    calc (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg hR1
  have t1 : p ^ 2 / N * ((1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) ≤ (1 + 1 / Real.log 2) * X := by
    rw [← hR4]
    have e : R ^ (-(4 : ℝ)) * ((1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) =
        (1 + Real.log R) * R ^ (-m) := by rw [← hmx]; ring
    rw [e]
    have h1 : 1 + Real.log R ≤ (1 + 1 / Real.log 2) * Real.log N := by
      have : 1 ≤ Real.log N * (1 / Real.log 2) := by rw [mul_one_div]; exact hone
      nlinarith
    calc (1 + Real.log R) * R ^ (-m) ≤ ((1 + 1 / Real.log 2) * Real.log N) * R ^ (-m) :=
          mul_le_mul_of_nonneg_right h1 hRm0
      _ = _ := by rw [hX]; ring
  -- the exceptional event
  have hNinv : (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) ≤ R ^ (-m) := by
    have e : (N : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) = (N : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_one_add' hN0.le (by norm_num)]; norm_num
    rw [e]
    calc (N : ℝ) ^ (-(1 : ℝ)) ≤ (N : ℝ) ^ ((1 / 4 : ℝ) * -m) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (-m) := Real.rpow_mul hN0.le _ _
      _ ≤ R ^ (-m) := Real.rpow_le_rpow_of_nonpos hR0 hRle (by linarith)
  -- the far frequencies
  have hfar : (N : ℝ) * ((N : ℝ) ^ a) ^ (6 - 2 * r) = Y := by
    rw [← Real.rpow_mul hN0.le]
    have e : (N : ℝ) * (N : ℝ) ^ (a * (6 - 2 * r)) = (N : ℝ) ^ (1 + a * (6 - 2 * r)) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
    rw [e, hY]
    ring_nf
  have hCp2 : 0 ≤ Cp ^ 2 := sq_nonneg _
  -- assemble
  have hsum : Cs * (p ^ 2 / N) * (Cl * (1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) +
        2 * (Ch * R ^ (6 - 2 * r) + Cp ^ 2 * N * Wt * (Cbc * (N : ℝ) ^ (-(2 : ℝ)))) +
        2 * (Cs * Real.log N * (Ct * R ^ (6 - 2 * r)) +
          Cp ^ 2 * N * (Ct * ((N : ℝ) ^ a) ^ (6 - 2 * r))) ≤
      (Cs * Cl * (1 + 1 / Real.log 2) + 2 * (Ch / Real.log 2 + Cp ^ 2 * Wt * Cbc / Real.log 2) +
          2 * (Cs * Ct + Cp ^ 2 * Ct)) * (X + Y) := by
    have a1 : Cs * (p ^ 2 / N) * (Cl * (1 + Real.log R) * R ^ (max 0 (10 - 2 * r))) ≤
        Cs * Cl * (1 + 1 / Real.log 2) * X := by
      calc _ = Cs * Cl * (p ^ 2 / N * ((1 + Real.log R) * R ^ (max 0 (10 - 2 * r)))) := by ring
        _ ≤ Cs * Cl * ((1 + 1 / Real.log 2) * X) :=
          mul_le_mul_of_nonneg_left t1 (mul_nonneg hCs hCl)
        _ = _ := by ring
    have a2 : Ch * R ^ (6 - 2 * r) ≤ Ch / Real.log 2 * X := by
      calc Ch * R ^ (6 - 2 * r) ≤ Ch * (X / Real.log 2) :=
            mul_le_mul_of_nonneg_left (hRe.trans hRX) hCh
        _ = _ := by ring
    have a3 : Cp ^ 2 * N * Wt * (Cbc * (N : ℝ) ^ (-(2 : ℝ))) ≤ Cp ^ 2 * Wt * Cbc / Real.log 2 * X := by
      calc _ = Cp ^ 2 * Wt * Cbc * ((N : ℝ) * (N : ℝ) ^ (-(2 : ℝ))) := by ring
        _ ≤ Cp ^ 2 * Wt * Cbc * (X / Real.log 2) :=
          mul_le_mul_of_nonneg_left (hNinv.trans hRX) (by positivity)
        _ = _ := by ring
    have a4 : Cs * Real.log N * (Ct * R ^ (6 - 2 * r)) ≤ Cs * Ct * X := by
      calc _ = Cs * Ct * (Real.log N * R ^ (6 - 2 * r)) := by ring
        _ ≤ Cs * Ct * X := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hRe hlogN0) (mul_nonneg hCs hCt)
    have a5 : Cp ^ 2 * N * (Ct * ((N : ℝ) ^ a) ^ (6 - 2 * r)) = Cp ^ 2 * Ct * Y := by
      rw [← hfar]; ring
    have hc1 : 0 ≤ Cs * Cl * (1 + 1 / Real.log 2) := by positivity
    have hc2 : 0 ≤ Ch / Real.log 2 := by positivity
    have hc3 : 0 ≤ Cp ^ 2 * Wt * Cbc / Real.log 2 := by positivity
    have hc4 : 0 ≤ Cs * Ct := by positivity
    have hc5 : 0 ≤ Cp ^ 2 * Ct := by positivity
    nlinarith [mul_nonneg hc1 hY0, mul_nonneg hc2 hY0, mul_nonneg hc3 hY0, mul_nonneg hc4 hY0,
      mul_nonneg hc5 hX0]
  calc _ ≤ K0 * ((Cs * Cl * (1 + 1 / Real.log 2) +
          2 * (Ch / Real.log 2 + Cp ^ 2 * Wt * Cbc / Real.log 2) + 2 * (Cs * Ct + Cp ^ 2 * Ct)) *
            (X + Y)) := mul_le_mul_of_nonneg_left hsum hK0
    _ = _ := by rw [hX, hY, hm]; ring

end CoulombCutoff
