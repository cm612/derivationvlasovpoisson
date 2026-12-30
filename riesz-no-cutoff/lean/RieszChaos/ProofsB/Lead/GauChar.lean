module

public import RieszChaos.Soft.GaussianDefs
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Characteristic functions of the Gaussian limit (Gau step 1)

Finite linear combinations of a pre-Brownian motion are real Gaussian, with
characteristic function `exp(-Var/2)`. For the joint Gaussian limit pair the
characteristic function factorises over the two independent Brownian motions. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace RieszChaos.ProofsB

/-- Characteristic function of a finite Brownian linear combination, in integral form. -/
theorem gau_linear_integral {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {ι : Type*} [Fintype ι] (s : ι → ℝ≥0) (c : ι → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ i, c i * B (s i) ω : ℝ) : ℂ)) ∂P =
      Complex.exp (-((∑ i, ∑ j, c i * c j * ((min (s i) (s j) : ℝ≥0) : ℝ) : ℝ) : ℂ) / 2) := by
  set X : Ω → ℝ := fun ω => ∑ i, c i * B (s i) ω with hXdef
  have hG : IsGaussianProcess B P := hB.isGaussianProcess
  let I : Finset ℝ≥0 := Finset.univ.image s
  have hmem : ∀ i, s i ∈ I := fun i => Finset.mem_image_of_mem s (Finset.mem_univ i)
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ∑ i : ι, c i • (ContinuousLinearMap.proj (⟨s i, hmem i⟩ : I) : (I → ℝ) →L[ℝ] ℝ)
  have hL : ∀ v : I → ℝ, L v = ∑ i, c i * v ⟨s i, hmem i⟩ := by
    intro v
    simp [L]
  have hXL : HasGaussianLaw X P := by
    have h := (hG.hasGaussianLaw I).map_fun L
    convert h using 1
    funext ω
    rw [hL]
    simp [X, Finset.restrict]
  have hmean : P[X] = 0 := by
    simp only [X]
    rw [integral_finsetSum _ (fun i _ => (hB.integrable_eval (s i)).const_mul (c i))]
    simp [integral_const_mul, hB.integral_eval]
  have hm : ∀ i, MemLp (fun ω => c i * B (s i) ω) 2 P := fun i =>
    ((hG.hasGaussianLaw_eval (s i)).memLp_two).const_mul (c i)
  have hVar : Var[X; P] = ∑ i, ∑ j, c i * c j * ((min (s i) (s j) : ℝ≥0) : ℝ) := by
    rw [← covariance_self hXL.aemeasurable]
    have hX : X = fun ω => ∑ i, (fun ω => c i * B (s i) ω) ω := by
      funext ω
      simp [X]
    rw [hX, covariance_fun_sum_fun_sum hm hm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_fun_eval]
    ring
  have hchar : charFun (P.map X) 1 =
      Complex.exp (-((∑ i, ∑ j, c i * c j * ((min (s i) (s j) : ℝ≥0) : ℝ) : ℝ) : ℂ) / 2) := by
    rw [hXL.map_eq_gaussianReal, hmean, charFun_gaussianReal, hVar,
      Real.coe_toNNReal _ (by rw [← hVar]; exact variance_nonneg _ _)]
    congr 1
    push_cast
    ring
  have hXm : AEMeasurable X P :=
    Finset.aemeasurable_fun_sum _ (fun i _ => (hB.aemeasurable (s i)).const_mul (c i))
  rw [← hchar, charFun_apply, integral_map hXm]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [X, mul_comm]
  · exact Measurable.aestronglyMeasurable (by fun_prop)

/-- Factorisation of the characteristic function over two independent real variables. -/
theorem gau_indep_integral {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    ∫ ω, Complex.exp (Complex.I * ((X ω + Y ω : ℝ) : ℂ)) ∂P =
      (∫ ω, Complex.exp (Complex.I * (X ω : ℂ)) ∂P) *
        ∫ ω, Complex.exp (Complex.I * (Y ω : ℂ)) ∂P := by
  have hI : IndepFun (fun ω => Complex.exp (Complex.I * (X ω : ℂ)))
      (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) P :=
    hXY.comp (φ := fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (ψ := fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
      (by fun_prop) (by fun_prop)
  have hE : Measurable (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ))) := by fun_prop
  have hXe : AEStronglyMeasurable (fun ω => Complex.exp (Complex.I * (X ω : ℂ))) P :=
    (hE.comp_aemeasurable hX).aestronglyMeasurable
  have hYe : AEStronglyMeasurable (fun ω => Complex.exp (Complex.I * (Y ω : ℂ))) P :=
    (hE.comp_aemeasurable hY).aestronglyMeasurable
  rw [← hI.integral_mul_eq_mul_integral hXe hYe]
  congr 1
  funext ω
  simp only [Pi.mul_apply]
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Sample path of the first Gaussian component at the points `g i`, with the
drift-free second component at the points `g' j`. -/
noncomputable def gauY {β : ℝ → ℝ} {κ T M : ℝ} (L : SoftGaussianLimit β κ T M)
    {ι ι' : Type*} (g : ι → softTimeInterval T) (g' : ι' → softTimeInterval M)
    (ω : L.Ω) : ι ⊕ ι' → ℝ :=
  Sum.elim (fun i => L.pathFirst ω (g i))
    (fun j => L.pathSecond ω (g' j) - κ * (g' j).1)

/-- Covariance kernel of the Gaussian pair: `4β(min)` on the first block,
`4κ min` on the second block, and `0` between blocks. -/
noncomputable def gauC (β : ℝ → ℝ) (κ : ℝ) {T M : ℝ} {ι ι' : Type*}
    (g : ι → softTimeInterval T) (g' : ι' → softTimeInterval M) :
    ι ⊕ ι' → ι ⊕ ι' → ℝ
  | Sum.inl i, Sum.inl i' => 4 * β (min (g i).1 (g i').1)
  | Sum.inr j, Sum.inr j' => 4 * κ * min (g' j).1 (g' j').1
  | _, _ => 0

theorem gau_min_first {β : ℝ → ℝ} {T : ℝ} (hβ0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ β t)
    (hβm : MonotoneOn β (Set.Icc 0 T)) {a b : ℝ} (ha : a ∈ Set.Icc 0 T)
    (hb : b ∈ Set.Icc 0 T) :
    ((min (Real.toNNReal (2 * β a)) (Real.toNNReal (2 * β b)) : ℝ≥0) : ℝ) =
      2 * β (min a b) := by
  have h2a : 0 ≤ 2 * β a := mul_nonneg two_pos.le (hβ0 a ha)
  have h2b : 0 ≤ 2 * β b := mul_nonneg two_pos.le (hβ0 b hb)
  rw [NNReal.coe_min, Real.coe_toNNReal _ h2a, Real.coe_toNNReal _ h2b]
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (show 2 * β a ≤ 2 * β b by linarith [hβm ha hb h])]
  · rw [min_eq_right h, min_eq_right (show 2 * β b ≤ 2 * β a by linarith [hβm hb ha h])]

theorem gau_min_second {κ : ℝ} (hκ : 0 ≤ κ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((min (Real.toNNReal (2 * κ * a)) (Real.toNNReal (2 * κ * b)) : ℝ≥0) : ℝ) =
      2 * κ * min a b := by
  have h2a : 0 ≤ 2 * κ * a := mul_nonneg (mul_nonneg two_pos.le hκ) ha
  have h2b : 0 ≤ 2 * κ * b := mul_nonneg (mul_nonneg two_pos.le hκ) hb
  rw [NNReal.coe_min, Real.coe_toNNReal _ h2a, Real.coe_toNNReal _ h2b]
  have h0 : 0 ≤ 2 * κ := mul_nonneg two_pos.le hκ
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h h0)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h h0)]

/-- Measurability of the Gaussian observation vector `gauY`. -/
theorem gauY_aemeasurable {β : ℝ → ℝ} {κ T M : ℝ} (L : SoftGaussianLimit β κ T M)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (g : ι → softTimeInterval T)
    (g' : ι' → softTimeInterval M) :
    letI : MeasurableSpace L.Ω := L.mΩ
    haveI : IsProbabilityMeasure L.μ := L.prob
    AEMeasurable (fun ω => gauY L g g' ω) L.μ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  have hfirst : Measurable L.pathFirst := measurable_fst.comp L.measurable_pair
  have hsecond : Measurable L.pathSecond := measurable_snd.comp L.measurable_pair
  refine (Measurable.of_eval fun x => ?_).aemeasurable
  rcases x with i | j
  · exact (continuous_eval_const (g i)).measurable.comp hfirst
  · exact ((continuous_eval_const (g' j)).measurable.comp hsecond).sub
      measurable_const

/-- **Characteristic function of the Gaussian pair (GauChar).** For the Gaussian limit
`L` with `β ≥ 0` monotone on `[0,T]` and `κ ≥ 0`, the characteristic function of
`∑ ξ_i gauY_i` is `exp(-(∑ ξ_i ξ_j gauC_ij)/4)`. -/
theorem gau_charFun {β : ℝ → ℝ} {κ T M : ℝ} (L : SoftGaussianLimit β κ T M)
    (hβ0 : ∀ t ∈ Set.Icc 0 T, 0 ≤ β t) (hβm : MonotoneOn β (Set.Icc 0 T)) (hκ : 0 ≤ κ)
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (g : ι → softTimeInterval T)
    (g' : ι' → softTimeInterval M) (ξ : ι ⊕ ι' → ℝ) :
    letI : MeasurableSpace L.Ω := L.mΩ
    haveI : IsProbabilityMeasure L.μ := L.prob
    ∫ ω, Complex.exp (Complex.I * ((∑ i, ξ i * gauY L g g' ω i : ℝ) : ℂ)) ∂L.μ =
      Complex.exp (-((∑ i, ∑ j, ξ i * ξ j * gauC β κ g g' i j : ℝ) : ℂ) / 4) := by
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  have hBp : IsPreBrownianReal L.B L.μ := L.brownian_B.toIsPreBrownianReal
  have hBt : IsPreBrownianReal L.Btilde L.μ := L.brownian_Btilde.toIsPreBrownianReal
  set s : ι → ℝ≥0 := fun i => Real.toNNReal (2 * β (g i).1) with hs
  set t : ι' → ℝ≥0 := fun j => Real.toNNReal (2 * κ * (g' j).1) with ht
  set X1 : L.Ω → ℝ := fun ω => ∑ i, ξ (Sum.inl i) * L.B (s i) ω with hX1
  set X2 : L.Ω → ℝ := fun ω => ∑ j, ξ (Sum.inr j) * L.Btilde (t j) ω with hX2
  have hae1 : ∀ᵐ ω ∂L.μ, ∀ i, L.pathFirst ω (g i) = L.B (s i) ω :=
    Filter.eventually_all.2 fun i => L.ae_pathFirst.mono fun ω h => h (g i)
  have hae2 : ∀ᵐ ω ∂L.μ, ∀ j, L.pathSecond ω (g' j) - κ * (g' j).1 = L.Btilde (t j) ω :=
    Filter.eventually_all.2 fun j => L.ae_pathSecond.mono fun ω h => by
      rw [h (g' j)]
      ring
  have hcongr : (fun ω => Complex.exp (Complex.I * ((∑ i, ξ i * gauY L g g' ω i : ℝ) : ℂ)))
      =ᵐ[L.μ] (fun ω => Complex.exp (Complex.I * (((X1 ω + X2 ω) : ℝ) : ℂ))) := by
    filter_upwards [hae1, hae2] with ω h1 h2
    have hsum : ∑ i, ξ i * gauY L g g' ω i = X1 ω + X2 ω := by
      rw [Fintype.sum_sum_type]
      simp only [gauY, Sum.elim_inl, Sum.elim_inr, hX1, hX2]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [h1 i]
      · exact Finset.sum_congr rfl fun j _ => by rw [h2 j]
    simp only [hsum]
  rw [integral_congr_ae hcongr]
  have hms : ∀ i, s i ∈ Finset.univ.image s := fun i =>
    Finset.mem_image_of_mem s (Finset.mem_univ i)
  have hmt : ∀ j, t j ∈ Finset.univ.image t := fun j =>
    Finset.mem_image_of_mem t (Finset.mem_univ j)
  have hind : IndepFun X1 X2 L.μ := by
    have hI := L.independent (Finset.univ.image s) (Finset.univ.image t)
    have hΦ : Measurable (fun v : (↥(Finset.univ.image s)) → ℝ =>
        ∑ i, ξ (Sum.inl i) * v ⟨s i, hms i⟩) := by
      fun_prop
    have hΨ : Measurable (fun v : (↥(Finset.univ.image t)) → ℝ =>
        ∑ j, ξ (Sum.inr j) * v ⟨t j, hmt j⟩) := by
      fun_prop
    exact hI.comp hΦ hΨ
  have hXm1 : AEMeasurable X1 L.μ :=
    Finset.aemeasurable_fun_sum _ (fun i _ => (hBp.aemeasurable (s i)).const_mul _)
  have hXm2 : AEMeasurable X2 L.μ :=
    Finset.aemeasurable_fun_sum _ (fun j _ => (hBt.aemeasurable (t j)).const_mul _)
  rw [gau_indep_integral hind hXm1 hXm2]
  have h1 : ∫ ω, Complex.exp (Complex.I * ((∑ i, ξ (Sum.inl i) * L.B (s i) ω : ℝ) : ℂ))
      ∂L.μ = Complex.exp (-((∑ i, ∑ j, ξ (Sum.inl i) * ξ (Sum.inl j) *
        ((min (s i) (s j) : ℝ≥0) : ℝ) : ℝ) : ℂ) / 2) :=
    gau_linear_integral hBp s (fun i => ξ (Sum.inl i))
  have h2 : ∫ ω, Complex.exp (Complex.I * ((∑ j, ξ (Sum.inr j) * L.Btilde (t j) ω : ℝ) : ℂ))
      ∂L.μ = Complex.exp (-((∑ i, ∑ j, ξ (Sum.inr i) * ξ (Sum.inr j) *
        ((min (t i) (t j) : ℝ≥0) : ℝ) : ℝ) : ℂ) / 2) :=
    gau_linear_integral hBt t (fun j => ξ (Sum.inr j))
  have hV1 : (∑ i, ∑ j, ξ (Sum.inl i) * ξ (Sum.inl j) * ((min (s i) (s j) : ℝ≥0) : ℝ)) =
      (1 / 2) * ∑ i, ∑ j, ξ (Sum.inl i) * ξ (Sum.inl j) * (4 * β (min (g i).1 (g j).1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ((min (s i) (s j) : ℝ≥0) : ℝ) = 2 * β (min (g i).1 (g j).1) :=
      gau_min_first hβ0 hβm (g i).2 (g j).2
    rw [hc]
    ring
  have hV2 : (∑ i, ∑ j, ξ (Sum.inr i) * ξ (Sum.inr j) * ((min (t i) (t j) : ℝ≥0) : ℝ)) =
      (1 / 2) * ∑ i, ∑ j, ξ (Sum.inr i) * ξ (Sum.inr j) * (4 * κ * min (g' i).1 (g' j).1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : ((min (t i) (t j) : ℝ≥0) : ℝ) = 2 * κ * min (g' i).1 (g' j).1 :=
      gau_min_second hκ (g' i).2.1 (g' j).2.1
    rw [hc]
    ring
  have hS : (∑ x, ∑ y, ξ x * ξ y * gauC β κ g g' x y) =
      (∑ i, ∑ j, ξ (Sum.inl i) * ξ (Sum.inl j) * (4 * β (min (g i).1 (g j).1))) +
        (∑ i, ∑ j, ξ (Sum.inr i) * ξ (Sum.inr j) * (4 * κ * min (g' i).1 (g' j).1)) := by
    simp [Fintype.sum_sum_type, gauC]
  have hR : (∑ i, ∑ j, ξ (Sum.inl i) * ξ (Sum.inl j) * ((min (s i) (s j) : ℝ≥0) : ℝ)) +
      (∑ i, ∑ j, ξ (Sum.inr i) * ξ (Sum.inr j) * ((min (t i) (t j) : ℝ≥0) : ℝ)) =
      (∑ x, ∑ y, ξ x * ξ y * gauC β κ g g' x y) / 2 := by
    rw [hV1, hV2, hS]
    ring
  have hRc : ((∑ i, ∑ j, ξ (Sum.inl i) * ξ (Sum.inl j) * ((min (s i) (s j) : ℝ≥0) : ℝ) : ℝ) : ℂ) +
      ((∑ i, ∑ j, ξ (Sum.inr i) * ξ (Sum.inr j) * ((min (t i) (t j) : ℝ≥0) : ℝ) : ℝ) : ℂ) =
      ((∑ x, ∑ y, ξ x * ξ y * gauC β κ g g' x y : ℝ) : ℂ) / 2 := by
    rw [← Complex.ofReal_add, hR, Complex.ofReal_div]
    norm_num
  rw [h1, h2, ← Complex.exp_add]
  congr 1
  linear_combination (-1 / 2 : ℂ) * hRc

/-- **Monotonicity of `β` (GauChar).** For a Coulomb profile on `[0,T0]` with `T0 > 0`,
`t ↦ β(t) = π ∫_0^t I_s ds` is nondecreasing on `[0,T0]`, since `I_s > 0` there. -/
theorem gau_softBeta_monotoneOn {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) : MonotoneOn (softBeta f) (softTimeInterval T0) := by
  have heq : ∀ s, landauCoefficient f s = landauCoefficientAux f s := fun s => by
    simp [landauCoefficient, landauCoefficientAux, landauIntegrand, landauIntegrandAux,
      softPerpProjection, softPerpProjectionAux]
  have hcont : ContinuousOn (landauCoefficient f) (softTimeInterval T0) :=
    (continuousOn_landauCoefficientAux hf hT0).congr (fun s _ => heq s)
  have hpos : ∀ s ∈ softTimeInterval T0, 0 ≤ landauCoefficient f s :=
    fun s hs => (landauCoefficient_pos hf hs).le
  have hint : ∀ c ∈ softTimeInterval T0,
      IntervalIntegrable (landauCoefficient f) (volume : Measure ℝ) 0 c := by
    intro c hc
    have hsub : Set.uIcc 0 c ⊆ softTimeInterval T0 := by
      intro u hu
      rw [Set.uIcc_of_le hc.1] at hu
      exact ⟨hu.1, hu.2.trans hc.2⟩
    exact (hcont.mono hsub).intervalIntegrable (μ := volume)
  intro a ha b hb hab
  have hdiff : softBeta f b - softBeta f a = Real.pi * ∫ s in a..b, landauCoefficient f s := by
    unfold softBeta
    rw [← mul_sub, intervalIntegral.integral_interval_sub_left (hint b hb) (hint a ha)]
  have hnn : 0 ≤ ∫ s in a..b, landauCoefficient f s := by
    refine intervalIntegral.integral_nonneg hab (fun s hs => hpos s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
  have : 0 ≤ softBeta f b - softBeta f a := by
    rw [hdiff]
    exact mul_nonneg Real.pi_pos.le hnn
  linarith

end RieszChaos.ProofsB
