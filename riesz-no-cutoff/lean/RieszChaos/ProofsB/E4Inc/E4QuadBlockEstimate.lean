module

public import RieszChaos.ProofsB.E4Inc.E4QuadBlock
public import RieszChaos.ProofsB.E4Inc.E4QuadHSEstimate
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E4Inc.E4IncForceRowL2
public import RieszChaos.ProofsB.ECM1SmoothKernel
public import RieszChaos.Setting.Empirical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Uniform Hilbert–Schmidt bound for the regularised linearised kernel:
`‖T^R‖_HS² ≤ C R⁻¹` for every cutoff `R ∈ (0,1]`. -/
theorem kernelHSSq_regularisedLinearisedKernel_le
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      kernelHSSq (vlasovMeasure f s) (regularisedLinearisedKernel 2 χ R f s) ≤
        C * R ^ (-1 : ℝ) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hs
  obtain ⟨Bψ, hBψ0, hBψ⟩ := ecm1_score_bound hf
  obtain ⟨C0, hC00, hrow⟩ := regularisedForceKernel_row_sq_le hf hT0 hχ
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hBψ s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  refine ⟨Bψ ^ 2 * C0, by positivity, fun R hR hR1 => ?_⟩
  let T : Phase → Phase → ℝ := regularisedLinearisedKernel 2 χ R f s
  let L : Phase → Phase → Pos := fun x y : Phase => regularisedForceKernel 2 χ R f s x y
  have hTm : Measurable (Function.uncurry T) := by
    have h := measurable_regularisedLinearisedKernel_soft hχ hf hs hR.le
    convert h using 1
    funext p
    rfl
  have hT2_int : Integrable (fun p : Phase × Phase => (T p.1 p.2) ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine integrable_bdd_prob (hTm.pow_const 2)
      (C := (Bψ * (2 * R ^ (-2 : ℝ))) ^ 2) fun p => ?_
    have hb := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs hR hCρ0 hρs
      hBψ0 hψs hρint p.1 p.2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hpt : ∀ x y : Phase, (T x y) ^ 2 ≤
      Bψ ^ 2 * ‖L x y‖ ^ 2 := by
    intro x y
    have hinner : T x y = inner ℝ (velocityScore f s x) (L x y) := rfl
    rw [hinner]
    have h1 := abs_real_inner_le_norm (velocityScore f s x) (L x y)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at hsq
    have hb : ‖velocityScore f s x‖ ^ 2 ≤ Bψ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hψs x) 2
    exact hsq.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have hLm : Measurable (Function.uncurry L) := by
    simpa only [L] using regularisedForceKernel_measurable D hs hR
  have hL2_int : Integrable (fun p : Phase × Phase => ‖L p.1 p.2‖ ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine integrable_bdd_prob ((hLm.norm).pow_const 2)
      (C := (2 * R ^ (-2 : ℝ)) ^ 2) fun p => ?_
    have hbd : ‖L p.1 p.2‖ ≤ 2 * R ^ (-2 : ℝ) := by
      simpa only [L] using regularisedForceKernel_norm_le D hs hR p.1 p.2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hmono : ∫ p : Phase × Phase, (T p.1 p.2) ^ 2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤
      ∫ p : Phase × Phase, Bψ ^ 2 * ‖L p.1 p.2‖ ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    integral_mono hT2_int (hL2_int.const_mul (Bψ ^ 2)) (fun p => hpt p.1 p.2)
  have houter_int : Integrable (fun x : Phase =>
      ∫ y : Phase, ‖L x y‖ ^ 2 ∂(vlasovMeasure f s)) (vlasovMeasure f s) :=
    hL2_int.integral_prod_left
  have houter_le : ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2
      ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤ C0 * R ^ (-1 : ℝ) := by
    have h := integral_mono houter_int (integrable_const (C0 * R ^ (-1 : ℝ)))
      (fun x => by simpa only [L] using hrow R hR hR1 s hs x)
    simpa [integral_const, probReal_univ] using h
  have hLval : ∫ p : Phase × Phase, ‖L p.1 p.2‖ ^ 2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) =
      ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) :=
    integral_prod (fun p : Phase × Phase => ‖L p.1 p.2‖ ^ 2) hL2_int
  have hTprod : kernelHSSq (vlasovMeasure f s) T =
      ∫ p : Phase × Phase, (T p.1 p.2) ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    (integral_prod (fun p : Phase × Phase => (T p.1 p.2) ^ 2) hT2_int).symm
  rw [hTprod]
  calc ∫ p : Phase × Phase, (T p.1 p.2) ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
      ≤ ∫ p : Phase × Phase, Bψ ^ 2 * ‖L p.1 p.2‖ ^ 2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := hmono
    _ = Bψ ^ 2 * ∫ p : Phase × Phase, ‖L p.1 p.2‖ ^ 2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
        integral_const_mul _ _
    _ = Bψ ^ 2 * ∫ x : Phase, ∫ y : Phase, ‖L x y‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by rw [hLval]
    _ ≤ Bψ ^ 2 * (C0 * R ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left houter_le (sq_nonneg Bψ)
    _ = Bψ ^ 2 * C0 * R ^ (-1 : ℝ) := by ring

/-- **Physical quadratic pair-block estimate.**  The symmetrised pair block
`pairKernelAverage ((2/N) S_a - S_d)` produced by the exact cancellation of
the `T^a` term is bounded in `L²` by
`C Q₂ (N⁻² a⁻¹ + d⁻¹)`, where `Q₂` bounds the Hilbert–Schmidt norm of
`Q = physIncrementKernel`. -/
theorem physIncrement_pairBlock_quad_sq_le
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0)
    {Q2 : ℝ} (hQ20 : 0 ≤ Q2)
    (hQ2 : kernelHSSq (vlasovMeasure f s) (physIncrementKernel D N s t t') ≤ Q2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a d : ℝ, 0 < a → a ≤ 1 → 0 < d → d ≤ 1 →
      ∫ W : Fin N → Phase,
        (pairKernelAverage
          (fun x y : Phase =>
            (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y -
              physIncCompKernel D N s t t' d x y) W) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
        C * Q2 * ((N : ℝ)⁻¹ ^ 2 * a ^ (-1 : ℝ) + d ^ (-1 : ℝ)) := by
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs).map_eq
    rw [← hmap]
    infer_instance
  have hN1 : 1 ≤ N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  obtain ⟨Bψ, hBψ0, hBψ⟩ := ecm1_score_bound hf
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hBψ s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  obtain ⟨CT, hCT0, hCT⟩ := kernelHSSq_regularisedLinearisedKernel_le D hs
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  let CQ : ℝ := 2 * (CP / softCutoffScale σ N)
  have hCQ0 : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (by norm_num) (div_nonneg hCP0 hd0.le)
  have hQb : ∀ z z', |physIncrementKernel D N s t t' z z'| ≤ CQ := by
    intro z z'
    have h₁ := hCP N hN1 s hs t' ht' (D.Φ 0 s z) (D.Φ 0 s z')
    have h₂ := hCP N hN1 s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
    have e : physIncrementKernel D N s t t' z z' =
        D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z') -
          D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z') := rfl
    rw [e]
    have hsub := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s z) (D.Φ 0 s z'))
      (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))
    dsimp [CQ]
    linarith
  have hQm : Measurable (Function.uncurry (physIncrementKernel D N s t t')) :=
    (physIncrementKernel_contDiff D hs ht ht').continuous.measurable
  have hQsym : IsPointwiseSymmetricKernel (physIncrementKernel D N s t t') :=
    fun z z' => physIncrementKernel_symm D N hs ht ht' z z'
  have hQcent : IsSeparatelyCentredKernel (vlasovMeasure f s)
      (physIncrementKernel D N s t t') :=
    ⟨fun z => physIncrementKernel_centred_second D hN1 hs ht ht' z,
      fun z' => physIncrementKernel_centred_first D hN1 hs ht ht' z'⟩
  refine ⟨32 * CT, by positivity, fun a d ha ha1 hd hd1 => ?_⟩
  let Ta : Phase → Phase → ℝ := regularisedLinearisedKernel 2 χ a f s
  let Td : Phase → Phase → ℝ := regularisedLinearisedKernel 2 χ d f s
  have hTa_m : Measurable (Function.uncurry Ta) := by
    have h := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
    convert h using 1
    funext p
    rfl
  have hTd_m : Measurable (Function.uncurry Td) := by
    have h := measurable_regularisedLinearisedKernel_soft hχ hf hs hd.le
    convert h using 1
    funext p
    rfl
  have hTa_bd : ∀ z z', |Ta z z'| ≤ Bψ * (2 * a ^ (-2 : ℝ)) := by
    intro z z'
    exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha hCρ0 hρs
      hBψ0 hψs hρint z z'
  have hTd_bd : ∀ z z', |Td z z'| ≤ Bψ * (2 * d ^ (-2 : ℝ)) := by
    intro z z'
    exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs hd hCρ0 hρs
      hBψ0 hψs hρint z z'
  have hCTa0 : 0 ≤ Bψ * (2 * a ^ (-2 : ℝ)) := mul_nonneg hBψ0 (by positivity)
  have hCTd0 : 0 ≤ Bψ * (2 * d ^ (-2 : ℝ)) := mul_nonneg hBψ0 (by positivity)
  have hTcent_a : IsSeparatelyCentredKernel (vlasovMeasure f s) Ta := by
    simpa only [Ta] using ecm1_regularisedLinearisedKernel_separatelyCentred hf
      (softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame) hT0 hχ ha hs
  have hTcent_d : IsSeparatelyCentredKernel (vlasovMeasure f s) Td := by
    simpa only [Td] using ecm1_regularisedLinearisedKernel_separatelyCentred hf
      (softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame) hT0 hχ hd hs
  have hPa := pairKernelAverage_compSym_sq_le (N := N) hN1 (μ := vlasovMeasure f s)
    (Q := physIncrementKernel D N s t t') (T := Ta)
    hQm hTa_m hCQ0 hCTa0 hQb hTa_bd hQsym hQcent hTcent_a
    hQ20 (mul_nonneg hCT0 (Real.rpow_nonneg ha.le _)) hQ2
    (by simpa only [Ta] using hCT a ha ha1)
  have hPd := pairKernelAverage_compSym_sq_le (N := N) hN1 (μ := vlasovMeasure f s)
    (Q := physIncrementKernel D N s t t') (T := Td)
    hQm hTd_m hCQ0 hCTd0 hQb hTd_bd hQsym hQcent hTcent_d
    hQ20 (mul_nonneg hCT0 (Real.rpow_nonneg hd.le _)) hQ2
    (by simpa only [Td] using hCT d hd hd1)
  let X : Config N → ℝ := fun W => pairKernelAverage
    (fun x y : Phase =>
      kernelComposition (vlasovMeasure f s)
          (transposedKernel (physIncrementKernel D N s t t')) Ta x y +
        kernelComposition (vlasovMeasure f s)
          (transposedKernel Ta) (physIncrementKernel D N s t t') x y) W
  let Y : Config N → ℝ := fun W => pairKernelAverage
    (fun x y : Phase =>
      kernelComposition (vlasovMeasure f s)
          (transposedKernel (physIncrementKernel D N s t t')) Td x y +
        kernelComposition (vlasovMeasure f s)
          (transposedKernel Td) (physIncrementKernel D N s t t') x y) W
  have hX2_int : Integrable (fun W : Config N => (X W) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure f s) := by
    simpa only [X, Ta] using integrable_pairKernelAverage_compSym_sq (N := N)
      (μ := vlasovMeasure f s) hQm hTa_m hCQ0 hCTa0 hQb hTa_bd
  have hY2_int : Integrable (fun W : Config N => (Y W) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure f s) := by
    simpa only [Y, Td] using integrable_pairKernelAverage_compSym_sq (N := N)
      (μ := vlasovMeasure f s) hQm hTd_m hCQ0 hCTd0 hQb hTd_bd
  have hpoint : ∀ W : Config N,
      pairKernelAverage
        (fun x y : Phase =>
          (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y -
            physIncCompKernel D N s t t' d x y) W =
        (2 / (N : ℝ)) * X W - Y W := by
    intro W
    have hsub := pairKernelAverage_sub_e4 (N := N)
      (fun x y : Phase => (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y)
      (physIncCompKernel D N s t t' d) W
    have hmul := pairKernelAverage_const_mul_e4 (N := N) (2 / (N : ℝ))
      (physIncCompKernel D N s t t' a) W
    rw [← hsub, hmul]
    simp only [X, Y]
    unfold physIncCompKernel
    rfl
  let c : ℝ := 2 / (N : ℝ)
  have hpt : ∀ W : Config N, (c * X W - Y W) ^ 2 ≤
      2 * c ^ 2 * (X W) ^ 2 + 2 * (Y W) ^ 2 := by
    intro W
    nlinarith [sq_nonneg (c * X W + Y W), sq_nonneg (c * X W - Y W),
      sq_nonneg (X W), sq_nonneg (Y W)]
  have hR_int : Integrable (fun W : Config N =>
      2 * c ^ 2 * (X W) ^ 2 + 2 * (Y W) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure f s) :=
    (hX2_int.const_mul (2 * c ^ 2)).add (hY2_int.const_mul 2)
  have hLm : Measurable (fun W : Config N => c * X W - Y W) := by
    have hXm : Measurable X := by
      have hSm : Measurable (Function.uncurry (fun x y : Phase =>
          kernelComposition (vlasovMeasure f s)
              (transposedKernel (physIncrementKernel D N s t t')) Ta x y +
            kernelComposition (vlasovMeasure f s)
              (transposedKernel Ta) (physIncrementKernel D N s t t') x y)) := by
        have hQtm := measurable_transposedKernel hQm
        have hTtm := measurable_transposedKernel hTa_m
        have hP := measurable_kernelComposition (μ := vlasovMeasure f s) hQtm hTa_m
        have hPt := measurable_kernelComposition (μ := vlasovMeasure f s) hTtm hQm
        have h := hP.add hPt
        convert h using 1
        funext p
        rfl
      simpa only [X] using measurable_pairKernelAverage hSm
    have hYm : Measurable Y := by
      have hSm : Measurable (Function.uncurry (fun x y : Phase =>
          kernelComposition (vlasovMeasure f s)
              (transposedKernel (physIncrementKernel D N s t t')) Td x y +
            kernelComposition (vlasovMeasure f s)
              (transposedKernel Td) (physIncrementKernel D N s t t') x y)) := by
        have hQtm := measurable_transposedKernel hQm
        have hTtm := measurable_transposedKernel hTd_m
        have hP := measurable_kernelComposition (μ := vlasovMeasure f s) hQtm hTd_m
        have hPt := measurable_kernelComposition (μ := vlasovMeasure f s) hTtm hQm
        have h := hP.add hPt
        convert h using 1
        funext p
        rfl
      simpa only [Y] using measurable_pairKernelAverage hSm
    exact (measurable_const.mul hXm).sub hYm
  have hL_int : Integrable (fun W : Config N => (c * X W - Y W) ^ 2)
      (Measure.pi fun _ : Fin N => vlasovMeasure f s) := by
    refine hR_int.mono' (hLm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with W
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt W
  have hmono := integral_mono hL_int hR_int hpt
  have hval : ∫ W : Config N,
      2 * c ^ 2 * (X W) ^ 2 + 2 * (Y W) ^ 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) =
      2 * c ^ 2 * (∫ W : Config N, (X W) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) +
      2 * (∫ W : Config N, (Y W) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) := by
    rw [integral_add (hX2_int.const_mul (2 * c ^ 2)) (hY2_int.const_mul 2),
      integral_const_mul, integral_const_mul]
  have hc_sq : c ^ 2 = 4 * (N : ℝ)⁻¹ ^ 2 := by
    dsimp [c]
    field_simp
    ring
  have hX_bound : ∫ W : Config N, (X W) ^ 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
      4 * Q2 * (CT * a ^ (-1 : ℝ)) := by
    simpa only [X, Ta] using hPa
  have hY_bound : ∫ W : Config N, (Y W) ^ 2
      ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
      4 * Q2 * (CT * d ^ (-1 : ℝ)) := by
    simpa only [Y, Td] using hPd
  have hc0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hQ2CT0 : 0 ≤ Q2 * CT := mul_nonneg hQ20 hCT0
  have ha_neg1 : 0 ≤ a ^ (-1 : ℝ) := Real.rpow_nonneg ha.le _
  have hd_neg1 : 0 ≤ d ^ (-1 : ℝ) := Real.rpow_nonneg hd.le _
  have hrewrite : ∀ W : Config N,
      pairKernelAverage
        (fun x y : Phase =>
          (2 / (N : ℝ)) * physIncCompKernel D N s t t' a x y -
            physIncCompKernel D N s t t' d x y) W =
      c * X W - Y W := hpoint
  simp_rw [hrewrite]
  calc ∫ W : Config N, (c * X W - Y W) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)
      ≤ ∫ W : Config N, 2 * c ^ 2 * (X W) ^ 2 + 2 * (Y W) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) := hmono
    _ = 2 * c ^ 2 * (∫ W : Config N, (X W) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) +
        2 * (∫ W : Config N, (Y W) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) := hval
    _ ≤ 2 * c ^ 2 * (4 * Q2 * (CT * a ^ (-1 : ℝ))) +
        2 * (4 * Q2 * (CT * d ^ (-1 : ℝ))) := by
        gcongr
    _ ≤ (32 * CT) * Q2 *
          ((N : ℝ)⁻¹ ^ 2 * a ^ (-1 : ℝ) + d ^ (-1 : ℝ)) := by
        rw [hc_sq]
        have hQCTd : 0 ≤ Q2 * CT * d ^ (-1 : ℝ) :=
          mul_nonneg hQ2CT0 hd_neg1
        nlinarith [hQCTd]

end RieszChaos.ProofsB.E4Inc
