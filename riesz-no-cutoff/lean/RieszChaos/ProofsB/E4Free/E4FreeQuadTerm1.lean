module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadAux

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

/-- `L²` bound for the first free-transport summand `freeQuadF1`, the scaled
truncated composition block `(2/N) B_N(S_a)`, with the `K1c` constant. -/
lemma physFreeQuad_f1
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (U : FreeQuadUniformData D T) {N : ℕ} {s t t' : ℝ}
    (I : FreeQuadInstance U N s t t') :
    Measurable (freeQuadF1 D N s t t') ∧
      Integrable (fun Z : Config N => (freeQuadF1 D N s t t' Z) ^ 2)
        (Measure.pi fun _ : Fin N => vlasovMeasure f s) ∧
      (∫ Z : Config N, (freeQuadF1 D N s t t' Z) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) ≤
      (U.K1c * quadLog N ^ 4 * exactCoulombErrorFactor σ N * quadM σ N t t') ^ 2 := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hσ0 : 0 < σ := D.base.hσ0
  have hσ1 : σ ≤ 1 := by linarith [D.base.hσ]
  have hN2 : 2 ≤ N := I.hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hs : s ∈ Set.Icc (0 : ℝ) T := I.hs
  have ht : t ∈ Set.Icc s T := I.ht
  have ht' : t' ∈ Set.Icc t T := I.ht'
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht0' : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := e4_phys_prob D hs0
  let μs : Measure Phase := vlasovMeasure f s
  let d : ℝ := softCutoffScale σ N
  let a : ℝ := exactTruncationScale N
  let m : ℝ := quadM σ N t t'
  let Llog : ℝ := quadLog N
  have hd0 : 0 < d := softCutoffScale_pos hNpos
  have ha0 : 0 < a := exactTruncationScale_pos hNpos
  have ha1 : a ≤ 1 := exactTruncationScale_le_one hN1
  have hd1 : d ≤ 1 := softCutoffScale_le_one hσ0 hN1
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge
  have hLlog1 : 1 ≤ Llog := by dsimp [Llog, quadLog]; linarith
  have hLlog0 : 0 ≤ Llog := by linarith
  have hLlog_sq_le : Llog ^ 2 ≤ Llog ^ 4 := by
    have h : Llog ^ 2 ≤ Llog ^ 2 * Llog ^ 2 := by
      have h2 : 1 ≤ Llog ^ 2 := one_le_pow₀ hLlog1
      calc Llog ^ 2 = 1 * Llog ^ 2 := (one_mul _).symm
        _ ≤ Llog ^ 2 * Llog ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    calc Llog ^ 2 ≤ Llog ^ 2 * Llog ^ 2 := h
      _ = Llog ^ 4 := by ring
  have hLlog4_ge1 : 1 ≤ Llog ^ 4 := one_le_pow₀ hLlog1
  let Efac : ℝ := exactCoulombErrorFactor σ N
  have hEfac0 : 0 ≤ Efac := exactCoulombErrorFactor_nonneg σ N
  have hm0 : 0 ≤ m := quadM_nonneg (sub_nonneg.mpr ht'.1)
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  have hQ2 : kernelHSSq μs Q ≤ (U.Cr * Llog * m) ^ 2 := by
    simpa only [Q, μs, Llog, m] using I.hQ2
  let CQ : ℝ := 2 * (U.CP / d)
  have hCQ0 : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (by norm_num) (div_nonneg U.hCP0 hd0.le)
  have hQb : ∀ z z' : Phase, |Q z z'| ≤ CQ := by
    intro z z'
    simpa only [Q, CQ, d] using I.hQb z z'
  let Ta : Phase → Phase → ℝ := regularisedLinearisedKernel 2 χ a f s
  have hTam : Measurable (Function.uncurry Ta) := by
    have h := measurable_regularisedLinearisedKernel_soft (χ := χ) (f := f)
      hχ hf hs0 ha0.le
    have hfun : Function.uncurry Ta =
        Function.uncurry (fun z z' : Phase =>
          regularisedLinearisedKernel 2 χ a f s z z') := rfl
    rw [hfun]
    exact h
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ U.Cρ := fun x => U.hρb s hs0 x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ U.Bψ := fun z => U.hBψ s hs0 z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs0
  have hTa_bd : ∀ z z' : Phase, |Ta z z'| ≤ U.Bψ * (2 * a ^ (-2 : ℝ)) := by
    intro z z'
    exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs0 ha0
      U.hCρ0 hρs U.hBψ0 hψs hρint z z'
  have hTa_bd0 : 0 ≤ U.Bψ * (2 * a ^ (-2 : ℝ)) :=
    mul_nonneg U.hBψ0 (by positivity)
  have hTcent_a : IsSeparatelyCentredKernel μs Ta := by
    simpa only [Ta, μs] using
      ecm1_regularisedLinearisedKernel_separatelyCentred hf
        (softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame) hT0 hχ ha0 hs0
  have hQcent : IsSeparatelyCentredKernel μs Q :=
    ⟨fun z => physIncrementKernel_centred_second D hN1 hs0 ht0 ht0' z,
      fun z' => physIncrementKernel_centred_first D hN1 hs0 ht0 ht0' z'⟩
  have hQsym : IsPointwiseSymmetricKernel Q :=
    fun z z' => physIncrementKernel_symm D N hs0 ht0 ht0' z z'
  have hQm : Measurable (Function.uncurry Q) := by
    simpa only [Q] using I.hQm
  have hCTa : kernelHSSq μs Ta ≤ U.CT * a ^ (-1 : ℝ) := by
    simpa only [Ta, μs] using U.hCT a ha0 ha1 s hs0
  have hCompFun : (fun x y : Phase =>
        kernelComposition μs (transposedKernel Q) Ta x y +
          kernelComposition μs (transposedKernel Ta) Q x y) =
      physIncCompKernel D N s t t' a := by
    funext x y
    rfl
  have hPa := pairKernelAverage_compSym_sq_le (N := N) hN1 (μ := μs)
    (Q := Q) (T := Ta) hQm hTam hCQ0 hTa_bd0 hQb hTa_bd hQsym hQcent hTcent_a
    (sq_nonneg _) (mul_nonneg U.hCT0 (Real.rpow_nonneg ha0.le _)) hQ2 hCTa
  have hPairSq :
      ∫ W : Config N,
        (pairKernelAverage (physIncCompKernel D N s t t' a) W) ^ 2
          ∂(Measure.pi fun _ : Fin N => μs) ≤
        4 * (U.Cr * Llog * m) ^ 2 * (U.CT * a ^ (-1 : ℝ)) := by
    rw [← hCompFun]
    exact hPa
  let f1 : Config N → ℝ := fun Z =>
    (2 / (N : ℝ)) * pairKernelAverage (physIncCompKernel D N s t t' a) Z
  have hCompSym_m : Measurable (Function.uncurry (physIncCompKernel D N s t t' a)) := by
    have hQtm := measurable_transposedKernel hQm
    have hTtm := measurable_transposedKernel hTam
    have h1 := measurable_kernelComposition (μ := μs) hQtm hTam
    have h2 := measurable_kernelComposition (μ := μs) hTtm hQm
    have hsum := h1.add h2
    rw [← hCompFun]
    have hfun : Function.uncurry (fun x y : Phase =>
        kernelComposition μs (transposedKernel Q) Ta x y +
          kernelComposition μs (transposedKernel Ta) Q x y) =
        Function.uncurry (kernelComposition μs (transposedKernel Q) Ta) +
          Function.uncurry (kernelComposition μs (transposedKernel Ta) Q) := rfl
    rw [hfun]
    exact hsum
  have hf1_meas : Measurable f1 := by
    dsimp [f1]
    exact measurable_const.mul (measurable_pairKernelAverage hCompSym_m)
  have hf1_pair_int : Integrable (fun Z : Config N =>
      (pairKernelAverage (physIncCompKernel D N s t t' a) Z) ^ 2)
      (Measure.pi fun _ : Fin N => μs) := by
    have h := integrable_pairKernelAverage_compSym_sq (N := N) (μ := μs)
      (Q := Q) (T := Ta) hQm hTam hCQ0 hTa_bd0 hQb hTa_bd
    rw [← hCompFun]
    simpa only [Function.uncurry] using h
  have hf1_sq_int : Integrable (fun Z : Config N => f1 Z ^ 2)
      (Measure.pi fun _ : Fin N => μs) := by
    have hEq : (fun Z : Config N => f1 Z ^ 2) =
        fun Z : Config N => (2 / (N : ℝ)) ^ 2 *
          (pairKernelAverage (physIncCompKernel D N s t t' a) Z) ^ 2 := by
      funext Z
      dsimp [f1]
      ring
    rw [hEq]
    exact hf1_pair_int.const_mul _
  have hf1_int_le :
      ∫ Z : Config N, f1 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs) ≤
        (U.K1c * Llog ^ 4 * Efac * m) ^ 2 := by
    have hEq : (fun Z : Config N => f1 Z ^ 2) =
        fun Z : Config N => (2 / (N : ℝ)) ^ 2 *
          (pairKernelAverage (physIncCompKernel D N s t t' a) Z) ^ 2 := by
      funext Z
      dsimp [f1]
      ring
    have hc_sq : (2 / (N : ℝ)) ^ 2 = 4 * ((N : ℝ)⁻¹) ^ 2 := by
      field_simp
      ring
    have hval : ∫ Z : Config N, f1 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs) =
        (2 / (N : ℝ)) ^ 2 *
          ∫ Z : Config N,
            (pairKernelAverage (physIncCompKernel D N s t t' a) Z) ^ 2
              ∂(Measure.pi fun _ : Fin N => μs) := by
      rw [hEq, integral_const_mul]
    have hX10 : 0 ≤ 16 * U.Cr ^ 2 * U.CT :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) U.hCT0
    have hbound1 :
        ∫ Z : Config N, f1 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs) ≤
          16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
            m ^ 2 * a ^ (-1 : ℝ) := by
      rw [hval, hc_sq]
      have hstep := mul_le_mul_of_nonneg_left hPairSq
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ((N : ℝ)⁻¹)))
      calc 4 * ((N : ℝ)⁻¹) ^ 2 *
            ∫ Z : Config N,
              (pairKernelAverage (physIncCompKernel D N s t t' a) Z) ^ 2
                ∂(Measure.pi fun _ : Fin N => μs)
          ≤ 4 * ((N : ℝ)⁻¹) ^ 2 *
              (4 * (U.Cr * Llog * m) ^ 2 * (U.CT * a ^ (-1 : ℝ))) := hstep
        _ = 16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
              m ^ 2 * a ^ (-1 : ℝ) := by ring
    have hKsq : 16 * U.Cr ^ 2 * U.CT ≤ U.K1c ^ 2 := by
      dsimp [FreeQuadUniformData.K1c]
      nlinarith [hX10]
    have hNinv_le : ((N : ℝ)⁻¹) ^ 2 ≤
        (N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) :=
      inv_sq_le_inv_mul_rpow_neg_two hN1 hd0 hd1
    have hEfac_first := exactCoulombErrorFactor_sq_ge_first σ hN1
    have hpre2 : 16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
        m ^ 2 * a ^ (-1 : ℝ) ≤
        (U.K1c * Llog ^ 4 * Efac * m) ^ 2 := by
      have hX1_le : 16 * U.Cr ^ 2 * U.CT ≤ U.K1c ^ 2 := hKsq
      have hE_d : (N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) * a ^ (-1 : ℝ) ≤ Efac ^ 2 :=
        hEfac_first
      have hA0 : 0 ≤ a ^ (-1 : ℝ) := Real.rpow_nonneg ha0.le _
      have hNL_A : 16 * U.Cr ^ 2 * U.CT * ((N : ℝ)⁻¹) ^ 2 * a ^ (-1 : ℝ) ≤
          U.K1c ^ 2 * Efac ^ 2 := by
        have h1 := mul_le_mul hX1_le hNinv_le
          (sq_nonneg ((N : ℝ)⁻¹)) (sq_nonneg U.K1c)
        have h2 := mul_le_mul_of_nonneg_right h1 hA0
        have h3 := mul_le_mul_of_nonneg_left hE_d (sq_nonneg U.K1c)
        have h2' : 16 * U.Cr ^ 2 * U.CT * ((N : ℝ)⁻¹) ^ 2 * a ^ (-1 : ℝ) ≤
            U.K1c ^ 2 * ((N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ)) * a ^ (-1 : ℝ) := h2
        have h3' : U.K1c ^ 2 * ((N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) ≤
            U.K1c ^ 2 * Efac ^ 2 := h3
        exact h2'.trans (by simpa only [mul_assoc] using h3')
      have hL2_0 : 0 ≤ Llog ^ 2 := sq_nonneg _
      have hstep1 : 16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
          a ^ (-1 : ℝ) ≤ U.K1c ^ 2 * Llog ^ 2 * Efac ^ 2 := by
        have := mul_le_mul_of_nonneg_left hNL_A hL2_0
        calc 16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 * a ^ (-1 : ℝ)
            = Llog ^ 2 * (16 * U.Cr ^ 2 * U.CT * ((N : ℝ)⁻¹) ^ 2 * a ^ (-1 : ℝ)) := by ring
          _ ≤ Llog ^ 2 * (U.K1c ^ 2 * Efac ^ 2) := this
          _ = U.K1c ^ 2 * Llog ^ 2 * Efac ^ 2 := by ring
      have hstep2 : U.K1c ^ 2 * Llog ^ 2 * Efac ^ 2 ≤
          U.K1c ^ 2 * Llog ^ 4 * Efac ^ 2 := by
        have hL := mul_le_mul_of_nonneg_left hLlog_sq_le (sq_nonneg U.K1c)
        have hL' : U.K1c ^ 2 * Llog ^ 2 ≤ U.K1c ^ 2 * Llog ^ 4 := hL
        exact mul_le_mul_of_nonneg_right hL' (sq_nonneg Efac)
      have hstep12 : 16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
          a ^ (-1 : ℝ) ≤ U.K1c ^ 2 * Llog ^ 4 * Efac ^ 2 :=
        hstep1.trans hstep2
      have hstr : 16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
          m ^ 2 * a ^ (-1 : ℝ) ≤
          U.K1c ^ 2 * Llog ^ 4 * Efac ^ 2 * m ^ 2 := by
        calc 16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
              m ^ 2 * a ^ (-1 : ℝ)
            = (16 * U.Cr ^ 2 * U.CT * Llog ^ 2 * ((N : ℝ)⁻¹) ^ 2 *
                a ^ (-1 : ℝ)) * m ^ 2 := by ring
          _ ≤ (U.K1c ^ 2 * Llog ^ 4 * Efac ^ 2) * m ^ 2 :=
              mul_le_mul_of_nonneg_right hstep12 (sq_nonneg m)
          _ = U.K1c ^ 2 * Llog ^ 4 * Efac ^ 2 * m ^ 2 := by ring
      have hLL4_le_LL8 : Llog ^ 4 ≤ Llog ^ 8 := by
        calc Llog ^ 4 = Llog ^ 4 * 1 := (mul_one _).symm
          _ ≤ Llog ^ 4 * Llog ^ 4 :=
              mul_le_mul_of_nonneg_left hLlog4_ge1 (pow_nonneg hLlog0 4)
          _ = Llog ^ 8 := by ring
      have hlast : U.K1c ^ 2 * Llog ^ 4 * Efac ^ 2 * m ^ 2 ≤
          (U.K1c * Llog ^ 4 * Efac * m) ^ 2 := by
        have hmono := mul_le_mul_of_nonneg_left hLL4_le_LL8
          (mul_nonneg (sq_nonneg U.K1c) (mul_nonneg (sq_nonneg Efac) (sq_nonneg m)))
        calc U.K1c ^ 2 * Llog ^ 4 * Efac ^ 2 * m ^ 2
            = U.K1c ^ 2 * (Efac ^ 2 * m ^ 2) * Llog ^ 4 := by ring
          _ ≤ U.K1c ^ 2 * (Efac ^ 2 * m ^ 2) * Llog ^ 8 := hmono
          _ = (U.K1c * Llog ^ 4 * Efac * m) ^ 2 := by ring
      exact hstr.trans hlast
    exact hbound1.trans hpre2
  have hF1eq : freeQuadF1 D N s t t' = f1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hF1eq]; exact hf1_meas
  · rw [hF1eq]; simpa only [μs] using hf1_sq_int
  · rw [hF1eq]; simpa only [μs, Llog, m, Efac] using hf1_int_le

end RieszChaos.ProofsB.E4Inc
