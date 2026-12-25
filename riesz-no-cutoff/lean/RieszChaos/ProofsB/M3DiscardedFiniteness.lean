module

public import RieszChaos.ProofsB.M3DiscardedAssembly

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 790000

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma real_integral_abs_le_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {C : ℝ} (hm : Measurable g) (hC0 : 0 ≤ C)
    (hlin : ∫⁻ x, ENNReal.ofReal |g x| ∂μ ≤ ENNReal.ofReal C) :
    ∫ x, |g x| ∂μ ≤ C := by
  have hint := integrable_of_lintegral_ofReal_le hm hC0 hlin
  have hof : ENNReal.ofReal (∫ x, |g x| ∂μ) =
      ∫⁻ x, ENNReal.ofReal |g x| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hint.abs
      (Filter.Eventually.of_forall fun x => abs_nonneg _)
  rw [← hof] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hlin

/-- Column integrability and an explicit real `L¹` bound for `Qdisc`. -/
lemma exactCoulomb_Qdisc_col_integrable_and_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {Cρ Bψ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (v : Phase) :
    Integrable (fun w : Phase =>
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w v) (vlasovMeasure f s) ∧
      (∫ w : Phase, |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w v|
          ∂(vlasovMeasure f s)) ≤
        2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N))) := by
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hlin := lintegral_linearisedKernel_full_cutoff_diff_col_le hf hT0 D.frame hχ
    hs ha hCρ0 hρb hBψ0 hψb hρint v
  have hmeas : Measurable (fun w : Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w v) := by
    have h1 := measurable_linearisedKernel_soft hf hs
    have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
    have hsub : Measurable (fun p : Phase × Phase =>
        linearisedKernel 2 f s p.1 p.2 -
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
      h1.sub h2
    simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
      hsub.comp (measurable_id.prodMk measurable_const)
  have hC0 : 0 ≤ 2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N))) :=
    mul_nonneg (by norm_num) (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))
  have hint := integrable_of_lintegral_ofReal_le hmeas hC0 hlin
  exact ⟨hint, real_integral_abs_le_of_lintegral hmeas hC0 hlin⟩

/-- **Unconditional finiteness of the discarded quadratic terminal supremum.**
The bound is coarse (`O(N a/d)`), not the desired decaying rate; it proves that
the terminal supremum is genuinely `L¹(G_s)`-integrable. -/
theorem exactCoulomb_discQuadraticInnerSup_lintegral_lt_top {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    (∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
      ∂(productLaw f s N)) < ⊤ := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hsT0 x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hsT0 z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hsT0
  let CQ : ℝ := 2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))
  have hCQ0 : 0 ≤ CQ := by
    dsimp [CQ]
    exact mul_nonneg (by norm_num)
      (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))
  let Cker : ℝ := 2 * ((Cp / softCutoffScale σ N) * CQ)
  have hCker0 : 0 ≤ Cker := by
    dsimp [Cker]
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hCp0 hd.le) hCQ0)
  -- coarse kernel bound at any terminal time `t`
  have hKbound_t : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      |exactCoulombBackwardDiscardedQuadraticKernel D N s t z z'| ≤ Cker := by
    intro t ht z z'
    have hcol_z' := exactCoulomb_Qdisc_col_integrable_and_bound D hN hsT0 hCρ0 hρs
      hBψ0 hψs hρint z'
    have hcol_z := exactCoulomb_Qdisc_col_integrable_and_bound D hN hsT0 hCρ0 hρs
      hBψ0 hψs hρint z
    have hcomp1 : |kernelComposition (vlasovMeasure f s)
        (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
        (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) z z'| ≤
        (Cp / softCutoffScale σ N) * CQ := by
      unfold kernelComposition
      have hbnd : ∀ w : Phase,
          |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
            exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'| ≤
          (Cp / softCutoffScale σ N) *
            |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'| := by
        intro w
        rw [abs_mul]
        have hP := hCp N hN s hsT0 t ht (D.Φ 0 s z) (D.Φ 0 s w)
        have hP' : |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)| ≤
            Cp / softCutoffScale σ N := by simpa [div_eq_mul_inv] using hP
        exact mul_le_mul_of_nonneg_right hP' (abs_nonneg _)
      have hQabs : Integrable (fun w : Phase =>
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|)
          (vlasovMeasure f s) := hcol_z'.1.abs
      have hmaj : Integrable (fun w : Phase =>
          (Cp / softCutoffScale σ N) *
            |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|)
          (vlasovMeasure f s) := hQabs.const_mul _
      have hPmeas : Measurable (fun w : Phase =>
          D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)) := by
        have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
          measurable_Pkernel_operator D.ops N hsT0 ht
        have hΦm : Measurable (fun w : Phase => D.Φ 0 s w) :=
          (D.frame.pushes_measure_backward s hsT0).measurable
        have hpairm : Measurable (fun w : Phase => (D.Φ 0 s z, D.Φ 0 s w)) :=
          (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z).prodMk
            (hΦm.comp measurable_id)
        exact hPpair.comp hpairm
      have hQmeas : Measurable (fun w : Phase =>
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z') := by
        have h1 := measurable_linearisedKernel_soft hf hsT0
        have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hsT0 ha.le
        have hsub : Measurable (fun p : Phase × Phase =>
            linearisedKernel 2 f s p.1 p.2 -
              regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
          h1.sub h2
        simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
          hsub.comp (measurable_id.prodMk measurable_const)
      have hprodmeas : Measurable (fun w : Phase =>
          |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
            exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|) :=
        continuous_abs.measurable.comp (hPmeas.mul hQmeas)
      have hprodInt : Integrable (fun w : Phase =>
          |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
            exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|)
          (vlasovMeasure f s) := by
        refine hmaj.mono' hprodmeas.aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hbnd w
      have hstep := abs_integral_le_integral_abs (μ := vlasovMeasure f s)
        (f := fun w : Phase =>
          D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
            exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z')
      refine hstep.trans ?_
      calc (∫ w : Phase, |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
            exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|
            ∂(vlasovMeasure f s))
          ≤ ∫ w : Phase, (Cp / softCutoffScale σ N) *
              |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|
              ∂(vlasovMeasure f s) := integral_mono hprodInt hmaj hbnd
        _ = (Cp / softCutoffScale σ N) *
              ∫ w : Phase, |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|
                ∂(vlasovMeasure f s) := integral_const_mul _ _
        _ ≤ (Cp / softCutoffScale σ N) * CQ := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCp0 hd.le)
            simpa [CQ] using hcol_z'.2
    have hcomp2 : |kernelComposition (vlasovMeasure f s)
        (transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
        (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w')) z z'| ≤
        (Cp / softCutoffScale σ N) * CQ := by
      unfold kernelComposition transposedKernel
      have hbnd : ∀ w : Phase,
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
            D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')| ≤
          (Cp / softCutoffScale σ N) *
            |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z| := by
        intro w
        rw [abs_mul]
        rw [mul_comm (|exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z|)]
        have hP := hCp N hN s hsT0 t ht (D.Φ 0 s w) (D.Φ 0 s z')
        have hP' : |D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')| ≤
            Cp / softCutoffScale σ N := by simpa [div_eq_mul_inv] using hP
        exact mul_le_mul_of_nonneg_right hP' (abs_nonneg (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z))
      have hQabs : Integrable (fun w : Phase =>
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z|)
          (vlasovMeasure f s) := hcol_z.1.abs
      have hmaj : Integrable (fun w : Phase =>
          (Cp / softCutoffScale σ N) *
            |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z|)
          (vlasovMeasure f s) := hQabs.const_mul _
      have hPmeas : Measurable (fun w : Phase =>
          D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')) := by
        have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
          measurable_Pkernel_operator D.ops N hsT0 ht
        have hΦm : Measurable (fun w : Phase => D.Φ 0 s w) :=
          (D.frame.pushes_measure_backward s hsT0).measurable
        have hpairm : Measurable (fun w : Phase => (D.Φ 0 s w, D.Φ 0 s z')) :=
          (hΦm.comp measurable_id).prodMk
            (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z')
        exact hPpair.comp hpairm
      have hQmeas : Measurable (fun w : Phase =>
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z) := by
        have h1 := measurable_linearisedKernel_soft hf hsT0
        have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hsT0 ha.le
        have hsub : Measurable (fun p : Phase × Phase =>
            linearisedKernel 2 f s p.1 p.2 -
              regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
          h1.sub h2
        simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
          hsub.comp (measurable_id.prodMk measurable_const)
      have hprodmeas : Measurable (fun w : Phase =>
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
            D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')|) :=
        continuous_abs.measurable.comp (hQmeas.mul hPmeas)
      have hprodInt : Integrable (fun w : Phase =>
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
            D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')|)
          (vlasovMeasure f s) := by
        refine hmaj.mono' hprodmeas.aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hbnd w
      have hstep := abs_integral_le_integral_abs (μ := vlasovMeasure f s)
        (f := fun w : Phase =>
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
            D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z'))
      refine hstep.trans ?_
      calc (∫ w : Phase, |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
            D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')|
            ∂(vlasovMeasure f s))
          ≤ ∫ w : Phase, (Cp / softCutoffScale σ N) *
              |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z|
              ∂(vlasovMeasure f s) := integral_mono hprodInt hmaj hbnd
        _ = (Cp / softCutoffScale σ N) *
              ∫ w : Phase, |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z|
                ∂(vlasovMeasure f s) := integral_const_mul _ _
        _ ≤ (Cp / softCutoffScale σ N) * CQ := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hCp0 hd.le)
            simpa [CQ] using hcol_z.2
    unfold exactCoulombBackwardDiscardedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
    refine (abs_add_le _ _).trans ?_
    calc |kernelComposition (vlasovMeasure f s)
          (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
          (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) z z'| +
        |kernelComposition (vlasovMeasure f s)
          (transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
          (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w')) z z'|
        ≤ (Cp / softCutoffScale σ N) * CQ + (Cp / softCutoffScale σ N) * CQ :=
          add_le_add hcomp1 hcomp2
      _ = Cker := by dsimp [Cker]; ring
  -- pair average bound
  have havg_t : ∀ t ∈ softTimeInterval T0, ∀ Z : Config N,
      |exactCoulombDiscQuadraticTerm D N s t Z| ≤ (N : ℝ) * Cker := by
    intro t ht Z
    unfold exactCoulombDiscQuadraticTerm pairKernelAverage
    have hsum : |∑ i : Fin N, ∑ j : Fin N,
          if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0| ≤
        (N : ℝ) * (N : ℝ) * Cker := by
      calc |∑ i : Fin N, ∑ j : Fin N,
            if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0|
          ≤ ∑ i : Fin N, |∑ j : Fin N,
              if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N,
              |if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0| := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, Cker := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            by_cases hij : i < j
            · simp only [hij, ite_true]
              exact hKbound_t t ht (Z i) (Z j)
            · simp only [hij, ite_false, abs_zero]
              exact hCker0
        _ = (N : ℝ) * (N : ℝ) * Cker := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have hNin : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hNinpos : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNin.le
    have hmul := mul_le_mul_of_nonneg_left hsum hNinpos
    rw [show (N : ℝ)⁻¹ * ((N : ℝ) * (N : ℝ) * Cker) = (N : ℝ) * Cker by
      field_simp [hNin.ne']] at hmul
    calc |(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0|
        = (N : ℝ)⁻¹ * |∑ i : Fin N, ∑ j : Fin N,
          if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0| := by
          rw [abs_mul, abs_of_nonneg hNinpos]
      _ ≤ (N : ℝ) * Cker := hmul
  -- terminal supremum and its integral
  have hsup : ∀ Z : Config N,
      exactCoulombDiscQuadraticInnerSup D T N s Z ≤ ENNReal.ofReal ((N : ℝ) * Cker) := by
    intro Z
    refine sSup_le ?_
    rintro y ⟨t, rfl⟩
    have htT0 : t.1 ∈ softTimeInterval T0 :=
      ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT⟩
    refine ENNReal.ofReal_le_ofReal ?_
    exact havg_t t.1 htT0 Z
  haveI hprobOne : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
    have h' : IsProbabilityMeasure (oneParticleMeasure (f s)) := by
      change IsProbabilityMeasure (vlasovMeasure f s)
      exact hprobOne
    exact isProbabilityMeasure_productLaw h'
  calc (∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
        ∂(productLaw f s N))
      ≤ ∫⁻ _Z : Config N, ENNReal.ofReal ((N : ℝ) * Cker)
          ∂(productLaw f s N) := lintegral_mono hsup
    _ = ENNReal.ofReal ((N : ℝ) * Cker) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Unconditional `L¹(G_s)` bound for the pairing terminal supremum. -/
lemma exactCoulomb_discPairingInnerSup_lintegral_le {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ Cpair : ℝ, 0 ≤ Cpair ∧
      (∫⁻ Z : Config N, exactCoulombDiscPairingInnerSup D T N s Z
        ∂(productLaw f s N)) ≤
        ENNReal.ofReal (Cpair * exactTruncationScale N / softCutoffScale σ N) := by
  obtain ⟨Cpair, hCpair0, hPairB⟩ := exactCoulomb_discPairing_bound D
  refine ⟨Cpair, hCpair0, ?_⟩
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hNpos : 0 < N := by omega
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hconst0 : 0 ≤ Cpair * exactTruncationScale N / softCutoffScale σ N := by
    have ha0 : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
    positivity
  haveI hprobOne : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
    have h' : IsProbabilityMeasure (oneParticleMeasure (f s)) := by
      change IsProbabilityMeasure (vlasovMeasure f s)
      exact hprobOne
    exact isProbabilityMeasure_productLaw h'
  have hsup : ∀ Z : Config N,
      exactCoulombDiscPairingInnerSup D T N s Z ≤
        ENNReal.ofReal (Cpair * exactTruncationScale N / softCutoffScale σ N) :=
    fun Z => pairingInnerSup_le D hT hN hCpair0
      (fun s' hs' t' ht' => hPairB N hN s' hs' t' ht') hs Z
  calc (∫⁻ Z : Config N, exactCoulombDiscPairingInnerSup D T N s Z
        ∂(productLaw f s N))
      ≤ ∫⁻ _Z : Config N,
          ENNReal.ofReal (Cpair * exactTruncationScale N / softCutoffScale σ N)
          ∂(productLaw f s N) := lintegral_mono hsup
    _ = ENNReal.ofReal (Cpair * exactTruncationScale N / softCutoffScale σ N) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Separate eventual bounds for transport and quadratic parts imply the
combined residual estimate once both terminal suprema are measurable. -/
lemma nonPairingBound_of_separate {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (hTr : ExactCoulombDiscTransportBound D T)
    (hQu : ExactCoulombDiscQuadraticBound D T)
    (hTm : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun Z : Config N => exactCoulombDiscTransportInnerSup D T N s Z))
    (hQm : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun Z : Config N => exactCoulombDiscQuadraticInnerSup D T N s Z)) :
    ExactCoulombDiscNonPairingBound D T := by
  obtain ⟨Ctr, ktr, hCtr0, hTrB⟩ := hTr
  obtain ⟨Cqu, kqu, hCqu0, hQuB⟩ := hQu
  let K : ℕ := max ktr kqu
  refine ⟨Ctr + Cqu, K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hTrB, hQuB, hTm, hQm] with N hN1 htr hqu htm hqm
  intro s hs
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  haveI hprobOne : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  haveI hprob : IsProbabilityMeasure (productLaw f s N) := by
    have h' : IsProbabilityMeasure (oneParticleMeasure (f s)) := by
      change IsProbabilityMeasure (vlasovMeasure f s)
      exact hprobOne
    exact isProbabilityMeasure_productLaw h'
  have hsplit : (∫⁻ Z : Config N,
        (exactCoulombDiscTransportInnerSup D T N s Z +
          exactCoulombDiscQuadraticInnerSup D T N s Z) ∂(productLaw f s N)) =
      (∫⁻ Z : Config N, exactCoulombDiscTransportInnerSup D T N s Z
          ∂(productLaw f s N)) +
        (∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
          ∂(productLaw f s N)) := by
    rw [lintegral_add_left (htm s hs)]
  rw [hsplit]
  have hmonoTr : exactCoulombDiscardFactorLog σ N ktr ≤
      exactCoulombDiscardFactorLog σ N K := by
    apply discardFactorLog_mono hN1
    dsimp [K]
    exact le_max_left _ _
  have hmonoQu : exactCoulombDiscardFactorLog σ N kqu ≤
      exactCoulombDiscardFactorLog σ N K := by
    apply discardFactorLog_mono hN1
    dsimp [K]
    exact le_max_right _ _
  have htr' := htr s hs
  have hqu' := hqu s hs
  have htr'' : (∫⁻ Z : Config N, exactCoulombDiscTransportInnerSup D T N s Z
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal (Ctr * exactCoulombDiscardFactorLog σ N K) := by
    refine htr'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hmonoTr hCtr0
  have hqu'' : (∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal (Cqu * exactCoulombDiscardFactorLog σ N K) := by
    refine hqu'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hmonoQu hCqu0
  refine (add_le_add htr'' hqu'').trans_eq ?_
  rw [← ENNReal.ofReal_add]
  · congr 1; ring
  · exact mul_nonneg hCtr0 (exactCoulombDiscardFactorLog_nonneg (σ := σ) N K)
  · exact mul_nonneg hCqu0 (exactCoulombDiscardFactorLog_nonneg (σ := σ) N K)

lemma exactCoulomb_discPairingInnerSup_measurable {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) (N : ℕ) (s : ℝ) :
    Measurable (fun Z : Config N => exactCoulombDiscPairingInnerSup D T N s Z) := by
  unfold exactCoulombDiscPairingInnerSup
  exact measurable_const

/-- The discarded difference kernel `Qdisc = T_s - T_s^a` is separately
centred with respect to `f_s dz`.  The full linearised kernel is centred by
`soft_linearisedKernel_separatelyCentred`; the regularised kernel by
`ecm1_regularisedLinearisedKernel_separatelyCentred`. -/
lemma exactCoulomb_Qdisc_separatelyCentred {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    IsSeparatelyCentredKernel (vlasovMeasure f s)
      (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hΦf : SoftVlasovFrameFields T0 f D.Φ := m3_frameFields D.frame
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hs
  have hfull := soft_linearisedKernel_separatelyCentred hf hT0 hΦf hs
  have hreg := ecm1_regularisedLinearisedKernel_separatelyCentred
    hf hΦf hT0 hχ ha hs
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  -- integrability of the full and regularised kernels in the first variable
  have hlin_col : ∀ v : Phase, Integrable (fun u : Phase =>
      linearisedKernel 2 f s u v) (vlasovMeasure f s) := by
    intro v
    have hQ := (exactCoulomb_Qdisc_col_integrable_and_bound D hN hs hCρ0 hρs
      hBψ0 hψs hρint v).1
    have hreg_int : Integrable (fun u : Phase =>
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v)
        (vlasovMeasure f s) := by
      have hmeas : Measurable (fun u : Phase =>
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v) := by
        have h := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
        simpa [Function.comp_def] using h.comp (measurable_id.prodMk measurable_const)
      have hbd : ∀ u : Phase,
          ‖regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v‖ ≤
            Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) := by
        intro u
        rw [Real.norm_eq_abs]
        exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha
          hCρ0 hρs hBψ0 hψs hρint u v
      have hC0 : 0 ≤ Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) := by
        have ha2 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
          Real.rpow_nonneg (exactTruncationScale_nonneg N) _
        positivity
      exact Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)
    have hsum := hQ.add hreg_int
    refine hsum.congr (Filter.Eventually.of_forall fun u => ?_)
    dsimp [exactCoulombBackwardQDiscarded]
    ring
  have hlin_row : ∀ u : Phase, Integrable (fun v : Phase =>
      linearisedKernel 2 f s u v) (vlasovMeasure f s) := by
    intro u
    -- use the full-vs-regularised column bound after swapping the variables?
    -- Simpler: use `soft_full_force_mean_integrable` and `innerSL`.
    have hforce := soft_full_force_mean_integrable hf hs (position u)
    have hinner := (innerSL ℝ (velocityScore f s u)).integrable_comp hforce
    refine hinner.congr (Filter.Eventually.of_forall fun v => ?_)
    rfl
  have hreg_row : ∀ u : Phase, Integrable (fun v : Phase =>
      regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v)
      (vlasovMeasure f s) := by
    intro u
    have hmeas : Measurable (fun v : Phase =>
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v) := by
      have h := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
      simpa [Function.comp_def] using h.comp (measurable_const.prodMk measurable_id)
    have hbd : ∀ v : Phase,
        ‖regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v‖ ≤
          Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) := by
      intro v
      rw [Real.norm_eq_abs]
      exact abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha
        hCρ0 hρs hBψ0 hψs hρint u v
    have hC0 : 0 ≤ Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) := by
      have ha2 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
        Real.rpow_nonneg (exactTruncationScale_nonneg N) _
      positivity
    exact Integrable.of_bound hmeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hbd)
  constructor
  · intro u
    have h1 : (∫ v : Phase, linearisedKernel 2 f s u v ∂(vlasovMeasure f s)) = 0 :=
      hfull.1 u
    have h2 : (∫ v : Phase,
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v
        ∂(vlasovMeasure f s)) = 0 := hreg.1 u
    have hsub := integral_sub (hlin_row u) (hreg_row u)
    have hfun : (fun v : Phase =>
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s u v) =
        fun v => linearisedKernel 2 f s u v -
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v := rfl
    rw [hfun, hsub, h1, h2, sub_self]
  · intro v
    have h1 : (∫ u : Phase, linearisedKernel 2 f s u v ∂(vlasovMeasure f s)) = 0 :=
      hfull.2 v
    have h2 : (∫ u : Phase,
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v
        ∂(vlasovMeasure f s)) = 0 := hreg.2 v
    have hQcol := (exactCoulomb_Qdisc_col_integrable_and_bound D hN hs hCρ0 hρs
      hBψ0 hψs hρint v).1
    have hreg_col : Integrable (fun u : Phase =>
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v)
        (vlasovMeasure f s) := by
      have hsum := (hlin_col v).sub hQcol
      refine hsum.congr (Filter.Eventually.of_forall fun u => ?_)
      dsimp [exactCoulombBackwardQDiscarded]
      ring
    have hsub := integral_sub (hlin_col v) hreg_col
    have hfun : (fun u : Phase =>
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s u v) =
        fun u => linearisedKernel 2 f s u v -
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u v := rfl
    rw [hfun, hsub, h1, h2, sub_self]

end RieszChaos.ProofsB
