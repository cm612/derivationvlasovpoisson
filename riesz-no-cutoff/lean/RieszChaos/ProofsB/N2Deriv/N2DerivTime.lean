module

public import RieszChaos.ProofsB.N2Deriv.N2DerivCont
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# N2: time integration of the phase derivative of the annular kernel
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma continuous_one_sub_div (L : ℝ) : Continuous (fun u : ℝ => (1 - u / L : ℝ)) :=
  continuous_const.sub (continuous_id.div_const L)

lemma fderiv_pos_slice_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : Phase → G} {x v : Pos} (hg : DifferentiableAt ℝ g (x, v)) :
    fderiv ℝ (fun v' : Pos => g (x, v')) v =
      (fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have hslice : HasFDerivAt (fun v' : Pos => ((x, v') : Phase))
      (ContinuousLinearMap.inr ℝ Pos Pos) v := by
    have h := (hasFDerivAt_const (c := x) (x := v)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) v)
    simpa [ContinuousLinearMap.inr] using h
  exact (hg.hasFDerivAt.comp v hslice).fderiv

lemma clamp01_eq_of_mem_Icc' {L u : ℝ} (hL : 0 ≤ L) (hu : u ∈ Set.Icc (0 : ℝ) L) :
    clamp01 L u = u := by
  by_cases h0 : u = 0
  · simp [clamp01, h0]
  · exact clamp01_eq_of_mem_Ioc ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), hu.2⟩

lemma norm_fderiv_centredKernel_phase_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ profileTimeInterval T, ∀ s ∈ Set.Icc 0 T, ∀ z w : Phase,
      ‖fderiv ℝ (fun z' : Phase => centredKernel α f χ B c ν Φ r s z' w) z‖ ≤ C := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := smoothCutoff_exists_deriv_bound hχ
  obtain ⟨M, hM0, hM⟩ := norm_fderiv_rawKernel_phase_le (f := f) hbase hframe
    hχ hB hc hν hcB hα hd0 hdα h2B hCχ0 hCχ
  let Ccrude : ℝ := (4 * (2 + α) + 6 * Cχ) * M * ((c / 2) ^ (-(3 - d))) +
    Cχ * M * ν⁻¹ * ((c / 2) ^ (-(2 - d)))
  have hC0 : 0 ≤ Ccrude := by positivity
  refine ⟨2 * Ccrude, by positivity, ?_⟩
  intro r hr s hs z w
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  have hd := hasFDerivAt_centredKernel_phase (f := f) hbase hframe hχ hB hc hν hcB hα hd0 hdα
    h2B hr hs z w
  rw [hd.fderiv]
  let L : Phase → Phase →L[ℝ] Pos := fun w' =>
    fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w') z
  have hLmeas : AEStronglyMeasurable L (vlasovMeasure f s) :=
    aeStronglyMeasurable_fderiv_rawKernel_row (f := f) hframe hr hsprof hχ hB hc hν hcB z
  have hMr := hM r hr s hs
  have hLint : Integrable L (vlasovMeasure f s) := by
    refine Integrable.of_bound hLmeas Ccrude (Eventually.of_forall fun w' => ?_)
    simpa [L, Ccrude] using hMr z w'
  have hnormint : ‖∫ w' : Phase, L w' ∂(vlasovMeasure f s)‖ ≤ Ccrude := by
    calc ‖∫ w' : Phase, L w' ∂(vlasovMeasure f s)‖
        ≤ ∫ w' : Phase, ‖L w'‖ ∂(vlasovMeasure f s) := norm_integral_le_integral_norm _
      _ ≤ ∫ _w' : Phase, Ccrude ∂(vlasovMeasure f s) :=
          integral_mono hLint.norm (integrable_const _) fun w' => by
            simpa [L, Ccrude] using hMr z w'
      _ = Ccrude := by
          rw [integral_const]
          have h1 : (vlasovMeasure f s).real Set.univ = 1 := by
            rw [measureReal_def]; simp
          rw [h1, one_smul]
  have hraw : ‖fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z‖ ≤ Ccrude := by
    simpa [Ccrude] using hMr z w
  calc ‖fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z -
        ∫ w' : Phase, L w' ∂(vlasovMeasure f s)‖
      ≤ ‖fderiv ℝ (fun z' : Phase => rawKernel α χ B c ν Φ r s z' w) z‖ +
          ‖∫ w' : Phase, L w' ∂(vlasovMeasure f s)‖ := norm_sub_le _ _
    _ ≤ Ccrude + Ccrude := add_le_add hraw hnormint
    _ = 2 * Ccrude := by ring

lemma measurable_fderiv_centredKernel_param {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hα : 0 < α)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) (w : Phase) :
    Measurable (fun p : ℝ × Phase =>
      fderiv ℝ (fun z' : Phase =>
        centredKernel α f χ B c ν Φ (s + clamp01 L p.1) s z' w) p.2) := by
  let fparam : ℝ → Phase → Pos := fun u z' =>
    centredKernel α f χ B c ν Φ (s + clamp01 L u) s z' w
  have hfull := continuous_centredKernel_clamped (f := f) hbase hframe hα hs hL0 hL1
    hχ hB hc hν hcB
  have hmap : Continuous (fun q : ℝ × Phase =>
      ((q.1, (q.2, w)) : ℝ × Phase × Phase)) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  have hcomp := hfull.comp hmap
  have hcont : Continuous (Function.uncurry fparam) := by
    change Continuous ((fun q : ℝ × Phase × Phase =>
      centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) ∘
        fun q : ℝ × Phase => ((q.1, (q.2, w)) : ℝ × Phase × Phase))
    exact hcomp
  exact measurable_fderiv_with_param (𝕜 := ℝ) hcont

lemma measurable_fderiv_centredKernel_u {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hα : 0 < α)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) (z w : Phase) :
    Measurable (fun u : ℝ =>
      fderiv ℝ (fun z' : Phase =>
        centredKernel α f χ B c ν Φ (s + clamp01 L u) s z' w) z) := by
  have hm := measurable_fderiv_centredKernel_param (f := f) hbase hframe hα hs hL0 hL1
    hχ hB hc hν hcB w
  have hmap : Measurable (fun u : ℝ => ((u, z) : ℝ × Phase)) :=
    measurable_id.prodMk measurable_const
  have hcomp := hm.comp hmap
  simpa [Function.comp_def] using hcomp

lemma hasFDerivAt_n2A_phase {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1) (z w : Phase) :
    HasFDerivAt (fun z' : Phase => n2A α f χ B c ν L s Φ z' w)
      (∫ u in (0 : ℝ)..L, (1 - u / L) •
        fderiv ℝ (fun z' : Phase =>
          centredKernel α f χ B c ν Φ (s + u) s z' w) z ∂volume) z := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  obtain ⟨Ccen, hCcen0, hCcen⟩ := norm_fderiv_centredKernel_phase_le (f := f) hbase hframe
    hχ hB hc hν hcB hα hd0 hdα h2B
  let F : Phase → ℝ → Pos := fun z' u =>
    (1 - u / L) • centredKernel α f χ B c ν Φ (s + u) s z' w
  let F' : Phase → ℝ → Phase →L[ℝ] Pos := fun z' u =>
    (1 - u / L) • fderiv ℝ (fun z'' : Phase =>
      centredKernel α f χ B c ν Φ (s + u) s z'' w) z'
  have hcencont : Continuous (fun q : ℝ × Phase × Phase =>
      centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) :=
    continuous_centredKernel_clamped (f := f) hbase hframe hα hs hL0.le hL1 hχ hB hc hν hcB
  have hF_meas : ∀ᶠ z' in 𝓝 z,
      AEStronglyMeasurable (F z') (volume.restrict (Ι (0 : ℝ) L)) := by
    refine Eventually.of_forall fun z' => ?_
    have hcontU : Continuous (fun u : ℝ =>
        (1 - u / L) • centredKernel α f χ B c ν Φ
          (s + clamp01 L u) s z' w) := by
      have hmap : Continuous (fun u : ℝ => ((u, (z', w)) : ℝ × Phase × Phase)) :=
        continuous_id.prodMk continuous_const
      have hcomp := hcencont.comp hmap
      have hsm : Continuous (fun u : ℝ => (1 - u / L) •
          centredKernel α f χ B c ν Φ (s + clamp01 L u) s z' w) := by
        change Continuous (fun u : ℝ => (1 - u / L) •
          ((fun q : ℝ × Phase × Phase =>
            centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) ∘
            fun u : ℝ => ((u, (z', w)) : ℝ × Phase × Phase)) u)
        exact (continuous_one_sub_div L).smul hcomp
      exact hsm
    have hae : ∀ᵐ u ∂(volume.restrict (Ι (0 : ℝ) L)),
        (1 - u / L) • centredKernel α f χ B c ν Φ
          (s + clamp01 L u) s z' w = F z' u := by
      rw [uIoc_of_le hL0.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [clamp01_eq_of_mem_Ioc hu]
    exact hcontU.aestronglyMeasurable.congr hae
  have hF_int : IntervalIntegrable (F z) volume 0 L := by
    have hcont : ContinuousOn (fun u : ℝ => F z u) (uIcc 0 L) := by
      rw [uIcc_of_le hL0.le]
      have hcontU : Continuous (fun u : ℝ =>
          (1 - u / L) • centredKernel α f χ B c ν Φ
            (s + clamp01 L u) s z w) := by
        have hmap : Continuous (fun u : ℝ => ((u, (z, w)) : ℝ × Phase × Phase)) :=
          continuous_id.prodMk continuous_const
        have hcomp := hcencont.comp hmap
        change Continuous (fun u : ℝ => (1 - u / L) •
          ((fun q : ℝ × Phase × Phase =>
            centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) ∘
            fun u : ℝ => ((u, (z, w)) : ℝ × Phase × Phase)) u)
        exact (continuous_one_sub_div L).smul hcomp
      refine ContinuousOn.congr (hcontU.continuousOn (s := Icc 0 L)) ?_
      intro u hu
      change (1 - u / L) • centredKernel α f χ B c ν Φ (s + u) s z w =
        (1 - u / L) • centredKernel α f χ B c ν Φ (s + clamp01 L u) s z w
      rw [clamp01_eq_of_mem_Icc' hL0.le hu]
    exact hcont.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Ι (0 : ℝ) L)) := by
    have hm := measurable_fderiv_centredKernel_u (f := f) hbase hframe hα hs hL0.le hL1
      hχ hB hc hν hcB z w
    have hcontfac : Continuous (fun u : ℝ => (1 - u / L)) :=
      continuous_one_sub_div L
    have hmeas : Measurable (fun u : ℝ => (1 - u / L) •
        fderiv ℝ (fun z' : Phase =>
          centredKernel α f χ B c ν Φ (s + clamp01 L u) s z' w) z) :=
      hcontfac.measurable.smul hm
    have hae : ∀ᵐ u ∂(volume.restrict (Ι (0 : ℝ) L)),
        (1 - u / L) • fderiv ℝ (fun z' : Phase =>
          centredKernel α f χ B c ν Φ (s + clamp01 L u) s z' w) z = F' z u := by
      rw [uIoc_of_le hL0.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [clamp01_eq_of_mem_Ioc hu]
    exact hmeas.aestronglyMeasurable.congr hae
  have hbound : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) L → ∀ z' ∈ (univ : Set Phase),
      ‖F' z' u‖ ≤ Ccen := by
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) L)),
        u ∈ Set.Ioc (0 : ℝ) L := ae_restrict_mem measurableSet_Ioc
    have hae' : ∀ᵐ u ∂volume, u ∈ Set.Ioc (0 : ℝ) L → ∀ z' ∈ (univ : Set Phase),
        ‖F' z' u‖ ≤ Ccen := by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae] with u hu z' _
      have hmem : s + u ∈ profileTimeInterval T :=
        ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
      have hfac : |1 - u / L| ≤ 1 := by
        have h0 : 0 ≤ 1 - u / L := by
          rw [sub_nonneg, div_le_one hL0]; exact hu.2
        have h1 : 1 - u / L ≤ 1 := by
          have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
          linarith
        rw [abs_of_nonneg h0]; exact h1
      have hd := hCcen (s + u) hmem s hs z' w
      calc ‖F' z' u‖ = ‖(1 - u / L) • fderiv ℝ (fun z'' : Phase =>
            centredKernel α f χ B c ν Φ (s + u) s z'' w) z'‖ := rfl
        _ = |1 - u / L| * ‖fderiv ℝ (fun z'' : Phase =>
            centredKernel α f χ B c ν Φ (s + u) s z'' w) z'‖ := norm_smul _ _
        _ ≤ 1 * Ccen := mul_le_mul hfac (by simpa using hd) (norm_nonneg _) zero_le_one
        _ = Ccen := one_mul _
    rw [uIoc_of_le hL0.le]
    exact hae'
  have hint : IntervalIntegrable (fun _ : ℝ => Ccen) volume 0 L :=
    intervalIntegrable_const
  have hdiff : ∀ᵐ u ∂volume, u ∈ Ι (0 : ℝ) L → ∀ z' ∈ (univ : Set Phase),
      HasFDerivAt (F · u) (F' z' u) z' := by
    have hae' : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) L)),
        u ∈ Set.Ioc (0 : ℝ) L := ae_restrict_mem measurableSet_Ioc
    have hres : ∀ᵐ u ∂volume, u ∈ Set.Ioc (0 : ℝ) L → ∀ z' ∈ (univ : Set Phase),
        HasFDerivAt (F · u) (F' z' u) z' := by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hae'] with u hu z' _
      have hmem : s + u ∈ profileTimeInterval T :=
        ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
      have h := hasFDerivAt_centredKernel_phase (f := f) hbase hframe hχ hB hc hν hcB
        hα hd0 hdα h2B hmem hs z' w
      have hfd := h.fderiv
      have hs' := h.const_smul (1 - u / L)
      change HasFDerivAt (fun z'' : Phase => (1 - u / L) •
        centredKernel α f χ B c ν Φ (s + u) s z'' w)
        ((1 - u / L) • fderiv ℝ (fun z'' : Phase =>
          centredKernel α f χ B c ν Φ (s + u) s z'' w) z') z'
      rw [hfd]
      change HasFDerivAt ((1 - u / L) • (fun z'' : Phase =>
        centredKernel α f χ B c ν Φ (s + u) s z'' w))
        ((1 - u / L) • (fderiv ℝ (fun z'' : Phase =>
          rawKernel α χ B c ν Φ (s + u) s z'' w) z' -
          ∫ w' : Phase, fderiv ℝ (fun z'' : Phase =>
            rawKernel α χ B c ν Φ (s + u) s z'' w') z'
            ∂(vlasovMeasure f s))) z'
      exact hs'
    rw [uIoc_of_le hL0.le]
    exact hres
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := F') (x₀ := z) (s := (univ : Set Phase))
    (bound := fun _ : ℝ => Ccen) (μ := volume) (a := 0) (b := L)
    univ_mem hF_meas hF_int hF'_meas hbound hint hdiff
  have hfun : (fun z' : Phase => n2A α f χ B c ν L s Φ z' w) =
      fun z' : Phase => ∫ u in (0 : ℝ)..L, F z' u ∂volume := by
    funext z'; rfl
  rw [hfun]
  exact hmain

end RieszChaos.N2
