module

public import RieszChaos.ProofsB.N2Deriv.N2DerivTime

/-!
# N2: the velocity derivative of `A` as an interval integral
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma measurable_fderiv_centredKernel_vel_u {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hα : 0 < α)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) (z w : Phase) :
    Measurable (fun u : ℝ =>
      fderiv ℝ (fun v : Pos =>
        centredKernel α f χ B c ν Φ (s + clamp01 L u) s (position z, v) w) (velocity z)) := by
  let fparam : ℝ → Pos → Pos := fun u v =>
    centredKernel α f χ B c ν Φ (s + clamp01 L u) s (position z, v) w
  have hfull := continuous_centredKernel_clamped (f := f) hbase hframe hα hs hL0 hL1
    hχ hB hc hν hcB
  have hmap : Continuous (fun q : ℝ × Pos =>
      ((q.1, ((position z, q.2), w)) : ℝ × Phase × Phase)) :=
    continuous_fst.prodMk ((continuous_const.prodMk continuous_snd).prodMk continuous_const)
  have hcomp := hfull.comp hmap
  have hcont : Continuous (Function.uncurry fparam) := by
    change Continuous ((fun q : ℝ × Phase × Phase =>
      centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) ∘
        fun q : ℝ × Pos => ((q.1, ((position z, q.2), w)) : ℝ × Phase × Phase))
    exact hcomp
  have hm := measurable_fderiv_with_param (𝕜 := ℝ) hcont
  have hconst : Measurable (fun _ : ℝ => (velocity z : Pos)) := measurable_const
  have hmap2 : Measurable (fun u : ℝ => ((u, velocity z) : ℝ × Pos)) :=
    measurable_id.prodMk hconst
  have hcomp2 := hm.comp hmap2
  simpa [Function.comp_def, fparam] using hcomp2

lemma measurable_fderiv_centredKernel_vel_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hα : 0 < α)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) (z : Phase) :
    Measurable (fun p : ℝ × Phase =>
      fderiv ℝ (fun v : Pos =>
        centredKernel α f χ B c ν Φ (s + clamp01 L p.1) s (position z, v) p.2)
        (velocity z)) := by
  let fparam : (ℝ × Phase) → Pos → Pos := fun p v =>
    centredKernel α f χ B c ν Φ (s + clamp01 L p.1) s (position z, v) p.2
  have hfull := continuous_centredKernel_clamped (f := f) hbase hframe hα hs hL0 hL1
    hχ hB hc hν hcB
  have hmap : Continuous (fun q : (ℝ × Phase) × Pos =>
      ((q.1.1, ((position z, q.2), q.1.2)) : ℝ × Phase × Phase)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (((continuous_const.prodMk continuous_snd).prodMk (continuous_snd.comp continuous_fst)))
  have hcomp := hfull.comp hmap
  have hcont : Continuous (Function.uncurry fparam) := by
    change Continuous ((fun q : ℝ × Phase × Phase =>
      centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) ∘
        fun q : (ℝ × Phase) × Pos => ((q.1.1, ((position z, q.2), q.1.2)) : ℝ × Phase × Phase))
    exact hcomp
  have hm := measurable_fderiv_with_param (𝕜 := ℝ) hcont
  have hconst : Measurable (fun _ : ℝ × Phase => (velocity z : Pos)) := measurable_const
  have hmap2 : Measurable (fun p : ℝ × Phase => ((p, velocity z) : (ℝ × Phase) × Pos)) :=
    measurable_id.prodMk hconst
  have hcomp2 := hm.comp hmap2
  simpa [Function.comp_def, fparam] using hcomp2

lemma measurable_fderiv_centredKernel_vel_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hα : 0 < α)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c ν : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B) (w : Phase) :
    Measurable (fun p : ℝ × Phase =>
      fderiv ℝ (fun v : Pos =>
        centredKernel α f χ B c ν Φ (s + clamp01 L p.1) s (position p.2, v) w)
        (velocity p.2)) := by
  let fparam : (ℝ × Phase) → Pos → Pos := fun p v =>
    centredKernel α f χ B c ν Φ (s + clamp01 L p.1) s (position p.2, v) w
  have hfull := continuous_centredKernel_clamped (f := f) hbase hframe hα hs hL0 hL1
    hχ hB hc hν hcB
  have hpos : Continuous (fun q : (ℝ × Phase) × Pos => position q.1.2) :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hmap' : Continuous (fun q : (ℝ × Phase) × Pos =>
      ((q.1.1, ((position q.1.2, q.2), w)) : ℝ × Phase × Phase)) :=
    (continuous_fst.comp continuous_fst).prodMk
      (((hpos.prodMk continuous_snd).prodMk continuous_const))
  have hcomp := hfull.comp hmap'
  have hcont : Continuous (Function.uncurry fparam) := by
    change Continuous ((fun q : ℝ × Phase × Phase =>
      centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s q.2.1 q.2.2) ∘
        fun q : (ℝ × Phase) × Pos =>
          ((q.1.1, ((position q.1.2, q.2), w)) : ℝ × Phase × Phase))
    exact hcomp
  have hm := measurable_fderiv_with_param (𝕜 := ℝ) hcont
  have hvel : Measurable (fun p : ℝ × Phase => (velocity p.2 : Pos)) :=
    (continuous_snd.comp continuous_snd).measurable
  have hmap2 : Measurable (fun p : ℝ × Phase => ((p, velocity p.2) : (ℝ × Phase) × Pos)) :=
    measurable_id.prodMk hvel
  have hcomp2 := hm.comp hmap2
  simpa [Function.comp_def, fparam] using hcomp2

noncomputable def partialVA (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (B c ν L s : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (z w : Phase) : Pos →L[ℝ] Pos :=
  fderiv ℝ (fun v : Pos => n2A α f χ B c ν L s Φ (position z, v) w) (velocity z)

lemma intervalIntegral_apply_eq {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E →L[ℝ] Pos} {h : E}
    (hF : Integrable F (volume.restrict (Ioc a b))) :
    (∫ u in a..b, F u ∂volume) h = ∫ u in a..b, F u h ∂volume := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact ContinuousLinearMap.integral_apply hF h

lemma partialVA_eq_interval {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1) (z w : Phase) :
    partialVA α f χ B c ν L s Φ z w =
      ∫ u in (0 : ℝ)..L, (1 - u / L) •
        fderiv ℝ (fun v : Pos =>
          centredKernel α f χ B c ν Φ (s + u) s (position z, v) w) (velocity z) ∂volume := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  obtain ⟨Ccen, hCcen0, hCcen⟩ := norm_fderiv_centredKernel_phase_le (f := f) hbase hframe
    hχ hB hc hν hcB hα hd0 hdα h2B
  have hphase := hasFDerivAt_n2A_phase (f := f) hbase hframe hχ hB hc hν hcB hα hd0 hdα h2B
    hs hL0 hL1 z w
  have hpos : position z = z.1 := rfl
  have hvel : velocity z = z.2 := rfl
  have hpartial : partialVA α f χ B c ν L s Φ z w =
      (fderiv ℝ (fun z' : Phase => n2A α f χ B c ν L s Φ z' w) z).comp
        (ContinuousLinearMap.inr ℝ Pos Pos) := by
    have hslice := fderiv_pos_slice_eq hphase.differentiableAt
    simpa [partialVA, hpos, hvel] using hslice
  let Lfun : ℝ → Phase →L[ℝ] Pos := fun u =>
    fderiv ℝ (fun z' : Phase =>
      centredKernel α f χ B c ν Φ (s + u) s z' w) z
  let Sfun : ℝ → Pos →L[ℝ] Pos := fun u =>
    fderiv ℝ (fun v : Pos =>
      centredKernel α f χ B c ν Φ (s + u) s (position z, v) w) (velocity z)
  haveI hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) := by
    rw [isFiniteMeasure_restrict]; rw [Real.volume_Ioc]; simp
  have hLmeas : AEStronglyMeasurable Lfun (volume.restrict (Ioc (0 : ℝ) L)) := by
    have hm := measurable_fderiv_centredKernel_u (f := f) hbase hframe hα hs hL0.le hL1
      hχ hB hc hν hcB z w
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) L)),
        fderiv ℝ (fun z' : Phase =>
          centredKernel α f χ B c ν Φ (s + clamp01 L u) s z' w) z = Lfun u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [clamp01_eq_of_mem_Ioc hu]
    exact hm.aestronglyMeasurable.congr hae
  have hLbound : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) L)), ‖Lfun u‖ ≤ Ccen := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hmem : s + u ∈ profileTimeInterval T :=
      ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
    exact hCcen (s + u) hmem s hs z w
  have hLint : Integrable Lfun (volume.restrict (Ioc (0 : ℝ) L)) :=
    Integrable.of_bound hLmeas Ccen hLbound
  have hSmeas : AEStronglyMeasurable Sfun (volume.restrict (Ioc (0 : ℝ) L)) := by
    have hm := measurable_fderiv_centredKernel_vel_u (f := f) hbase hframe hα hs hL0.le hL1
      hχ hB hc hν hcB z w
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) L)),
        fderiv ℝ (fun v : Pos => centredKernel α f χ B c ν Φ (s + clamp01 L u) s
          (position z, v) w) (velocity z) = Sfun u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [clamp01_eq_of_mem_Ioc hu]
    exact hm.aestronglyMeasurable.congr hae
  have hSbound : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) L)), ‖Sfun u‖ ≤ Ccen := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hmem : s + u ∈ profileTimeInterval T :=
      ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
    have hd := hCcen (s + u) hmem s hs z w
    have hpos : position z = z.1 := rfl
    have hvel : velocity z = z.2 := rfl
    have hslice' : Sfun u = (fderiv ℝ (fun z' : Phase =>
        centredKernel α f χ B c ν Φ (s + u) s z' w) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos) := by
      have h := fderiv_pos_slice_eq (hasFDerivAt_centredKernel_phase (f := f) hbase hframe hχ
        hB hc hν hcB hα hd0 hdα h2B hmem hs z w).differentiableAt
      simpa [Sfun, Lfun, hpos, hvel] using h
    rw [hslice']
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (by simpa using hd) (norm_nonneg _)).trans ?_
    have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [ContinuousLinearMap.inr]
    nlinarith [hCcen0]
  have hSint : Integrable Sfun (volume.restrict (Ioc (0 : ℝ) L)) :=
    Integrable.of_bound hSmeas Ccen hSbound
  have hscalar : Continuous (fun u : ℝ => (1 - u / L : ℝ)) := continuous_one_sub_div L
  have hLscaled : Integrable (fun u => (1 - u / L) • Lfun u)
      (volume.restrict (Ioc (0 : ℝ) L)) := by
    refine Integrable.of_bound (hscalar.measurable.aestronglyMeasurable.smul hLmeas) Ccen ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hLbound] with u hu hLb
    have hnonneg : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]; exact hu.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hle1 : 1 - u / L ≤ 1 := by
      have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
      linarith
    calc (1 - u / L) * ‖Lfun u‖ ≤ 1 * Ccen :=
          mul_le_mul hle1 hLb (norm_nonneg _) zero_le_one
      _ = Ccen := one_mul _
  have hSscaled : Integrable (fun u => (1 - u / L) • Sfun u)
      (volume.restrict (Ioc (0 : ℝ) L)) := by
    refine Integrable.of_bound (hscalar.measurable.aestronglyMeasurable.smul hSmeas) Ccen ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hSbound] with u hu hSb
    have hnonneg : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]; exact hu.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hle1 : 1 - u / L ≤ 1 := by
      have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
      linarith
    calc (1 - u / L) * ‖Sfun u‖ ≤ 1 * Ccen :=
          mul_le_mul hle1 hSb (norm_nonneg _) zero_le_one
      _ = Ccen := one_mul _
  apply ContinuousLinearMap.ext
  intro h
  rw [hpartial]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hphase.fderiv]
  change (∫ u in (0 : ℝ)..L, (1 - u / L) • Lfun u ∂volume)
      (ContinuousLinearMap.inr ℝ Pos Pos h) =
    (∫ u in (0 : ℝ)..L, (1 - u / L) • Sfun u ∂volume) h
  rw [intervalIntegral_apply_eq hL0.le hLscaled]
  rw [intervalIntegral.integral_of_le hL0.le, intervalIntegral.integral_of_le hL0.le]
  rw [ContinuousLinearMap.integral_apply hSscaled h]
  have hswap : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) L)),
      ((1 - u / L) • Lfun u) (ContinuousLinearMap.inr ℝ Pos Pos h) =
        (1 - u / L) • Sfun u h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hmem : s + u ∈ profileTimeInterval T :=
      ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
    have hpos : position z = z.1 := rfl
    have hvel : velocity z = z.2 := rfl
    have hslice' : Sfun u = (Lfun u).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
      have h := fderiv_pos_slice_eq (hasFDerivAt_centredKernel_phase (f := f) hbase hframe hχ
        hB hc hν hcB hα hd0 hdα h2B hmem hs z w).differentiableAt
      simpa [Sfun, Lfun, hpos, hvel] using h
    rw [hslice']
    simp [Lfun]
  rw [integral_congr_ae hswap]
  rfl

end RieszChaos.N2
