module

public import RieszChaos.ProofsB.N2Deriv.N2DerivPhaseBound

/-!
# N2: row and column `L¹` bounds for `∂_v A`

This file integrates the pointwise majorant bound in the second phase,
using Fubini and `rawMajorant_swap`, and proves genuine integrability of the
operator-valued velocity derivative of `A` in both variables.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Measurability of `∂_v A` as a function of the second phase. -/
lemma measurable_partialVA_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1) (z : Phase) :
    AEStronglyMeasurable (fun w : Phase => partialVA α f χ B c ν L s Φ z w)
      (vlasovMeasure f s) := by
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  let S : ℝ × Phase → (Pos →L[ℝ] Pos) := fun q =>
    (1 - q.1 / L) •
      fderiv ℝ (fun v : Pos =>
        centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s (position z, v) q.2)
        (velocity z)
  have hSmeas : Measurable S := by
    have hd := measurable_fderiv_centredKernel_vel_row (f := f) (Φ := Φ)
      hbase hframe hα hs hL0.le hL1 hχ hB hc hν hcB z
    have hscalar : Measurable (fun q : ℝ × Phase => (1 - q.1 / L : ℝ)) :=
      (continuous_const.sub (continuous_fst.div_const L)).measurable
    exact hscalar.smul hd
  have hSstrong : StronglyMeasurable S := hSmeas.stronglyMeasurable
  have hSswap : StronglyMeasurable (fun q : Phase × ℝ => S (q.2, q.1)) :=
    hSstrong.prod_swap
  have hIntStrong : StronglyMeasurable
      (fun w : Phase => ∫ u : ℝ, S (u, w) ∂Tv) :=
    hSswap.integral_prod_right' (ν := Tv)
  have hEq : (fun w : Phase => partialVA α f χ B c ν L s Φ z w) =
      fun w : Phase => ∫ u : ℝ, S (u, w) ∂Tv := by
    funext w
    have hpartial := partialVA_eq_interval (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdα h2B hs hL0 hL1 z w
    rw [hpartial, intervalIntegral.integral_of_le hL0.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [S, Tv]
    rw [clamp01_eq_of_mem_Ioc hu]
  rw [hEq]
  exact hIntStrong.aestronglyMeasurable

/-- Measurability of `∂_v A` as a function of the first phase. -/
lemma measurable_partialVA_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1) (p : Phase) :
    AEStronglyMeasurable (fun z : Phase => partialVA α f χ B c ν L s Φ z p)
      (vlasovMeasure f s) := by
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  let S : ℝ × Phase → (Pos →L[ℝ] Pos) := fun q =>
    (1 - q.1 / L) •
      fderiv ℝ (fun v : Pos =>
        centredKernel α f χ B c ν Φ (s + clamp01 L q.1) s (position q.2, v) p)
        (velocity q.2)
  have hSmeas : Measurable S := by
    have hd := measurable_fderiv_centredKernel_vel_col (f := f) (Φ := Φ)
      hbase hframe hα hs hL0.le hL1 hχ hB hc hν hcB p
    have hscalar : Measurable (fun q : ℝ × Phase => (1 - q.1 / L : ℝ)) :=
      (continuous_const.sub (continuous_fst.div_const L)).measurable
    exact hscalar.smul hd
  have hSstrong : StronglyMeasurable S := hSmeas.stronglyMeasurable
  have hSswap : StronglyMeasurable (fun q : Phase × ℝ => S (q.2, q.1)) :=
    hSstrong.prod_swap
  have hIntStrong : StronglyMeasurable
      (fun z : Phase => ∫ u : ℝ, S (u, z) ∂Tv) :=
    hSswap.integral_prod_right' (ν := Tv)
  have hEq : (fun z : Phase => partialVA α f χ B c ν L s Φ z p) =
      fun z : Phase => ∫ u : ℝ, S (u, z) ∂Tv := by
    funext z
    have hpartial := partialVA_eq_interval (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdα h2B hs hL0 hL1 z p
    rw [hpartial, intervalIntegral.integral_of_le hL0.le]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [S, Tv]
    rw [clamp01_eq_of_mem_Ioc hu]
  rw [hEq]
  exact hIntStrong.aestronglyMeasurable

/-- The final `L²`-weighted shell-sum constant obtained after integrating the
pointwise bound in time and in the second phase. -/
noncomputable def derivRowPhaseBound (P Q B c d ν L Cv Cbox Bv : ℝ) : ℝ :=
  P * (2 / 3) * derivRowA3 B c d Cv * L ^ 2 +
    Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * L

lemma derivRowPhaseBound_nonneg {P Q B c d ν L Cv Cbox Bv : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hν : 0 ≤ ν) (hL : 0 ≤ L)
    (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox) (hBv : 0 ≤ Bv) :
    0 ≤ derivRowPhaseBound P Q B c d ν L Cv Cbox Bv := by
  unfold derivRowPhaseBound
  have hA3 : 0 ≤ derivRowA3 B c d Cv := derivRowA3_nonneg hB hCv
  have hA2 : 0 ≤ derivRowA2 B c d ν Cbox := derivRowA2_nonneg hB hν hCbox
  have hQv : 0 ≤ Q * Bv * ν⁻¹ := mul_nonneg (mul_nonneg hQ hBv) (inv_nonneg.mpr hν)
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have h1 : 0 ≤ P * (2 / 3) * derivRowA3 B c d Cv * L ^ 2 := by positivity
  have h2 : 0 ≤ Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * L := by
    have := mul_nonneg hQv hA2
    positivity
  linarith

/-- Genuine `L¹` integrability in both phases of `∂_v A`, from measurability
and the uniform pointwise bound. -/
lemma integrable_partialVA_row_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L Bv : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hdα : α ≤ 2 - d)
    (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hBv0 : 0 ≤ Bv)
    {Cv Cbox : ℝ} (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hposlip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
        2 * u * ‖v₁ - v₂‖)
    (hvellip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤
        Bv * ‖v₁ - v₂‖)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3)
    (hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ p : Phase,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
            Cbox * a ^ 3 * b ^ 3)
    (z w : Phase) :
    Integrable (fun w' : Phase => ‖partialVA α f χ B c ν L s Φ z w'‖)
        (vlasovMeasure f s) ∧
      Integrable (fun z' : Phase => ‖partialVA α f χ B c ν L s Φ z' w‖)
        (vlasovMeasure f s) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let S3 : ℝ := ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j
  let SM : ℝ := ∑ j ∈ Finset.range (shellJ B c), shellM B d j
  let A3 : ℝ := derivRowA3 B c d Cv
  let A2 : ℝ := derivRowA2 B c d ν Cbox
  let U : ℝ := derivP α Cχ * L * S3 + derivQ Cχ * Bv * ν⁻¹ * (L / 2) * SM +
    derivP α Cχ * (L ^ 2 / 3) * A3 +
    derivQ Cχ * Bv * ν⁻¹ * (L / 2) * A2
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
  have hSM0 : 0 ≤ SM := Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
  have hA30 : 0 ≤ A3 := derivRowA3_nonneg hB.le hCv
  have hA20 : 0 ≤ A2 := derivRowA2_nonneg hB.le hν.le hCbox
  have hP0 : 0 ≤ derivP α Cχ := by unfold derivP; positivity
  have hQ0 : 0 ≤ derivQ Cχ := by unfold derivQ; positivity
  have hU0 : 0 ≤ U := by
    dsimp only [U]
    have hQv : 0 ≤ derivQ Cχ * Bv * ν⁻¹ :=
      mul_nonneg (mul_nonneg hQ0 hBv0) (inv_nonneg.mpr hν.le)
    have h1 : 0 ≤ derivP α Cχ * L * S3 :=
      mul_nonneg (mul_nonneg hP0 hL0.le) hS30
    have hLhalf : 0 ≤ L / 2 := by positivity
    have hQvL : 0 ≤ derivQ Cχ * Bv * ν⁻¹ * (L / 2) := mul_nonneg hQv hLhalf
    have h2 : 0 ≤ derivQ Cχ * Bv * ν⁻¹ * (L / 2) * SM := mul_nonneg hQvL hSM0
    have h3 : 0 ≤ derivP α Cχ * (L ^ 2 / 3) * A3 :=
      mul_nonneg (mul_nonneg hP0 (by positivity)) hA30
    have h4 : 0 ≤ derivQ Cχ * Bv * ν⁻¹ * (L / 2) * A2 := by positivity
    linarith
  have hbound : ∀ z' w' : Phase,
      ‖partialVA α f χ B c ν L s Φ z' w'‖ ≤ U := by
    intro z' w'
    have h := norm_partialVA_le_uniformBound (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv hCbox
      hs hL0 hL1 hposlip hvellip hvisit3 hvisitbox z' w'
    simpa [U, S3, SM, A3, A2] using h
  constructor
  · have hmeas : AEStronglyMeasurable
        (fun w' : Phase => ‖partialVA α f χ B c ν L s Φ z w'‖)
        (vlasovMeasure f s) :=
      (measurable_partialVA_row (f := f) (Φ := Φ) hbase hframe hχ
        hB hc hν hcB hα hd0 hdα h2B hs hL0 hL1 z).norm
    refine Integrable.of_bound hmeas U ?_
    filter_upwards with w'
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound z w'
  · have hmeas : AEStronglyMeasurable
        (fun z' : Phase => ‖partialVA α f χ B c ν L s Φ z' w‖)
        (vlasovMeasure f s) :=
      (measurable_partialVA_col (f := f) (Φ := Φ) hbase hframe hχ
        hB hc hν hcB hα hd0 hdα h2B hs hL0 hL1 w).norm
    refine Integrable.of_bound hmeas U ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hbound z' w

/-- Product-measure integrability of the time-weighted raw majorant in
`(time, second phase)`, with fixed first phase. -/
lemma integrable_rawMajorant_time_prod_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ)
    {P Q B c d ν Bv s L : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hB : 0 < B) (hν : 0 < ν) (hBv0 : 0 ≤ Bv)
    (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1) (z : Phase) :
    Integrable (fun q : ℝ × Phase =>
      (1 - q.1 / L) * rawMajorant P Q B c d ν Bv s Φ q.1 z q.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) L)).prod (vlasovMeasure f s)) := by
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  let S3 : ℝ := ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j
  let SM : ℝ := ∑ j ∈ Finset.range (shellJ B c), shellM B d j
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
  have hSM0 : 0 ≤ SM := Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
  let Cmax : ℝ := P * 2 * S3 + Q * Bv * ν⁻¹ * SM
  have hCmax0 : 0 ≤ Cmax := by
    dsimp only [Cmax]
    have hQv : 0 ≤ Q * Bv * ν⁻¹ :=
      mul_nonneg (mul_nonneg hQ hBv0) (inv_nonneg.mpr hν.le)
    positivity
  have hjoint : Measurable (fun q : ℝ × Phase =>
      rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2) :=
    measurable_rawMajorantClamped_row (f := f) hframe hs hL0.le hL1 z P Q B c d ν Bv
  have hscalar : Measurable (fun q : ℝ × Phase => (1 - q.1 / L : ℝ)) :=
    (continuous_const.sub (continuous_fst.div_const L)).measurable
  have hclamp_meas : Measurable (fun q : ℝ × Phase =>
      (1 - q.1 / L) * rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2) :=
    hscalar.mul hjoint
  have hae_mem : ∀ᵐ q ∂(Tv.prod μ), q.1 ∈ Set.Ioc (0 : ℝ) L := by
    have hset : MeasurableSet {q : ℝ × Phase | q.1 ∈ Set.Ioc (0 : ℝ) L} :=
      measurable_fst measurableSet_Ioc
    rw [show Tv.prod μ = (volume.restrict (Set.Ioc (0 : ℝ) L)).prod μ from rfl]
    rw [MeasureTheory.Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Eventually.of_forall fun w => hu
  have hae_eq : (fun q : ℝ × Phase =>
      (1 - q.1 / L) * rawMajorant P Q B c d ν Bv s Φ q.1 z q.2) =ᵐ[Tv.prod μ]
      fun q => (1 - q.1 / L) *
        rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2 := by
    filter_upwards [hae_mem] with q hq
    rw [rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
      (d := d) (ν := ν) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := z) (w := q.2) hq]
  have hclamp_int : Integrable (fun q : ℝ × Phase =>
      (1 - q.1 / L) * rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2)
      (Tv.prod μ) := by
    refine Integrable.of_bound hclamp_meas.aestronglyMeasurable Cmax ?_
    filter_upwards [hae_mem] with q hq
    have hM0 : 0 ≤ rawMajorant P Q B c d ν Bv s Φ q.1 z q.2 := by
      unfold rawMajorant
      exact rawMajorant'_nonneg hP hQ hB hν (by linarith [hq.1]) hBv0 _ _
    have hMle : rawMajorant P Q B c d ν Bv s Φ q.1 z q.2 ≤ Cmax :=
      rawMajorant_le_const (P := P) (Q := Q) (B := B) (c := c) (d := d)
        (ν := ν) (Bv := Bv) (s := s) hB hν hP hQ hBv0 hq.1.le
        (by linarith [hq.2, hL1]) z q.2
    have hclamp_eq : rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2 =
        rawMajorant P Q B c d ν Bv s Φ q.1 z q.2 :=
      rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
        (d := d) (ν := ν) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := z)
        (w := q.2) hq
    have hw0 : 0 ≤ 1 - q.1 / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hq.2
    have hw1 : 1 - q.1 / L ≤ 1 := by
      have : 0 ≤ q.1 / L := div_nonneg hq.1.le hL0.le
      linarith
    rw [hclamp_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hM0]
    calc (1 - q.1 / L) * rawMajorant P Q B c d ν Bv s Φ q.1 z q.2
        ≤ 1 * Cmax := mul_le_mul hw1 hMle hM0 zero_le_one
      _ = Cmax := one_mul _
  exact hclamp_int.congr hae_eq.symm

/-- Evaluation of the weighted time integral of the phase-bound polynomial. -/
lemma integral_one_sub_div_derivRowKb {P Q B c d ν L Cv Cbox Bv : ℝ}
    (hL0 : 0 < L) :
    ∫ u : ℝ, (1 - u / L) *
        (P * (2 * u) * derivRowA3 B c d Cv +
          Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox)
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) =
      P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
        Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  let A3 := derivRowA3 B c d Cv
  let A2 := derivRowA2 B c d ν Cbox
  have hwgt_cont : Continuous (fun u : ℝ => (1 - u / L : ℝ)) :=
    continuous_one_sub_div L
  have hwgt_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ 1 - u / L := by
    intro u hu
    rw [sub_nonneg, div_le_one hL0]
    exact hu.2
  have hwgt_le1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 1 - u / L ≤ 1 := by
    intro u hu
    have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
    linarith
  have hInt_wu : Integrable (fun u : ℝ => (1 - u / L) * u) Tv := by
    refine Integrable.of_bound
      ((hwgt_cont.measurable).mul continuous_id.measurable).aestronglyMeasurable L ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwgt_nonneg u hu),
      abs_of_nonneg hu.1.le]
    calc (1 - u / L) * u ≤ 1 * L :=
        mul_le_mul (hwgt_le1 u hu) hu.2 hu.1.le zero_le_one
      _ = L := one_mul _
  have hInt_w : Integrable (fun u : ℝ => (1 - u / L)) Tv := by
    refine Integrable.of_bound hwgt_cont.measurable.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (hwgt_nonneg u hu)]
    exact hwgt_le1 u hu
  have hfun : (fun u : ℝ => (1 - u / L) *
      (P * (2 * u) * derivRowA3 B c d Cv +
        Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox)) =
      fun u => (P * (2 * A3)) * ((1 - u / L) * u) +
        (Q * Bv * ν⁻¹ * A2) * (1 - u / L) := by
    funext u
    dsimp only [A3, A2]
    ring
  rw [hfun]
  rw [integral_add (hInt_wu.const_mul _) (hInt_w.const_mul _)]
  rw [integral_const_mul, integral_const_mul,
    integral_one_sub_div_mul hL0, integral_one_sub_div hL0]
  dsimp only [A3, A2]
  ring


end RieszChaos.N2
