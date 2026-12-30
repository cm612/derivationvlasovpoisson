module

public import RieszChaos.ProofsB.N2Deriv.N2DerivRowLemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# N2: pointwise integrated majorant bound for the velocity derivative of `A`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- `∫_0^L (1 - u/L) u du = L^2/6`. -/
lemma integral_one_sub_div_mul {L : ℝ} (hL : 0 < L) :
    (∫ u : ℝ, (1 - u / L) * u ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) =
      L ^ 2 / 6 := by
  rw [show (∫ u : ℝ, (1 - u / L) * u ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) =
      ∫ u in (0 : ℝ)..L, (1 - u / L) * u ∂volume from
    (intervalIntegral.integral_of_le hL.le).symm]
  have hfun : (fun u : ℝ => (1 - u / L) * u) = fun u => u - L⁻¹ * u ^ 2 := by
    funext u
    field_simp [hL.ne']
  rw [hfun]
  have hi1 : IntervalIntegrable (fun u : ℝ => u) volume (0 : ℝ) L :=
    intervalIntegral.intervalIntegrable_id
  have hi2 : IntervalIntegrable (fun u : ℝ => L⁻¹ * u ^ 2) volume (0 : ℝ) L := by
    have h := intervalIntegral.intervalIntegrable_pow (μ := volume) (a := (0 : ℝ)) (b := L) (n := 2)
    exact h.const_mul L⁻¹
  rw [intervalIntegral.integral_sub hi1 hi2]
  rw [integral_id, intervalIntegral.integral_const_mul, integral_pow]
  field_simp [hL.ne']
  try ring

/-- `∫_0^L (1 - u/L) du = L/2`. -/
lemma integral_one_sub_div {L : ℝ} (hL : 0 < L) :
    (∫ u : ℝ, (1 - u / L) ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) = L / 2 := by
  rw [show (∫ u : ℝ, (1 - u / L) ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) =
      ∫ u in (0 : ℝ)..L, (1 - u / L) ∂volume from
    (intervalIntegral.integral_of_le hL.le).symm]
  have hfun : (fun u : ℝ => 1 - u / L) = fun u => (1 : ℝ) - L⁻¹ * u := by
    funext u
    field_simp [hL.ne']
  rw [hfun]
  have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (0 : ℝ) L :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun u : ℝ => L⁻¹ * u) volume (0 : ℝ) L :=
    intervalIntegral.intervalIntegrable_id.const_mul L⁻¹
  rw [intervalIntegral.integral_sub hi1 hi2]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  field_simp [hL.ne']
  try ring

lemma rawMajorant_le_const {P Q B c d ν Bv s : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hB : 0 < B) (hν : 0 < ν)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hBv : 0 ≤ Bv)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (z w : Phase) :
    rawMajorant P Q B c d ν Bv s Φ u z w ≤
      P * 2 * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
        Q * Bv * ν⁻¹ * (∑ j ∈ Finset.range (shellJ B c), shellM B d j) := by
  unfold rawMajorant
  have h := rawMajorant'_le_sum (P := P) (Q := Q) (B := B) (c := c) (d := d)
    (ν := ν) (Ap := 2 * u) (Bv := Bv) hP hQ hB (by linarith) hν hBv (relPos Φ (s + u) s z w) (relVel Φ (s + u) s z w)
  refine h.trans ?_
  have hS30 : 0 ≤ ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j :=
    Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
  have hcoef : P * (2 * u) ≤ P * 2 := by
    have h2u : 2 * u ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_left h2u hP
  have hterm : P * (2 * u) * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) ≤
      P * 2 * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) := by
    calc P * (2 * u) * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j)
        = (P * (2 * u)) * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) := by ring
      _ ≤ (P * 2) * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) :=
          mul_le_mul_of_nonneg_right hcoef hS30
      _ = P * 2 * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) := by ring
  linarith

lemma rawMajorant_integral_le_const {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ)
    {P Q B c d ν Bv L s : ℝ} (hB : 0 < B) (hν : 0 < ν)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hBv : 0 ≤ Bv)
    (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L) (z : Phase) :
    Integrable (fun w : Phase =>
        rawMajorant P Q B c d ν Bv s Φ u z w) (vlasovMeasure f s) ∧
      ∫ w : Phase, rawMajorant P Q B c d ν Bv s Φ u z w ∂(vlasovMeasure f s) ≤
        P * 2 * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
          Q * Bv * ν⁻¹ * (∑ j ∈ Finset.range (shellJ B c), shellM B d j) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hr : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let K0 : ℝ := P * 2 * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
    Q * Bv * ν⁻¹ * (∑ j ∈ Finset.range (shellJ B c), shellM B d j)
  have hK0 : 0 ≤ K0 := by
    have h1 : 0 ≤ ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j :=
      Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
    have h2 : 0 ≤ ∑ j ∈ Finset.range (shellJ B c), shellM B d j :=
      Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
    dsimp only [K0]
    positivity
  have hint : Integrable (fun x : Phase =>
      rawMajorant' P Q B c d ν (2 * u) Bv
        (relPos Φ (s + u) s x z) (relVel Φ (s + u) s x z)) (vlasovMeasure f s) :=
    integrable_rawMajorant_rel (P := P) (Q := Q) (B := B) (c := c) (d := d)
      (ν := ν) (Ap := 2 * u) (Bv := Bv) hbase hframe hB hsprof hr z
  have hswap_int : Integrable (fun w : Phase =>
      rawMajorant P Q B c d ν Bv s Φ u z w) (vlasovMeasure f s) := by
    have hfun : (fun w : Phase => rawMajorant P Q B c d ν Bv s Φ u z w) =
        fun w => rawMajorant' P Q B c d ν (2 * u) Bv
          (relPos Φ (s + u) s w z) (relVel Φ (s + u) s w z) := by
      funext w
      exact rawMajorant_swap (P := P) (Q := Q) (B := B) (c := c) (d := d)
        (ν := ν) (Bv := Bv) (s := s) (Φ := Φ) u z w
    rw [hfun]
    exact hint
  refine ⟨hswap_int, ?_⟩
  have hswap_int2 : Integrable (fun w : Phase =>
      rawMajorant P Q B c d ν Bv s Φ u w z) (vlasovMeasure f s) := by
    simp only [rawMajorant]
    exact hint
  calc ∫ w : Phase, rawMajorant P Q B c d ν Bv s Φ u z w ∂(vlasovMeasure f s)
      = ∫ w : Phase, rawMajorant P Q B c d ν Bv s Φ u w z ∂(vlasovMeasure f s) :=
        integral_congr_ae (Eventually.of_forall fun w => rawMajorant_swap u z w)
    _ ≤ ∫ _w : Phase, K0 ∂(vlasovMeasure f s) := by
        refine integral_mono hswap_int2 (integrable_const K0) fun w => ?_
        exact rawMajorant_le_const hB hν hP hQ hBv hu.1.le (by linarith [hu.2, hL1]) w z
    _ = K0 := by
        rw [integral_const]
        have h1 : (vlasovMeasure f s).real Set.univ = 1 := by
          rw [measureReal_def]; simp
        rw [h1, one_smul]

lemma norm_partialVA_le_integral_rawMajorant {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L Bv : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hdα : α ≤ 2 - d)
    (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hBv0 : 0 ≤ Bv)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hposlip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
        2 * u * ‖v₁ - v₂‖)
    (hvellip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤
        Bv * ‖v₁ - v₂‖)
    (z w : Phase) :
    ‖partialVA α f χ B c ν L s Φ z w‖ ≤
      ∫ u : ℝ, (1 - u / L) *
        (rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w +
          ∫ w' : Phase, rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w'
            ∂(vlasovMeasure f s))
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  let P : ℝ := derivP α Cχ
  let Q : ℝ := derivQ Cχ
  have hP0 : 0 ≤ P := by unfold P derivP; positivity
  have hQ0 : 0 ≤ Q := by unfold Q derivQ; positivity
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict]
    rw [Real.volume_Ioc]
    simp
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  obtain ⟨Ccen, hCcen0, hCcen⟩ := norm_fderiv_centredKernel_phase_le (f := f)
    hbase hframe hχ hB hc hν hcB hα hd0 hdα h2B
  let S : ℝ → (Pos →L[ℝ] Pos) := fun u =>
    fderiv ℝ (fun v : Pos =>
      centredKernel α f χ B c ν Φ (s + u) s (position z, v) w) (velocity z)
  have hSmeas : AEStronglyMeasurable S Tv := by
    have hm := measurable_fderiv_centredKernel_vel_u (f := f) hbase hframe hα
      hs hL0.le hL1 hχ hB hc hν hcB z w
    have hae : ∀ᵐ u ∂Tv,
        fderiv ℝ (fun v : Pos =>
          centredKernel α f χ B c ν Φ (s + clamp01 L u) s (position z, v) w)
          (velocity z) = S u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [clamp01_eq_of_mem_Ioc hu]
    exact hm.aestronglyMeasurable.congr hae
  have hSbound : ∀ᵐ u ∂Tv, ‖S u‖ ≤ Ccen := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hmem : s + u ∈ profileTimeInterval T :=
      ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
    have hd := hCcen (s + u) hmem s hs z w
    have hpos : position z = z.1 := rfl
    have hvel : velocity z = z.2 := rfl
    have hslice' : S u = (fderiv ℝ (fun z' : Phase =>
        centredKernel α f χ B c ν Φ (s + u) s z' w) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos) := by
      have h := fderiv_pos_slice_eq (hasFDerivAt_centredKernel_phase (f := f) hbase hframe hχ
        hB hc hν hcB hα hd0 hdα h2B hmem hs z w).differentiableAt
      simpa [S, hpos, hvel] using h
    rw [hslice']
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (by simpa using hd) (norm_nonneg _)).trans ?_
    have hinr : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [ContinuousLinearMap.inr]
    nlinarith [hCcen0]
  have hSc_norm_int : Integrable (fun u : ℝ => (1 - u / L) * ‖S u‖) Tv := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ => (1 - u / L) * ‖S u‖) Tv :=
      ((continuous_one_sub_div L).measurable.aestronglyMeasurable).mul hSmeas.norm
    refine Integrable.of_bound hmeas Ccen ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hSbound] with u hu hSb
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    have hnonneg : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hu.2
    have hle1 : 1 - u / L ≤ 1 := by
      have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
      linarith
    rw [abs_of_nonneg hnonneg]
    calc (1 - u / L) * ‖S u‖ ≤ 1 * Ccen :=
          mul_le_mul hle1 hSb (norm_nonneg _) zero_le_one
      _ = Ccen := one_mul _
  have hMmeas : AEStronglyMeasurable
      (fun u : ℝ => rawMajorant P Q B c d ν Bv s Φ u z w) Tv := by
    have hmclamp : Measurable (fun u : ℝ =>
        rawMajorantClamped P Q B c d ν Bv s L Φ u z w) := by
      have h := measurable_rawMajorantClamped_row (f := f) hframe hs hL0.le hL1
        z P Q B c d ν Bv
      have hmap : Measurable (fun u : ℝ => ((u, w) : ℝ × Phase)) :=
        measurable_id.prodMk measurable_const
      exact h.comp hmap
    refine hmclamp.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
      (d := d) (ν := ν) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := z) (w := w) hu)
  let J : ℝ → ℝ := fun u =>
    ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ
  have hJmeas : AEStronglyMeasurable J Tv := by
    let Jc : ℝ → ℝ := fun u =>
      ∫ w' : Phase, rawMajorantClamped P Q B c d ν Bv s L Φ u z w' ∂μ
    have hjoint : Measurable (fun q : ℝ × Phase =>
        rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2) :=
      measurable_rawMajorantClamped_row (f := f) hframe hs hL0.le hL1 z P Q B c d ν Bv
    have hjoint_ae : AEStronglyMeasurable (fun q : ℝ × Phase =>
        rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2) ((volume : Measure ℝ).prod μ) :=
      hjoint.aestronglyMeasurable
    have hJc_ae : AEStronglyMeasurable Jc volume := hjoint_ae.integral_prod_right'
    have hJc_Tv : AEStronglyMeasurable Jc Tv := hJc_ae.restrict
    refine hJc_Tv.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hcongr : (fun w' : Phase => rawMajorantClamped P Q B c d ν Bv s L Φ u z w') =
        fun w' => rawMajorant P Q B c d ν Bv s Φ u z w' := by
      funext w'
      exact rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
        (d := d) (ν := ν) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := z) (w := w') hu
    simp [J, Jc, hcongr]
  let K0 : ℝ := P * 2 * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
    Q * Bv * ν⁻¹ * (∑ j ∈ Finset.range (shellJ B c), shellM B d j)
  have hK0 : 0 ≤ K0 := by
    have h1 : 0 ≤ ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j :=
      Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
    have h2 : 0 ≤ ∑ j ∈ Finset.range (shellJ B c), shellM B d j :=
      Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
    dsimp only [K0]
    positivity
  have hM_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ x : Phase,
      0 ≤ rawMajorant P Q B c d ν Bv s Φ u z x := by
    intro u hu x
    unfold rawMajorant
    exact rawMajorant'_nonneg hP0 hQ0 hB hν (by linarith [hu.1]) hBv0 _ _
  have hM_le : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ x : Phase,
      rawMajorant P Q B c d ν Bv s Φ u z x ≤ K0 := by
    intro u hu x
    exact rawMajorant_le_const hB hν hP0 hQ0 hBv0 hu.1.le
      (by linarith [hu.2, hL1]) z x
  have hJ_bound : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ J u ∧ J u ≤ K0 := by
    intro u hu
    have hres := rawMajorant_integral_le_const (f := f) (Φ := Φ)
      (c := c) (d := d) hbase hframe hB hν hP0 hQ0 hBv0 hs hL0 hL1 hu z
    refine ⟨?_, by simpa [K0, J, μ] using hres.2⟩
    simp only [J]
    exact integral_nonneg fun x => hM_nonneg u hu x
  let R : ℝ → ℝ := fun u => (1 - u / L) * (rawMajorant P Q B c d ν Bv s Φ u z w + J u)
  have hR_ae : AEStronglyMeasurable R Tv :=
    ((continuous_one_sub_div L).measurable.aestronglyMeasurable).mul (hMmeas.add hJmeas)
  have hR_int : Integrable R Tv := by
    refine Integrable.of_bound hR_ae (2 * K0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hM0 := hM_nonneg u hu w
    have hMle := hM_le u hu w
    have hJ0 := (hJ_bound u hu).1
    have hJle := (hJ_bound u hu).2
    have hnonneg : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hu.2
    have hle1 : 1 - u / L ≤ 1 := by
      have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
      linarith
    have hsum0 : 0 ≤ rawMajorant P Q B c d ν Bv s Φ u z w + J u := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg, abs_of_nonneg hsum0]
    calc (1 - u / L) * (rawMajorant P Q B c d ν Bv s Φ u z w + J u)
        ≤ 1 * (K0 + K0) := by
          refine mul_le_mul hle1 (by linarith) hsum0 zero_le_one
      _ = 2 * K0 := by ring
  have hpartialTv : partialVA α f χ B c ν L s Φ z w =
      ∫ u : ℝ, (1 - u / L) • S u ∂Tv := by
    have hpartial := partialVA_eq_interval (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdα h2B hs hL0 hL1 z w
    rw [hpartial]
    change (∫ u in (0 : ℝ)..L, (1 - u / L) • S u ∂volume) =
      ∫ u : ℝ, (1 - u / L) • S u ∂(volume.restrict (Set.Ioc (0 : ℝ) L))
    exact intervalIntegral.integral_of_le hL0.le
  calc ‖partialVA α f χ B c ν L s Φ z w‖
      = ‖∫ u : ℝ, (1 - u / L) • S u ∂Tv‖ := by rw [hpartialTv]
    _ ≤ ∫ u : ℝ, ‖(1 - u / L) • S u‖ ∂Tv := norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, (1 - u / L) * ‖S u‖ ∂Tv := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hnonneg : 0 ≤ 1 - u / L := by
          rw [sub_nonneg, div_le_one hL0]
          exact hu.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ ≤ ∫ u : ℝ, R u ∂Tv := by
        refine integral_mono_ae hSc_norm_int hR_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hnonneg : 0 ≤ 1 - u / L := by
          rw [sub_nonneg, div_le_one hL0]
          exact hu.2
        have hub := norm_centredKernelVel_le (f := f) (Φ := Φ) hbase hframe hχ
          hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hs hu hL1
          (hposlip u hu) (hvellip u hu) z w
        have hS_le : ‖S u‖ ≤ rawMajorant P Q B c d ν Bv s Φ u z w + J u := by
          simpa [S, J, P, Q, μ] using hub
        exact mul_le_mul_of_nonneg_left hS_le hnonneg
    _ = ∫ u : ℝ, (1 - u / L) *
          (rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w +
            ∫ w' : Phase, rawMajorant (derivP α Cχ) (derivQ Cχ) B c d ν Bv s Φ u z w'
              ∂(vlasovMeasure f s))
          ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) := rfl

end RieszChaos.N2
