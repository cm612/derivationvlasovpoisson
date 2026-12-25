module

public import RieszChaos.ProofsB.N2Deriv.N2DerivRowEstimate
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# N2: time-integrated and phase-averaged majorant bounds for `∂_v A`

This file evaluates the phase mean and the time integral in
`norm_partialVA_le_integral_rawMajorant`.  The key output is the
`L²`-weighted shell-sum bound for the phase average of the raw majorant,
and the resulting uniform pointwise bound on `partialVA`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Shell amplitude sum for the position-gradient term. -/
noncomputable def derivRowA3 (B c d Cv : ℝ) : ℝ :=
  Cv * 16 * (shellJ B c : ℝ) * B ^ d

/-- Shell amplitude sum for the velocity-cutoff term. -/
noncomputable def derivRowA2 (B c d ν Cbox : ℝ) : ℝ :=
  Cbox * (3 * ν) ^ (3 : ℕ) * 16 * (shellJ B c : ℝ) * B ^ (1 + d)

lemma derivRowA3_nonneg {B c d Cv : ℝ} (hB : 0 ≤ B) (hCv : 0 ≤ Cv) :
    0 ≤ derivRowA3 B c d Cv := by
  unfold derivRowA3
  have hJ : 0 ≤ (shellJ B c : ℝ) := Nat.cast_nonneg _
  have hBd : 0 ≤ B ^ d := Real.rpow_nonneg hB d
  positivity

lemma derivRowA2_nonneg {B c d ν Cbox : ℝ} (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (hCbox : 0 ≤ Cbox) :
    0 ≤ derivRowA2 B c d ν Cbox := by
  unfold derivRowA2
  have hJ : 0 ≤ (shellJ B c : ℝ) := Nat.cast_nonneg _
  have hν3 : 0 ≤ (3 * ν) ^ (3 : ℕ) := by positivity
  have hBd : 0 ≤ B ^ (1 + d) := Real.rpow_nonneg hB _
  positivity

/-- Joint measurability in time and both phases of the clamped raw majorant. -/
lemma measurable_rawMajorantClamped_three {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (P Q B c d ν Bv : ℝ) :
    Measurable (fun q : (ℝ × Phase) × Phase =>
      rawMajorantClamped P Q B c d ν Bv s L Φ q.1.1 q.1.2 q.2) := by
  have hflow := continuous_flow_clamped (f := f) hframe hs hL0 hL1
  have ht : Continuous (fun q : (ℝ × Phase) × Phase => q.1.1) :=
    continuous_fst.comp continuous_fst
  have hz1 : Continuous (fun q : (ℝ × Phase) × Phase =>
      Φ (s + clamp01 L q.1.1) s q.1.2) :=
    hflow.comp (ht.prodMk (continuous_snd.comp continuous_fst))
  have hz2 : Continuous (fun q : (ℝ × Phase) × Phase =>
      Φ (s + clamp01 L q.1.1) s q.2) :=
    hflow.comp (ht.prodMk continuous_snd)
  have hY : Measurable (fun q : (ℝ × Phase) × Phase =>
      relPos Φ (s + clamp01 L q.1.1) s q.1.2 q.2) := by
    unfold relPos
    exact ((continuous_fst.comp hz1).sub (continuous_fst.comp hz2)).measurable
  have hW : Measurable (fun q : (ℝ × Phase) × Phase =>
      relVel Φ (s + clamp01 L q.1.1) s q.1.2 q.2) := by
    unfold relVel
    exact ((continuous_snd.comp hz1).sub (continuous_snd.comp hz2)).measurable
  have hAp : Measurable (fun q : (ℝ × Phase) × Phase => 2 * q.1.1) :=
    measurable_const.mul ht.measurable
  have h := measurable_rawMajorant'_param_comp (P := P) (Q := Q) (B := B)
    (c := c) (d := d) (ν := ν) (Bv := Bv)
    (Ap := fun q : (ℝ × Phase) × Phase => 2 * q.1.1) hAp hY hW
  simpa [rawMajorantClamped] using h

/-- Measurability in time of the phase average of the raw majorant, with a
fixed first phase. -/
lemma measurable_integral_rawMajorant_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (z : Phase) (P Q B c d ν Bv : ℝ) :
    AEStronglyMeasurable (fun u : ℝ =>
      ∫ w : Phase, rawMajorant P Q B c d ν Bv s Φ u z w
        ∂(vlasovMeasure f s))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  let μ := vlasovMeasure f s
  let Jc : ℝ → ℝ := fun u =>
    ∫ w : Phase, rawMajorantClamped P Q B c d ν Bv s L Φ u z w ∂μ
  have hjoint : Measurable (fun q : ℝ × Phase =>
      rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2) :=
    measurable_rawMajorantClamped_row (f := f) hframe hs hL0 hL1 z P Q B c d ν Bv
  have hjoint_ae : AEStronglyMeasurable (fun q : ℝ × Phase =>
      rawMajorantClamped P Q B c d ν Bv s L Φ q.1 z q.2)
      ((volume : Measure ℝ).prod μ) := hjoint.aestronglyMeasurable
  have hJc_ae : AEStronglyMeasurable Jc volume := hjoint_ae.integral_prod_right'
  have hJc_Tv : AEStronglyMeasurable Jc (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    hJc_ae.restrict
  refine hJc_Tv.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hcongr : (fun w : Phase => rawMajorantClamped P Q B c d ν Bv s L Φ u z w) =
      fun w => rawMajorant P Q B c d ν Bv s Φ u z w := by
    funext w
    exact rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
      (d := d) (ν := ν) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := z) (w := w) hu
  simp [Jc, hcongr, μ]

/-- Phase average of the raw majorant: integrability and the explicit
time-linear bound obtained from the position-box and phase-box visit bounds. -/
lemma integral_rawMajorant_le_phaseBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ)
    {P Q B c d ν Bv : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hBv0 : 0 ≤ Bv)
    {Cv Cbox : ℝ} (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (_hL0 : 0 < L) (hL1 : L ≤ 1)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3)
    (hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ p : Phase,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
            Cbox * a ^ 3 * b ^ 3)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L) (z : Phase) :
    Integrable (fun w : Phase => rawMajorant P Q B c d ν Bv s Φ u z w)
        (vlasovMeasure f s) ∧
      ∫ w : Phase, rawMajorant P Q B c d ν Bv s Φ u z w ∂(vlasovMeasure f s) ≤
        P * (2 * u) * derivRowA3 B c d Cv +
          Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hr : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
  have hres := integral_rawMajorant'_le (f := f) (Φ := Φ)
    hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
    (Ap := 2 * u) (Bv := Bv)
    hP hQ hB hc hν hcB hd0 hdhalf (by linarith [hu.1]) hBv0 hsprof hr
    hCv hCbox hvisit3 hvisitbox z
  have hfun : (fun w : Phase => rawMajorant P Q B c d ν Bv s Φ u z w) =
      fun w => rawMajorant' P Q B c d ν (2 * u) Bv
        (relPos Φ (s + u) s w z) (relVel Φ (s + u) s w z) := by
    funext w
    rw [rawMajorant_swap (P := P) (Q := Q) (B := B) (c := c) (d := d)
      (ν := ν) (Bv := Bv) (s := s) (Φ := Φ) u z w]
    rfl
  have hInt : Integrable (fun w : Phase => rawMajorant P Q B c d ν Bv s Φ u z w)
      (vlasovMeasure f s) := by
    rw [hfun]
    exact hres.1
  refine ⟨hInt, ?_⟩
  calc ∫ w : Phase, rawMajorant P Q B c d ν Bv s Φ u z w ∂(vlasovMeasure f s)
      = ∫ w : Phase, rawMajorant' P Q B c d ν (2 * u) Bv
          (relPos Φ (s + u) s w z) (relVel Φ (s + u) s w z)
          ∂(vlasovMeasure f s) := by rw [hfun]
    _ ≤ P * (2 * u) * derivRowA3 B c d Cv +
          Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox := by
        simpa [derivRowA3, derivRowA2] using hres.2

/-- Pointwise evaluation of the time integral and phase mean in
`norm_partialVA_le_integral_rawMajorant`. -/
lemma norm_partialVA_le_uniformBound {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L Bv : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν)
    (hcB : c ≤ B) (hα : 0 < α) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hdα : α ≤ 2 - d) (h2B : 2 * B ≤ 1 / 2)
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
    ‖partialVA α f χ B c ν L s Φ z w‖ ≤
      derivP α Cχ * L * (∑ j ∈ Finset.range (shellJ B c), shellM3 B d j) +
        derivQ Cχ * Bv * ν⁻¹ * (L / 2) *
          (∑ j ∈ Finset.range (shellJ B c), shellM B d j) +
        derivP α Cχ * (L ^ 2 / 3) * derivRowA3 B c d Cv +
        derivQ Cχ * Bv * ν⁻¹ * (L / 2) * derivRowA2 B c d ν Cbox := by
  let P : ℝ := derivP α Cχ
  let Q : ℝ := derivQ Cχ
  have hP0 : 0 ≤ P := by unfold P derivP; positivity
  have hQ0 : 0 ≤ Q := by unfold Q derivQ; positivity
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let S3 : ℝ := ∑ j ∈ Finset.range (shellJ B c), shellM3 B d j
  let SM : ℝ := ∑ j ∈ Finset.range (shellJ B c), shellM B d j
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
  have hSM0 : 0 ≤ SM := Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
  let Cmax : ℝ := P * 2 * S3 + Q * Bv * ν⁻¹ * SM
  have hCmax0 : 0 ≤ Cmax := by
    dsimp only [Cmax]
    have hQv : 0 ≤ Q * Bv * ν⁻¹ := mul_nonneg (mul_nonneg hQ0 hBv0) (inv_nonneg.mpr hν.le)
    positivity
  let A3 : ℝ := derivRowA3 B c d Cv
  let A2 : ℝ := derivRowA2 B c d ν Cbox
  have hA30 : 0 ≤ A3 := derivRowA3_nonneg hB.le hCv
  have hA20 : 0 ≤ A2 := derivRowA2_nonneg hB.le hν.le hCbox
  let Kb : ℝ → ℝ := fun u => P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2
  let K : ℝ → ℝ := fun u =>
    ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ
  have hM_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ w' : Phase,
      0 ≤ rawMajorant P Q B c d ν Bv s Φ u z w' := by
    intro u hu w'
    unfold rawMajorant
    exact rawMajorant'_nonneg hP0 hQ0 hB hν (by linarith [hu.1]) hBv0 _ _
  have hM_le : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ w' : Phase,
      rawMajorant P Q B c d ν Bv s Φ u z w' ≤ Cmax := by
    intro u hu w'
    exact rawMajorant_le_const (P := P) (Q := Q) (B := B) (c := c) (d := d)
      (ν := ν) (Bv := Bv) (s := s) hB hν hP0 hQ0 hBv0 hu.1.le
      (by linarith [hu.2, hL1]) z w'
  have hK_bound : ∀ u ∈ Set.Ioc (0 : ℝ) L, K u ≤ Kb u := by
    intro u hu
    have hres := integral_rawMajorant_le_phaseBound (f := f) (Φ := Φ)
      hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
      (Bv := Bv) hP0 hQ0 hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
      hs hL0 hL1 hvisit3 hvisitbox hu z
    exact hres.2
  have hK_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ K u := by
    intro u hu
    exact integral_nonneg fun w' => hM_nonneg u hu w'
  have hMmeas : AEStronglyMeasurable
      (fun u : ℝ => rawMajorant P Q B c d ν Bv s Φ u z w) Tv := by
    have hjoint := measurable_rawMajorantClamped_row (f := f) hframe hs hL0.le hL1
      z P Q B c d ν Bv
    have hcomp : Measurable (fun u : ℝ =>
        rawMajorantClamped P Q B c d ν Bv s L Φ u z w) :=
      hjoint.comp (measurable_id.prodMk measurable_const)
    refine hcomp.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
      (d := d) (ν := ν) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := z) (w := w) hu
  have hKmeas : AEStronglyMeasurable K Tv :=
    measurable_integral_rawMajorant_row (f := f) (Φ := Φ) hframe hs hL0.le hL1
      z P Q B c d ν Bv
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
  have hIntM : Integrable
      (fun u : ℝ => (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w) Tv := by
    refine Integrable.of_bound
      (hwgt_cont.measurable.aestronglyMeasurable.mul hMmeas) Cmax ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwgt_nonneg u hu),
      abs_of_nonneg (hM_nonneg u hu w)]
    calc (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w
        ≤ 1 * Cmax := mul_le_mul (hwgt_le1 u hu) (hM_le u hu w)
          (hM_nonneg u hu w) zero_le_one
      _ = Cmax := one_mul _
  let KbMax : ℝ := P * (2 * L) * A3 + Q * Bv * ν⁻¹ * A2
  have hKbMax0 : 0 ≤ KbMax := by
    dsimp only [KbMax]
    have hQv : 0 ≤ Q * Bv * ν⁻¹ := mul_nonneg (mul_nonneg hQ0 hBv0) (inv_nonneg.mpr hν.le)
    have hPL : 0 ≤ P * (2 * L) := mul_nonneg hP0 (by positivity)
    positivity
  have hKb_le_const : ∀ u ∈ Set.Ioc (0 : ℝ) L, Kb u ≤ KbMax := by
    intro u hu
    have hcoef : P * (2 * u) * A3 ≤ P * (2 * L) * A3 := by
      have h2u : 0 ≤ 2 * u := by linarith [hu.1]
      have huL : 2 * u ≤ 2 * L := by linarith [hu.2]
      have hc0 : 0 ≤ P * A3 := mul_nonneg hP0 hA30
      nlinarith
    dsimp only [Kb, KbMax]
    linarith
  have hK_le_const : ∀ u ∈ Set.Ioc (0 : ℝ) L, K u ≤ KbMax := by
    intro u hu
    exact (hK_bound u hu).trans (hKb_le_const u hu)
  have hIntK : Integrable (fun u : ℝ => (1 - u / L) * K u) Tv := by
    refine Integrable.of_bound
      (hwgt_cont.measurable.aestronglyMeasurable.mul hKmeas) KbMax ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwgt_nonneg u hu),
      abs_of_nonneg (hK_nonneg u hu)]
    calc (1 - u / L) * K u ≤ 1 * KbMax :=
        mul_le_mul (hwgt_le1 u hu) (hK_le_const u hu) (hK_nonneg u hu) zero_le_one
      _ = KbMax := one_mul _
  have hIntM_const : Integrable (fun u : ℝ => (1 - u / L) * Cmax) Tv := by
    refine Integrable.of_bound
      (hwgt_cont.measurable.aestronglyMeasurable.mul measurable_const.aestronglyMeasurable)
      Cmax ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwgt_nonneg u hu), abs_of_nonneg hCmax0]
    calc (1 - u / L) * Cmax ≤ 1 * Cmax :=
        mul_le_mul_of_nonneg_right (hwgt_le1 u hu) hCmax0
      _ = Cmax := one_mul _
  have hIntKb : Integrable
      (fun u : ℝ => (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2)) Tv := by
    have hKb_meas : Measurable (fun u : ℝ => P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) := by
      have h1 : Measurable (fun u : ℝ => P * (2 * u) * A3) :=
        (measurable_const.mul (measurable_const.mul measurable_id)).mul measurable_const
      exact h1.add measurable_const
    refine Integrable.of_bound
      (hwgt_cont.measurable.aestronglyMeasurable.mul hKb_meas.aestronglyMeasurable)
      KbMax ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hnonneg : 0 ≤ P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2 := by
      have hQv : 0 ≤ Q * Bv * ν⁻¹ := mul_nonneg (mul_nonneg hQ0 hBv0) (inv_nonneg.mpr hν.le)
      have hPL : 0 ≤ P * (2 * u) * A3 :=
        mul_nonneg (mul_nonneg hP0 (by linarith [hu.1])) hA30
      linarith [mul_nonneg hQv hA20]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwgt_nonneg u hu), abs_of_nonneg hnonneg]
    calc (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2)
        ≤ 1 * KbMax := by
          refine mul_le_mul (hwgt_le1 u hu) ?_ hnonneg zero_le_one
          exact hKb_le_const u hu
      _ = KbMax := one_mul _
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
  have hKb_integral :
      ∫ u : ℝ, (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) ∂Tv =
        P * (2 * A3) * (L ^ 2 / 6) + Q * Bv * ν⁻¹ * A2 * (L / 2) := by
    have hfun : (fun u : ℝ =>
        (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2)) =
        fun u => (P * (2 * A3)) * ((1 - u / L) * u) +
          (Q * Bv * ν⁻¹ * A2) * (1 - u / L) := by
      funext u
      ring
    rw [hfun]
    rw [integral_add (hInt_wu.const_mul _) (hInt_w.const_mul _)]
    rw [integral_const_mul, integral_const_mul,
      integral_one_sub_div_mul hL0, integral_one_sub_div hL0]
  have hN := norm_partialVA_le_integral_rawMajorant (f := f) (Φ := Φ)
    hbase hframe hχ hB hc hν hcB hα hd0 hdhalf hdα h2B
    hCχ0 hCχ hBv0 hs hL0 hL1 hposlip hvellip z w
  have hRint : Integrable (fun u : ℝ =>
      (1 - u / L) *
        (rawMajorant P Q B c d ν Bv s Φ u z w +
          ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂(vlasovMeasure f s)))
      Tv := by
    have hsum := hIntM.add hIntK
    have hfun : (fun u : ℝ => (1 - u / L) *
        (rawMajorant P Q B c d ν Bv s Φ u z w +
          ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂(vlasovMeasure f s))) =
        fun u => (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w +
          (1 - u / L) * K u := by
      funext u
      simp [K, μ]
      ring
    rw [hfun]
    exact hsum
  calc ‖partialVA α f χ B c ν L s Φ z w‖
      ≤ ∫ u : ℝ, (1 - u / L) *
          (rawMajorant P Q B c d ν Bv s Φ u z w +
            ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w'
              ∂(vlasovMeasure f s)) ∂Tv := by
        simpa [Tv, P, Q, μ] using hN
    _ = ∫ u : ℝ, (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w ∂Tv +
          ∫ u : ℝ, (1 - u / L) * K u ∂Tv := by
        rw [← integral_add hIntM hIntK]
        congr 1
        funext u
        simp [K, μ]
        ring
    _ ≤ Cmax * (L / 2) +
          (P * (2 * A3) * (L ^ 2 / 6) + Q * Bv * ν⁻¹ * A2 * (L / 2)) := by
        refine add_le_add ?_ ?_
        · have hle : ∀ᵐ u ∂Tv,
              (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w ≤
                (1 - u / L) * Cmax := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact mul_le_mul_of_nonneg_left (hM_le u hu w) (hwgt_nonneg u hu)
          calc ∫ u : ℝ, (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w ∂Tv
              ≤ ∫ u : ℝ, (1 - u / L) * Cmax ∂Tv :=
                integral_mono_ae hIntM hIntM_const hle
            _ = Cmax * ∫ u : ℝ, (1 - u / L) ∂Tv := by
                rw [show (fun u : ℝ => (1 - u / L) * Cmax) =
                    fun u => Cmax * (1 - u / L) by funext u; ring]
                rw [integral_const_mul]
            _ = Cmax * (L / 2) := by rw [integral_one_sub_div hL0]
        · have hle : ∀ᵐ u ∂Tv, (1 - u / L) * K u ≤
              (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            exact mul_le_mul_of_nonneg_left (hK_bound u hu) (hwgt_nonneg u hu)
          calc ∫ u : ℝ, (1 - u / L) * K u ∂Tv
              ≤ ∫ u : ℝ, (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) ∂Tv :=
                integral_mono_ae hIntK hIntKb hle
            _ = P * (2 * A3) * (L ^ 2 / 6) + Q * Bv * ν⁻¹ * A2 * (L / 2) := hKb_integral
    _ = derivP α Cχ * L * S3 +
          derivQ Cχ * Bv * ν⁻¹ * (L / 2) * SM +
          derivP α Cχ * (L ^ 2 / 3) * A3 +
          derivQ Cχ * Bv * ν⁻¹ * (L / 2) * A2 := by
        dsimp only [Cmax, S3, SM, A3, A2, P, Q]
        ring

end RieszChaos.N2
