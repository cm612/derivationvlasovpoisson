module

public import RieszChaos.ProofsB.N2.N2Meas
public import RieszChaos.ProofsB.N2.N2RowBounds

/-!
# N2: measurability of the time-dependent annular kernels

Measurability on product measures of the time-parameterized raw, centred and
centring kernels, using the clamped time `clamp01 L`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal NNReal

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma ae_Ioc_prod {μ : Measure Phase} [SFinite μ] {L : ℝ} :
    ∀ᵐ q ∂((volume.restrict (Set.Ioc (0:ℝ) L)).prod μ), q.1 ∈ Set.Ioc (0:ℝ) L := by
  have hEq : (volume.restrict (Set.Ioc (0:ℝ) L)).prod μ =
      (volume.prod μ).restrict (Set.Ioc 0 L ×ˢ (Set.univ : Set Phase)) := by
    rw [← Measure.prod_restrict (μ := volume) (ν := μ) (s := Set.Ioc 0 L) (t := Set.univ)]
    simp
  rw [hEq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
  exact hq.1

lemma measurableSet_relPos_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (z : Phase) (a : ℝ) :
    MeasurableSet {x : Phase | ‖relPos Φ r s z x‖ ≤ a} := by
  have hflow : Continuous (fun x : Phase => Φ r s x) := continuous_flow_shifted hframe hr hs
  have hcont : Continuous (fun x : Phase => ‖relPos Φ r s z x‖) := by
    unfold relPos
    exact continuous_norm.comp (continuous_const.sub (continuous_fst.comp hflow))
  exact hcont.measurable measurableSet_Iic

lemma measurableSet_relPos_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (z : Phase) (a : ℝ) :
    MeasurableSet {x : Phase | ‖relPos Φ r s x z‖ ≤ a} := by
  have hflow : Continuous (fun x : Phase => Φ r s x) := continuous_flow_shifted hframe hr hs
  have hcont : Continuous (fun x : Phase => ‖relPos Φ r s x z‖) := by
    unfold relPos
    exact continuous_norm.comp ((continuous_fst.comp hflow).sub continuous_const)
  exact hcont.measurable measurableSet_Iic

lemma aeStronglyMeasurable_raw_time_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (z : Phase) :
    AEStronglyMeasurable
      (fun q : ℝ × Phase => rawKernel α χ B c nu Φ (s + q.1) s z q.2)
      ((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)) := by
  have hmeas := measurable_rawKernel_clamped (α := α) (T := T) (f := f) hframe hs hL0 hL1
    (χ := χ) hχ hB hc hnu
  have hcomp : Measurable (fun q : ℝ × Phase => (q.1, (z, q.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have h1 : Measurable (fun q : ℝ × Phase =>
      rawKernel α χ B c nu Φ (s + clamp01 L q.1) s z q.2) := by
    convert hmeas.comp hcomp using 1
    funext q
    rfl
  have hae : ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)),
      rawKernel α χ B c nu Φ (s + clamp01 L q.1) s z q.2 =
        rawKernel α χ B c nu Φ (s + q.1) s z q.2 := by
    filter_upwards [ae_Ioc_prod (μ := vlasovMeasure f s) (L := L)] with q hq
    rw [clamp01_eq_of_mem_Ioc hq]
  exact h1.aestronglyMeasurable.congr hae

lemma aeStronglyMeasurable_raw_time_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (w : Phase) :
    AEStronglyMeasurable
      (fun q : ℝ × Phase => rawKernel α χ B c nu Φ (s + q.1) s q.2 w)
      ((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)) := by
  have hmeas := measurable_rawKernel_clamped (α := α) (T := T) (f := f) hframe hs hL0 hL1
    (χ := χ) hχ hB hc hnu
  have hcomp : Measurable (fun q : ℝ × Phase => (q.1, (q.2, w))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have h1 : Measurable (fun q : ℝ × Phase =>
      rawKernel α χ B c nu Φ (s + clamp01 L q.1) s q.2 w) := by
    convert hmeas.comp hcomp using 1
    funext q
    rfl
  have hae : ∀ᵐ q ∂((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)),
      rawKernel α χ B c nu Φ (s + clamp01 L q.1) s q.2 w =
        rawKernel α χ B c nu Φ (s + q.1) s q.2 w := by
    filter_upwards [ae_Ioc_prod (μ := vlasovMeasure f s) (L := L)] with q hq
    rw [clamp01_eq_of_mem_Ioc hq]
  exact h1.aestronglyMeasurable.congr hae

lemma stronglyMeasurable_centring_time {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (z : Phase) :
    StronglyMeasurable
      (fun u : ℝ => centring α f χ B c nu Φ (s + clamp01 L u) s z) := by
  have hmeas := measurable_rawKernel_clamped (α := α) (T := T) (f := f) hframe hs hL0 hL1
    (χ := χ) hχ hB hc hnu
  have hcomp : Measurable (fun q : ℝ × Phase => (q.1, (z, q.2))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hzw : Measurable (fun q : ℝ × Phase =>
      rawKernel α χ B c nu Φ (s + clamp01 L q.1) s z q.2) := by
    convert hmeas.comp hcomp using 1
    funext q
    rfl
  have h := StronglyMeasurable.integral_prod_right'
    (f := fun q : ℝ × Phase =>
      rawKernel α χ B c nu Φ (s + clamp01 L q.1) s z q.2)
    (ν := vlasovMeasure f s) hzw.stronglyMeasurable
  simpa [centring] using h

lemma stronglyMeasurable_centring_time_joint {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) :
    StronglyMeasurable
      (fun q : ℝ × Phase => centring α f χ B c nu Φ (s + clamp01 L q.1) s q.2) := by
  have hmeas := measurable_rawKernel_clamped (α := α) (T := T) (f := f) hframe hs hL0 hL1
    (χ := χ) hχ hB hc hnu
  have hcomp : Measurable (fun r : (ℝ × Phase) × Phase =>
      (r.1.1, (r.1.2, r.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hzw : Measurable (fun r : (ℝ × Phase) × Phase =>
      rawKernel α χ B c nu Φ (s + clamp01 L r.1.1) s r.1.2 r.2) := by
    convert hmeas.comp hcomp using 1
    funext r
    rfl
  have h := StronglyMeasurable.integral_prod_right'
    (f := fun r : (ℝ × Phase) × Phase =>
      rawKernel α χ B c nu Φ (s + clamp01 L r.1.1) s r.1.2 r.2)
    (ν := vlasovMeasure f s) hzw.stronglyMeasurable
  simpa [centring] using h

lemma aeStronglyMeasurable_centring_time {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (z : Phase) :
    AEStronglyMeasurable
      (fun u : ℝ => centring α f χ B c nu Φ (s + u) s z)
      (volume.restrict (Set.Ioc 0 L)) := by
  have hstrong := stronglyMeasurable_centring_time (f := f) hframe hs hL0 hL1 hχ hB hc hnu z
  have hae : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0:ℝ) L)),
      centring α f χ B c nu Φ (s + clamp01 L u) s z =
        centring α f χ B c nu Φ (s + u) s z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [clamp01_eq_of_mem_Ioc hu]
  exact hstrong.aestronglyMeasurable.congr hae

lemma aeStronglyMeasurable_centred_time_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (z : Phase) :
    AEStronglyMeasurable
      (fun q : ℝ × Phase => centredKernel α f χ B c nu Φ (s + q.1) s z q.2)
      ((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)) := by
  have hraw := aeStronglyMeasurable_raw_time_row (f := f) hframe hs hL0 hL1 hχ hB hc hnu z
  have hcen_u := aeStronglyMeasurable_centring_time (f := f) hframe hs hL0 hL1 hχ hB hc hnu z
  have hcen : AEStronglyMeasurable
      (fun q : ℝ × Phase => centring α f χ B c nu Φ (s + q.1) s z)
      ((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)) := by
    have hcomp := hcen_u.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Set.Ioc (0:ℝ) L))
        (ν := vlasovMeasure f s))
    simpa [Function.comp_def] using hcomp
  have hsub : (fun q : ℝ × Phase =>
      centredKernel α f χ B c nu Φ (s + q.1) s z q.2) =
      fun q => rawKernel α χ B c nu Φ (s + q.1) s z q.2 -
        centring α f χ B c nu Φ (s + q.1) s z := rfl
  rw [hsub]
  exact hraw.sub hcen

lemma aeStronglyMeasurable_centred_time_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (w : Phase) :
    AEStronglyMeasurable
      (fun q : ℝ × Phase => centredKernel α f χ B c nu Φ (s + q.1) s q.2 w)
      ((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)) := by
  have hraw := aeStronglyMeasurable_raw_time_col (f := f) hframe hs hL0 hL1 hχ hB hc hnu w
  have hcen_strong := stronglyMeasurable_centring_time_joint (f := f) hframe hs hL0 hL1
    hχ hB hc hnu
  have hcen : AEStronglyMeasurable
      (fun q : ℝ × Phase => centring α f χ B c nu Φ (s + q.1) s q.2)
      ((volume.restrict (Set.Ioc 0 L)).prod (vlasovMeasure f s)) := by
    have hae : ∀ᵐ q ∂((volume.restrict (Set.Ioc (0:ℝ) L)).prod (vlasovMeasure f s)),
        centring α f χ B c nu Φ (s + clamp01 L q.1) s q.2 =
          centring α f χ B c nu Φ (s + q.1) s q.2 := by
      filter_upwards [ae_Ioc_prod (μ := vlasovMeasure f s) (L := L)] with q hq
      rw [clamp01_eq_of_mem_Ioc hq]
    exact hcen_strong.aestronglyMeasurable.congr hae
  have hsub : (fun q : ℝ × Phase =>
      centredKernel α f χ B c nu Φ (s + q.1) s q.2 w) =
      fun q => rawKernel α χ B c nu Φ (s + q.1) s q.2 w -
        centring α f χ B c nu Φ (s + q.1) s q.2 := rfl
  rw [hsub]
  exact hraw.sub hcen

end RieszChaos.N2
