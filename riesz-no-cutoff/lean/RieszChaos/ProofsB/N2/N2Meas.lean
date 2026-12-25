module

public import RieszChaos.ProofsB.N2.N2Defs
public import RieszChaos.ProofsB.N2.N2Visit
public import RieszChaos.Proofs.Centring

/-!
# N2: measurability and elementary integrability of the annular kernels

This file records measurability of the raw and centred annular kernels, and
the uniform `c^{-α}` bound and resulting integrability on finite measures.
It also provides the clamped time parameter trick used to handle time integrals
without leaving the profile interval.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal NNReal

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Continuity of the cutoff composition -/

lemma continuous_cut {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B : ℝ} (hB : 0 < B) :
    Continuous (fun Y : Pos => χ (‖Y‖ / B)) := by
  have hmaps : ∀ Y : Pos, ‖Y‖ / B ∈ Set.Ici (0 : ℝ) := fun Y =>
    Set.mem_Ici.mpr (div_nonneg (norm_nonneg Y) hB.le)
  exact hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const B) hmaps

lemma continuousOn_joint_flow_shifted {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContinuousOn (fun p : ℝ × Phase => Φ p.1 s p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hs.1, hs.2]
  have hbase : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    hframe.characteristics.contDiffOn.continuousOn
  have hback : Continuous (fun z : Phase => Φ 0 s z) :=
    flow_space_continuous_backward hframe hs
  have hinner : ContinuousOn (fun p : ℝ × Phase => (p.1, Φ 0 s p.2))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    continuousOn_fst.prodMk (hback.comp continuous_snd).continuousOn
  have hmaps : MapsTo (fun p : ℝ × Phase => (p.1, Φ 0 s p.2))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro p hp
    exact ⟨hp.1, mem_univ _⟩
  have hcomp := hbase.comp hinner hmaps
  have hEq : Set.EqOn (fun p : ℝ × Phase => Φ p.1 s p.2)
      ((fun p : ℝ × Phase => Φ p.1 0 p.2) ∘ fun p : ℝ × Phase => (p.1, Φ 0 s p.2))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro p hp
    exact (hframe.characteristics.composition p.1 hp.1 0 h0 s hs p.2).symm
  exact hcomp.congr hEq

/-! ## Clamped time parameter -/

/-- The projection of `u` onto `[0,L]`. -/
noncomputable def clamp01 (L u : ℝ) : ℝ := max 0 (min u L)

lemma continuous_clamp01 (L : ℝ) : Continuous (fun u : ℝ => clamp01 L u) := by
  unfold clamp01
  exact continuous_const.max (continuous_id.min continuous_const)

lemma clamp01_mem {L : ℝ} (hL0 : 0 ≤ L) (u : ℝ) : clamp01 L u ∈ Set.Icc (0 : ℝ) L := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

lemma clamp01_eq_of_mem_Ioc {L u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L) :
    clamp01 L u = u := by
  unfold clamp01
  rw [min_eq_left hu.2, max_eq_right (le_of_lt hu.1)]

/-! ## Measurability of the raw and centred kernels -/

lemma measurable_rawKernel_fixed {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) :
    Measurable (fun p : Phase × Phase =>
      rawKernel α χ B c nu Φ r s p.1 p.2) := by
  have hflow : Continuous (fun z : Phase => Φ r s z) := continuous_flow_shifted hframe hr hs
  have hΦ1 : Continuous (fun p : Phase × Phase => Φ r s p.1) := hflow.comp continuous_fst
  have hΦ2 : Continuous (fun p : Phase × Phase => Φ r s p.2) := hflow.comp continuous_snd
  have hrelPos : Continuous (fun p : Phase × Phase => relPos Φ r s p.1 p.2) :=
    (continuous_fst.comp hΦ1).sub (continuous_fst.comp hΦ2)
  have hrelVel : Continuous (fun p : Phase × Phase => relVel Φ r s p.1 p.2) :=
    (continuous_snd.comp hΦ1).sub (continuous_snd.comp hΦ2)
  have hχB : Measurable (fun p : Phase × Phase => χ (‖relPos Φ r s p.1 p.2‖ / B)) :=
    (continuous_cut hχ hB).measurable.comp hrelPos.measurable
  have hχc : Measurable (fun p : Phase × Phase => χ (‖relPos Φ r s p.1 p.2‖ / c)) :=
    (continuous_cut hχ hc).measurable.comp hrelPos.measurable
  have hχν : Measurable (fun p : Phase × Phase => χ (‖relVel Φ r s p.1 p.2‖ / nu)) :=
    (continuous_cut hχ hnu).measurable.comp hrelVel.measurable
  have hK : Measurable (fun p : Phase × Phase => rieszKernel α (relPos Φ r s p.1 p.2)) :=
    (pr_rieszKernel_measurable α).comp hrelPos.measurable
  have hfac : Measurable (fun p : Phase × Phase =>
      cutFactor χ B c nu (relPos Φ r s p.1 p.2) (relVel Φ r s p.1 p.2)) := by
    unfold cutFactor
    exact (hχB.sub hχc).mul (measurable_const.sub hχν)
  exact hfac.smul hK

lemma measurable_rawKernel_clamped {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) :
    Measurable (fun q : ℝ × (Phase × Phase) =>
      rawKernel α χ B c nu Φ (s + clamp01 L q.1) s q.2.1 q.2.2) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  -- joint continuity of the flow at time `s` composed with clamped time
  have hjoint := continuousOn_joint_flow_shifted hframe hsprof
  have htime : Continuous (fun q : ℝ × (Phase × Phase) => s + clamp01 L q.1) :=
    continuous_const.add ((continuous_clamp01 L).comp continuous_fst)
  have hinner : Continuous (fun q : ℝ × (Phase × Phase) =>
      (s + clamp01 L q.1, q.2.1)) :=
    htime.prodMk (continuous_fst.comp continuous_snd)
  have hinner2 : Continuous (fun q : ℝ × (Phase × Phase) =>
      (s + clamp01 L q.1, q.2.2)) :=
    htime.prodMk (continuous_snd.comp continuous_snd)
  have hmaps : ∀ q : ℝ × (Phase × Phase),
      (s + clamp01 L q.1, q.2.1) ∈ profileTimeInterval T ×ˢ (Set.univ : Set Phase) := by
    intro q
    have hcl := clamp01_mem hL0 q.1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hs.1, hcl.1]
    · linarith [hs.2, hcl.2, hL1]
  have hmaps2 : ∀ q : ℝ × (Phase × Phase),
      (s + clamp01 L q.1, q.2.2) ∈ profileTimeInterval T ×ˢ (Set.univ : Set Phase) := by
    intro q
    have hcl := clamp01_mem hL0 q.1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hs.1, hcl.1]
    · linarith [hs.2, hcl.2, hL1]
  have hflow1 : Continuous (fun q : ℝ × (Phase × Phase) =>
      Φ (s + clamp01 L q.1) s q.2.1) :=
    hjoint.comp_continuous hinner hmaps
  have hflow2 : Continuous (fun q : ℝ × (Phase × Phase) =>
      Φ (s + clamp01 L q.1) s q.2.2) :=
    hjoint.comp_continuous hinner2 hmaps2
  have hrelPos : Continuous (fun q : ℝ × (Phase × Phase) =>
      relPos Φ (s + clamp01 L q.1) s q.2.1 q.2.2) :=
    (continuous_fst.comp hflow1).sub (continuous_fst.comp hflow2)
  have hrelVel : Continuous (fun q : ℝ × (Phase × Phase) =>
      relVel Φ (s + clamp01 L q.1) s q.2.1 q.2.2) :=
    (continuous_snd.comp hflow1).sub (continuous_snd.comp hflow2)
  have hχB : Measurable (fun q : ℝ × (Phase × Phase) =>
      χ (‖relPos Φ (s + clamp01 L q.1) s q.2.1 q.2.2‖ / B)) :=
    (continuous_cut hχ hB).measurable.comp hrelPos.measurable
  have hχc : Measurable (fun q : ℝ × (Phase × Phase) =>
      χ (‖relPos Φ (s + clamp01 L q.1) s q.2.1 q.2.2‖ / c)) :=
    (continuous_cut hχ hc).measurable.comp hrelPos.measurable
  have hχν : Measurable (fun q : ℝ × (Phase × Phase) =>
      χ (‖relVel Φ (s + clamp01 L q.1) s q.2.1 q.2.2‖ / nu)) :=
    (continuous_cut hχ hnu).measurable.comp hrelVel.measurable
  have hK : Measurable (fun q : ℝ × (Phase × Phase) =>
      rieszKernel α (relPos Φ (s + clamp01 L q.1) s q.2.1 q.2.2)) :=
    (pr_rieszKernel_measurable α).comp hrelPos.measurable
  have hfac : Measurable (fun q : ℝ × (Phase × Phase) =>
      cutFactor χ B c nu (relPos Φ (s + clamp01 L q.1) s q.2.1 q.2.2)
        (relVel Φ (s + clamp01 L q.1) s q.2.1 q.2.2)) := by
    unfold cutFactor
    exact (hχB.sub hχc).mul (measurable_const.sub hχν)
  exact hfac.smul hK

/-! ## Uniform bound and integrability of the raw kernel -/

lemma norm_rawKernel_le_cpow {α : ℝ} (hα : 0 < α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (z z' : Phase) :
    ‖rawKernel α χ B c nu Φ r s z z'‖ ≤ c ^ (-α) := by
  set Y := relPos Φ r s z z'
  have hcpos : 0 < c ^ (-α) := Real.rpow_pos_of_pos hc _
  by_cases hle : ‖Y‖ ≤ c
  · have hzero : rawKernel α χ B c nu Φ r s z z' = 0 := by
      unfold rawKernel
      rw [cutFactor_eq_zero_of_le_c hχ hB hc hcB hle]
      simp
    rw [hzero, norm_zero]
    exact hcpos.le
  · by_cases hge : 2 * B ≤ ‖Y‖
    · have hzero : rawKernel α χ B c nu Φ r s z z' = 0 :=
        rawKernel_eq_zero_of_twoB_le hχ hB hc hnu hcB Φ r s z z' hge
      rw [hzero, norm_zero]
      exact hcpos.le
    · have hcr : c < ‖Y‖ := lt_of_not_ge hle
      have hpos : 0 < ‖Y‖ := lt_trans hc hcr
      have hne : Y ≠ 0 := norm_pos_iff.mp hpos
      unfold rawKernel
      rw [norm_smul, Real.norm_eq_abs]
      have hcut : |cutFactor χ B c nu Y (relVel Φ r s z z')| ≤ 1 :=
        cutFactor_abs_le_one hχ hB hc hnu hcB _ _
      calc |cutFactor χ B c nu Y (relVel Φ r s z z')| * ‖rieszKernel α Y‖
          ≤ 1 * ‖rieszKernel α Y‖ := mul_le_mul_of_nonneg_right hcut (norm_nonneg _)
        _ = ‖Y‖ ^ (-α) := by rw [one_mul, norm_rieszKernel α hne]
        _ ≤ c ^ (-α) := le_of_lt (Real.rpow_lt_rpow_of_neg hc hcr (by linarith))

lemma aeStronglyMeasurable_rawKernel_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (z : Phase) :
    AEStronglyMeasurable (fun w : Phase => rawKernel α χ B c nu Φ r s z w)
      (vlasovMeasure f s) := by
  have hm := measurable_rawKernel_fixed (α := α) (T := T) (f := f) hframe hr hs
    (χ := χ) hχ hB hc hnu
  exact ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

lemma aeStronglyMeasurable_rawKernel_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (w : Phase) :
    AEStronglyMeasurable (fun z : Phase => rawKernel α χ B c nu Φ r s z w)
      (vlasovMeasure f s) := by
  have hm := measurable_rawKernel_fixed (α := α) (T := T) (f := f) hframe hr hs
    (χ := χ) hχ hB hc hnu
  exact ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)

lemma integrable_rawKernel_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (hα : 0 < α)
    [IsFiniteMeasure (vlasovMeasure f s)] (z : Phase) :
    Integrable (fun w : Phase => rawKernel α χ B c nu Φ r s z w)
      (vlasovMeasure f s) := by
  have hmeas := aeStronglyMeasurable_rawKernel_row (α := α) (T := T) hframe hr hs hχ
    hB hc hnu (f := f) (z := z)
  refine Integrable.of_bound hmeas (c ^ (-α)) (Eventually.of_forall fun w => ?_)
  exact norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ r s z w

/-! ## Measurability of the centring and the centred kernel -/

lemma stronglyMeasurable_centring {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) :
    StronglyMeasurable (fun z : Phase => centring α f χ B c nu Φ r s z) := by
  have hm := measurable_rawKernel_fixed (α := α) (T := T) (f := f) hframe hr hs
    (χ := χ) hχ hB hc hnu
  have h := StronglyMeasurable.integral_prod_right'
    (f := fun p : Phase × Phase => rawKernel α χ B c nu Φ r s p.1 p.2)
    (ν := vlasovMeasure f s) hm.stronglyMeasurable
  simpa [centring] using h

lemma aeStronglyMeasurable_centredKernel_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (z : Phase) :
    AEStronglyMeasurable (fun w : Phase => centredKernel α f χ B c nu Φ r s z w)
      (vlasovMeasure f s) := by
  have hraw := aeStronglyMeasurable_rawKernel_row (α := α) (T := T) hframe hr hs hχ
    hB hc hnu (f := f) (z := z)
  have hsub : (fun w : Phase => centredKernel α f χ B c nu Φ r s z w) =
      fun w => rawKernel α χ B c nu Φ r s z w - centring α f χ B c nu Φ r s z := rfl
  rw [hsub]
  exact hraw.sub MeasureTheory.aestronglyMeasurable_const

lemma aeStronglyMeasurable_centredKernel_col {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (w : Phase) :
    AEStronglyMeasurable (fun z : Phase => centredKernel α f χ B c nu Φ r s z w)
      (vlasovMeasure f s) := by
  have hraw := aeStronglyMeasurable_rawKernel_col (α := α) (T := T) hframe hr hs (χ := χ)
    hχ hB hc hnu (f := f) (w := w)
  have hcen := stronglyMeasurable_centring (α := α) (T := T) (f := f) hframe hr hs
    (χ := χ) hχ hB hc hnu
  have hsub : (fun z : Phase => centredKernel α f χ B c nu Φ r s z w) =
      fun z => rawKernel α χ B c nu Φ r s z w - centring α f χ B c nu Φ r s z := rfl
  rw [hsub]
  exact hraw.sub hcen.aestronglyMeasurable

end RieszChaos.N2
