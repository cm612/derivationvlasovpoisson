module

public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.FinalProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Dominated continuity of a parametric integral against a finite measure on `Phase`, for a
family bounded by a constant on `S`, a.e.-strongly measurable on `S` and pointwise continuous
in the parameter. -/
lemma ecw_dct_contWithin {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {μ : Measure Phase}
    [IsFiniteMeasure μ] {S : Set X} {x0 : X} (G : X → Phase → ℝ) {C : ℝ}
    (hG : ∀ x ∈ S, ∀ w, |G x w| ≤ C) (hGm : ∀ x ∈ S, AEStronglyMeasurable (G x) μ)
    (hGc : ∀ w, ContinuousWithinAt (fun x => G x w) S x0) :
    ContinuousWithinAt (fun x => ∫ w, G x w ∂μ) S x0 := by
  refine continuousWithinAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hGm x hx
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ae_of_all _ (fun w => by rw [Real.norm_eq_abs]; exact hG x hx w)
  · exact ae_of_all _ hGc

set_option maxHeartbeats 800000 in
/-- Joint continuity of the regularised pulled-back kernel in `(t, z, z')` on the soft box
(the joint version of `ecm1_regPulled_continuousOn_time`). -/
theorem ecw_regPulled_joint {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Phase × Phase =>
        regularisedPulledBackKernel 2 χ R f Φ p.1 p.2.1 p.2.2)
      (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) := by
  set S := softTimeInterval T0 ×ˢ (univ ×ˢ univ : Set (Phase × Phase)) with hSdef
  have hΦc : ContinuousOn (fun q : ℝ × Phase => Φ q.1 0 q.2)
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    hΦ.contDiffOn.continuousOn
  have hm1 : Continuous (fun p : ℝ × Phase × Phase => ((p.1, p.2.1) : ℝ × Phase)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hm2 : Continuous (fun p : ℝ × Phase × Phase => ((p.1, p.2.2) : ℝ × Phase)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hz1 : ContinuousOn (fun p : ℝ × Phase × Phase => Φ p.1 0 p.2.1) S :=
    hΦc.comp (s := S) hm1.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hz2 : ContinuousOn (fun p : ℝ × Phase × Phase => Φ p.1 0 p.2.2) S :=
    hΦc.comp (s := S) hm2.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hΦ1 : ContinuousOn (fun p : ℝ × Phase × Phase => (Φ p.1 0 p.2.1).1) S :=
    continuous_fst.comp_continuousOn hz1
  have hΦ2 : ContinuousOn (fun p : ℝ × Phase × Phase => (Φ p.1 0 p.2.2).1) S :=
    continuous_fst.comp_continuousOn hz2
  have hmapS : ContinuousOn (fun p : ℝ × Phase × Phase =>
      ((p.1, Φ p.1 0 p.2.1) : ℝ × Phase)) S :=
    continuous_fst.continuousOn.prodMk hz1
  have hsc : ContinuousOn (fun p : ℝ × Phase × Phase => velocityScore f p.1 (Φ p.1 0 p.2.1)) S :=
    (soft_velocityScore_continuousOn hf hT0).comp (s := S) hmapS (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK : ContinuousOn (fun p : ℝ × Phase × Phase =>
      regularisedKernel 2 χ R ((Φ p.1 0 p.2.1).1 - (Φ p.1 0 p.2.2).1)) S :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hΦ1.sub hΦ2)
  have hmapE : ContinuousOn (fun p : ℝ × Phase × Phase =>
      ((p.1, (Φ p.1 0 p.2.1).1) : ℝ × Pos)) S :=
    continuous_fst.continuousOn.prodMk hΦ1
  have hE : ContinuousOn (fun p : ℝ × Phase × Phase =>
      regularisedRieszField 2 χ R f p.1 (Φ p.1 0 p.2.1).1) S :=
    (ecm1_regField_continuousOn hf hT0 hχ hR).comp (s := S) hmapE (fun p hp => ⟨hp.1, mem_univ _⟩)
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel position
  exact hsc.inner (hK.sub hE)


set_option maxHeartbeats 800000 in
/-- Measurability of a regularised pulled-back kernel slice in the phase variable. -/
lemma ecw_slice_meas {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (y : Phase) :
    Measurable (fun w : Phase => regularisedPulledBackKernel 2 χ R f Φ s w y) :=
  Measurable.of_uncurry_right (m14_reg_pulled_measurable hf hΦ hT0 hχ hR hs)

set_option maxHeartbeats 800000 in
/-- Uniform bound on the regularised difference kernel `T^a - T^d` at all initial times. -/
lemma ecw_Qdiff_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ s ∈ softTimeInterval T0, ∀ w y : Phase,
      |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s w y -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s w y| ≤ Cq := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hT0 : 0 < T0 := D.base.hT0
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ hT0 hχ ha
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ hT0 hχ hd
  refine ⟨Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
    Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)),
    add_nonneg (mul_nonneg hBa0 (add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg ha.le _)))
      (mul_nonneg hBd0 (add_nonneg (Real.rpow_nonneg hd.le _) (Real.rpow_nonneg hd.le _))), ?_⟩
  intro s hs w y
  have h1 := hBa s hs w y
  have h2 := hBd s hs w y
  have h3 := abs_sub (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s w y)
    (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s w y)
  linarith

set_option maxHeartbeats 800000 in
/-- Joint continuity of the regularised difference kernel `T^a - T^d` in `(s, w, y)`. -/
lemma ecw_Qdiff_joint {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (fun p : ℝ × Phase × Phase =>
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 p.2.1 p.2.2 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ p.1 p.2.1 p.2.2)
      (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hT0 : 0 < T0 := D.base.hT0
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  exact (ecw_regPulled_joint hf hΦ hT0 hχ ha).sub (ecw_regPulled_joint hf hΦ hT0 hχ hd)

set_option maxHeartbeats 800000 in
/-- Slices of the physical kernel are continuous in the parameter `(s, x, y)`. -/
lemma ecw_Pk_slice_left {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht : t ∈ softTimeInterval T0) (w : Phase) :
    ContinuousOn (fun p : ℝ × Phase × Phase => D.ops.Pkernel N p.1 t p.2.1 w)
      (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) := by
  have hmap : Continuous (fun p : ℝ × Phase × Phase =>
      (((p.1, t) : ℝ × ℝ), ((p.2.1, w) : Phase × Phase))) :=
    (continuous_fst.prodMk continuous_const).prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_const)
  exact (D.ops.Pkernel_joint_continuous N).comp (s := softTimeInterval T0 ×ˢ (univ ×ˢ univ))
    hmap.continuousOn (fun p hp => ⟨⟨hp.1, ht⟩, mem_univ _⟩)

set_option maxHeartbeats 800000 in
/-- Slices of the physical kernel are continuous in the parameter `(s, x, y)` (second slot). -/
lemma ecw_Pk_slice_right {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {t : ℝ} (ht : t ∈ softTimeInterval T0) (w : Phase) :
    ContinuousOn (fun p : ℝ × Phase × Phase => D.ops.Pkernel N p.1 t w p.2.2)
      (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) := by
  have hmap : Continuous (fun p : ℝ × Phase × Phase =>
      (((p.1, t) : ℝ × ℝ), ((w, p.2.2) : Phase × Phase))) :=
    (continuous_fst.prodMk continuous_const).prodMk
      ((continuous_const).prodMk (continuous_snd.comp continuous_snd))
  exact (D.ops.Pkernel_joint_continuous N).comp (s := softTimeInterval T0 ×ˢ (univ ×ˢ univ))
    hmap.continuousOn (fun p hp => ⟨⟨hp.1, ht⟩, mem_univ _⟩)

set_option maxHeartbeats 800000 in
/-- First summand `∫ P_{s,t}(x,w) (T^a - T^d)(w,y) dμ_0(w)` of the projection kernel is
jointly continuous in `(s, x, y)`. -/
theorem ecw_proj_partA {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (fun p : ℝ × Phase × Phase => ∫ w, D.ops.Pkernel N p.1 t p.2.1 w *
        (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 w p.2.2 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ p.1 w p.2.2)
        ∂(vlasovMeasure f 0))
      (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hT0 : 0 < T0 := D.base.hT0
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cq, hCq0, hQb⟩ := ecw_Qdiff_bound D hN
  have hQj := ecw_Qdiff_joint D hN
  intro p0 hp0
  refine ecw_dct_contWithin (μ := vlasovMeasure f 0) (x0 := p0)
    (S := softTimeInterval T0 ×ˢ (univ ×ˢ univ))
    (fun p w => D.ops.Pkernel N p.1 t p.2.1 w *
        (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 w p.2.2 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ p.1 w p.2.2))
    (C := CP / softCutoffScale σ N * Cq) ?_ ?_ ?_
  · intro p hp w
    rw [abs_mul]
    exact mul_le_mul (hCP N hN p.1 hp.1 t ht p.2.1 w) (hQb p.1 hp.1 w p.2.2) (abs_nonneg _)
      (div_nonneg hCP0 hd.le)
  · intro p hp
    have hc := D.ops.Pkernel_phase_contDiff N p.1 hp.1 t ht
    have hm1 : Measurable (fun w : Phase => D.ops.Pkernel N p.1 t p.2.1 w) :=
      hc.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    have hm2 : Measurable (fun w : Phase =>
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 w p.2.2 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ p.1 w p.2.2) :=
      (ecw_slice_meas hf hΦ hT0 hχ ha hp.1 p.2.2).sub (ecw_slice_meas hf hΦ hT0 hχ hd hp.1 p.2.2)
    exact (hm1.mul hm2).aestronglyMeasurable
  · intro w
    have hmapW : Continuous (fun p : ℝ × Phase × Phase => ((p.1, w, p.2.2) : ℝ × Phase × Phase)) :=
      continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))
    have hQw := hQj.comp (s := softTimeInterval T0 ×ˢ (univ ×ˢ univ)) hmapW.continuousOn
      (fun p hp => ⟨hp.1, mem_univ _, mem_univ _⟩)
    exact ((ecw_Pk_slice_left D N ht w) p0 hp0).mul (hQw p0 hp0)

set_option maxHeartbeats 800000 in
/-- Second summand `∫ (T^a - T^d)(w,x) P_{s,t}(w,y) dμ_0(w)` of the projection kernel is
jointly continuous in `(s, x, y)`. -/
theorem ecw_proj_partB {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (fun p : ℝ × Phase × Phase => ∫ w,
        (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 w p.2.1 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ p.1 w p.2.1) *
        D.ops.Pkernel N p.1 t w p.2.2 ∂(vlasovMeasure f 0))
      (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hT0 : 0 < T0 := D.base.hT0
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Cq, hCq0, hQb⟩ := ecw_Qdiff_bound D hN
  have hQj := ecw_Qdiff_joint D hN
  intro p0 hp0
  refine ecw_dct_contWithin (μ := vlasovMeasure f 0) (x0 := p0)
    (S := softTimeInterval T0 ×ˢ (univ ×ˢ univ))
    (fun p w => (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 w p.2.1 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ p.1 w p.2.1) *
        D.ops.Pkernel N p.1 t w p.2.2)
    (C := Cq * (CP / softCutoffScale σ N)) ?_ ?_ ?_
  · intro p hp w
    rw [abs_mul]
    exact mul_le_mul (hQb p.1 hp.1 w p.2.1) (hCP N hN p.1 hp.1 t ht w p.2.2) (abs_nonneg _) hCq0
  · intro p hp
    have hc := D.ops.Pkernel_phase_contDiff N p.1 hp.1 t ht
    have hm2 : Measurable (fun w : Phase => D.ops.Pkernel N p.1 t w p.2.2) :=
      hc.continuous.measurable.comp (measurable_id.prodMk measurable_const)
    have hm1 : Measurable (fun w : Phase =>
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ p.1 w p.2.1 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ p.1 w p.2.1) :=
      (ecw_slice_meas hf hΦ hT0 hχ ha hp.1 p.2.1).sub (ecw_slice_meas hf hΦ hT0 hχ hd hp.1 p.2.1)
    exact (hm1.mul hm2).aestronglyMeasurable
  · intro w
    have hmapW : Continuous (fun p : ℝ × Phase × Phase => ((p.1, w, p.2.1) : ℝ × Phase × Phase)) :=
      continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))
    have hQw := hQj.comp (s := softTimeInterval T0 ×ˢ (univ ×ˢ univ)) hmapW.continuousOn
      (fun p hp => ⟨hp.1, mem_univ _, mem_univ _⟩)
    exact (hQw p0 hp0).mul ((ecw_Pk_slice_right D N ht w) p0 hp0)

set_option maxHeartbeats 800000 in
/-- Joint continuity of the projection kernel in the initial time and the two phase points,
for a fixed terminal time in the soft interval. -/
theorem ecw_proj_joint {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (fun p : ℝ × Phase × Phase => exactCoulombProjectionKernel D N p.1 t p.2.1 p.2.2)
      (softTimeInterval T0 ×ˢ (univ ×ˢ univ)) := by
  refine ((ecw_proj_partA D hN ht).add (ecw_proj_partB D hN ht)).congr (fun p _ => ?_)
  rfl

end RieszChaos.ProofsB
