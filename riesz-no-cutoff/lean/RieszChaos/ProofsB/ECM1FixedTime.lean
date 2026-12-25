module

public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.ProofsB.ECM1SmoothKernel
public import RieszChaos.ProofsB.ECM1WeakChain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma m6_contOn_comp_cont {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {E : Type*} [TopologicalSpace E] {f : Y → E} {s : Set Y} {g : X → Y}
    (hf : ContinuousOn f s) (hg : Continuous g) (hmap : ∀ x, g x ∈ s) :
    Continuous (fun x => f (g x)) :=
  hf.comp_continuous hg hmap


/-- Fixed-time continuity of `fderiv (fderiv (f t))` from slice smoothness. -/
lemma m6_slice_fderiv2_cont {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => fderiv ℝ (fderiv ℝ (f t)) z) := by
  have h2 : ContDiff ℝ 2 (f t) :=
    (hf.regularity.slice_contDiff t ht).of_le (by simp)
  have hfd : ContDiff ℝ 1 (fderiv ℝ (f t)) :=
    h2.fderiv_right (m := 1) (by norm_num)
  exact hfd.continuous_fderiv one_ne_zero

/-- Fixed-time continuity of the derivative of `f t`. -/
lemma m6_slice_fderiv_cont {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => fderiv ℝ (f t) z) := by
  have h2 : ContDiff ℝ 2 (f t) :=
    (hf.regularity.slice_contDiff t ht).of_le (by simp)
  exact h2.continuous_fderiv (by norm_num)

/-- Fixed-time continuity of the velocity score. -/
lemma m6_velocityScore_cont_fixed {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => velocityScore f t z) := by
  have h := soft_velocityScore_continuousOn hf hT0
  have hcomp : ContinuousOn (fun z : Phase => velocityScore f t z) (univ : Set Phase) :=
    h.comp (f := fun z : Phase => (t, z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨ht, mem_univ _⟩)
  exact continuousOn_univ.mp hcomp

/-- Fixed-time continuity of the derivative of the velocity score. -/
lemma m6_rkScoreDeriv_cont_fixed {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun z : Phase => rkScoreDeriv f t z) := by
  have hpos : ∀ p : ℝ × Phase, p ∈ ({t} ×ˢ (univ : Set Phase)) → 0 < f p.1 p.2 := by
    intro p hp
    rw [Set.mem_prod] at hp
    have hp1 : p.1 = t := hp.1
    subst hp1
    exact SoftProfileCoulomb.positive_at hf ht p.2
  have hfc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      ({t} ×ˢ (univ : Set Phase)) := by
    have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (softTimeInterval T0 ×ˢ univ) :=
      hf.classical.contDiffOn.continuousOn
    refine hc.mono ?_
    intro p hp
    rw [Set.mem_prod] at hp ⊢
    have hp1 : p.1 = t := by simpa using hp.1
    rw [hp1]
    exact ⟨ht, mem_univ _⟩
  have hD : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      ({t} ×ˢ (univ : Set Phase)) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
        (softTimeInterval T0 ×ˢ univ) := soft_continuousOn_fderiv_slice hf.classical hT0
    refine h1.mono ?_
    intro p hp
    rw [Set.mem_prod] at hp ⊢
    have hp1 : p.1 = t := by simpa using hp.1
    rw [hp1]
    exact ⟨ht, mem_univ _⟩
  have hD2 : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      ({t} ×ˢ (univ : Set Phase)) := by
    have hc : Continuous (fun z : Phase => fderiv ℝ (fderiv ℝ (f t)) z) :=
      m6_slice_fderiv2_cont hf ht
    have hcont : Continuous (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f t)) p.2) :=
      hc.comp continuous_snd
    have hcomp : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f t)) p.2)
        ({t} ×ˢ (univ : Set Phase)) := hcont.continuousOn
    refine hcomp.congr (fun p hp => ?_)
    rw [Set.mem_prod] at hp
    have hp1 : p.1 = t := by simpa using hp.1
    rw [hp1]
  have h := rk_scoreDeriv_continuousOn hpos hfc hD hD2
  have hcomp : ContinuousOn (fun z : Phase => rkScoreDeriv f t z) (univ : Set Phase) :=
    h.comp (f := fun z : Phase => (t, z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun z _ => ⟨rfl, mem_univ _⟩)
  exact continuousOn_univ.mp hcomp

/-- Fixed-time continuity of the regularised pair kernel `G^R_t`. -/
lemma m6_rkG_cont_fixed {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase => rkG 2 χ R f t p) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hKc : Continuous (fun x : Pos => regularisedKernel 2 χ R x) := hK.continuous
  have hEc : Continuous (fun x : Pos => regularisedRieszField 2 χ R f t x) := by
    have h := ecm1_regField_continuousOn hf hT0 hχ hR
    have hcomp : ContinuousOn (fun x : Pos => regularisedRieszField 2 χ R f t x)
        (univ : Set Pos) :=
      h.comp (f := fun x : Pos => (t, x)) (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ _⟩)
    exact continuousOn_univ.mp hcomp
  have h1 : Continuous (fun p : Phase × Phase => regularisedKernel 2 χ R (p.1.1 - p.2.1)) :=
    hKc.comp (by fun_prop)
  have h2 : Continuous (fun p : Phase × Phase => regularisedRieszField 2 χ R f t p.1.1) :=
    hEc.comp (by fun_prop)
  exact h1.sub h2

/-- Fixed-time continuity of the phase derivative of the regularised pair kernel. -/
lemma m6_rkDG_cont_fixed {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase => rkDG 2 χ R f t p) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hKd : Continuous (fderiv ℝ (regularisedKernel 2 χ R)) :=
    hK.continuous_fderiv one_ne_zero
  have hDc : Continuous (fun x : Pos => rkFieldDeriv 2 χ R f t x) := by
    have h := ecm1_field_fderiv_continuousOn hf hT0 hχ hR
    have hcomp : ContinuousOn (fun x : Pos => rkFieldDeriv 2 χ R f t x) (univ : Set Pos) :=
      h.comp (f := fun x : Pos => (t, x)) (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ _⟩)
    exact continuousOn_univ.mp hcomp
  have h1 : Continuous (fun p : Phase × Phase =>
      (fderiv ℝ (regularisedKernel 2 χ R) (p.1.1 - p.2.1)).comp (rkL1 - rkL2)) := by
    exact (hKd.comp (by fun_prop : Continuous fun p : Phase × Phase => p.1.1 - p.2.1)).clm_comp
      continuous_const
  have h2 : Continuous (fun p : Phase × Phase =>
      (rkFieldDeriv 2 χ R f t p.1.1).comp rkL1) :=
    (hDc.comp (by fun_prop : Continuous fun p : Phase × Phase => p.1.1)).clm_comp continuous_const
  exact h1.sub h2

/-- Fixed-time continuity of the phase derivative of the physical kernel. -/
lemma m6_rkDg_cont_fixed {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    Continuous (fun p : Phase × Phase => rkDg 2 χ R f t p) := by
  refine continuousOn_univ.mp (rk_clm_continuousOn_of_apply
    (H := fun p : Phase × Phase => rkDg 2 χ R f t p) (s := univ) ?_)
  intro v
  rw [continuousOn_univ]
  have hψD := m6_rkScoreDeriv_cont_fixed hf hT0 ht
  have hG := m6_rkG_cont_fixed hf hT0 hχ hR ht
  have hψ := m6_velocityScore_cont_fixed hf hT0 ht
  have hDG := m6_rkDG_cont_fixed hf hT0 hχ hR ht
  have h1 : Continuous (fun p : Phase × Phase =>
      ⟪rkScoreDeriv f t p.1 v.1, rkG 2 χ R f t p⟫_ℝ) :=
    ((hψD.comp (by fun_prop : Continuous fun p : Phase × Phase => p.1)).clm_apply continuous_const).inner hG
  have h2 : Continuous (fun p : Phase × Phase =>
      ⟪velocityScore f t p.1, rkDG 2 χ R f t p v⟫_ℝ) :=
    (hψ.comp (by fun_prop : Continuous fun p : Phase × Phase => p.1)).inner
      (hDG.clm_apply continuous_const)
  exact (h1.add h2).congr (fun p => (rk_rkDg_apply 2 χ R f t p v).symm)

/-- Fixed-time `C¹` regularity in phase of the regularised pulled-back kernel. -/
theorem m6_family_contDiff_fixed {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun q : Phase × Phase =>
      regularisedPulledBackKernel 2 χ R f Φ t q.1 q.2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun q => (ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR ht q).differentiableAt, ?_⟩
  have he : (fun q : Phase × Phase => fderiv ℝ (fun q' : Phase × Phase =>
      regularisedPulledBackKernel 2 χ R f Φ t q'.1 q'.2) q)
      = fun q => (rkDg 2 χ R f t (Φ t 0 q.1, Φ t 0 q.2)).comp (rkFlowPair Φ t q) := by
    funext q
    exact (ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR ht q).fderiv
  change Continuous (fun q : Phase × Phase => fderiv ℝ (fun q' : Phase × Phase =>
    regularisedPulledBackKernel 2 χ R f Φ t q'.1 q'.2) q)
  rw [he]
  have hpair : Continuous (fun q : Phase × Phase => (Φ t 0 q.1, Φ t 0 q.2)) := by
    have hc1 : Continuous (fun w : Phase => Φ t 0 w) :=
      (ecm1_flow_contDiff hΦ ht).continuous
    exact (hc1.comp continuous_fst).prodMk (hc1.comp continuous_snd)
  have hDg : Continuous (fun p : Phase × Phase => rkDg 2 χ R f t p) :=
    m6_rkDg_cont_fixed hf hT0 hχ hR ht
  have hflow : Continuous (fun q : Phase × Phase => rkFlowPair Φ t q) := by
    have h := ecm1_flowPair_continuousOn hf hΦ hT0
    have hcomp : ContinuousOn (fun q : Phase × Phase => rkFlowPair Φ t q) (univ : Set (Phase × Phase)) :=
      h.comp (f := fun q : Phase × Phase => (t, q)) (continuous_const.prodMk continuous_id).continuousOn
        (fun q _ => ⟨ht, mem_univ _⟩)
    exact continuousOn_univ.mp hcomp
  exact (hDg.comp hpair).clm_comp hflow

/-- Uniform-in-time bound on the phase derivative of the regularised
pulled-back kernel. -/
theorem m6_family_fderiv_bound_uniform {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ softTimeInterval T0, ∀ q : Phase × Phase,
      ‖fderiv ℝ (fun q' : Phase × Phase =>
        regularisedPulledBackKernel 2 χ R f Φ t q'.1 q'.2) q‖ ≤ D := by
  obtain ⟨C, hC0, hC⟩ := ecm1_rkDg_norm_le hf hΦ hT0 hχ hR
  obtain ⟨M, hM0, hM⟩ := ecm1_flowPair_norm_le hf hΦ hT0
  refine ⟨C * M, mul_nonneg hC0 hM0, fun t ht q => ?_⟩
  rw [(ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR ht q).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hC t ht _) (hM t ht q) (norm_nonneg _) hC0)

/-- The clamped regularised pulled-back kernel is a weak global kernel. -/
theorem m6W {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    WKernel (vlasovMeasure f 0)
      (fun r z z' => regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z') := by
  have hmem : ∀ r, kpProj 0 T0 r ∈ softTimeInterval T0 := fun r =>
    ⟨kpProj_mem hT0.le r |>.1, kpProj_mem hT0.le r |>.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × (Phase × Phase) =>
        (kpProj 0 T0 p.1, p.2)) :=
      ((kpProj_continuous 0 T0).comp continuous_fst).prodMk continuous_snd
    have h := m6_contOn_comp_cont (f := fun P : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ R f Φ P.1 P.2.1 P.2.2)
      (ecm1_family_cont hf hΦ hT0 hχ hR) hc
      (fun p => ⟨hmem p.1, mem_univ _⟩)
    exact h
  · obtain ⟨M, hM0, hM⟩ := ecm1_regPulled_bound hf hΦ hT0 hχ hR
    exact ⟨M, hM0, fun r z z' => hM (kpProj 0 T0 r) (hmem r) z z'⟩
  · intro r
    exact m6_family_contDiff_fixed hf hΦ hT0 hχ hR (hmem r)
  · obtain ⟨D, hD0, hD⟩ := m6_family_fderiv_bound_uniform hf hΦ hT0 hχ hR
    refine ⟨D, hD0, fun r q => ?_⟩
    simpa only using hD (kpProj 0 T0 r) (hmem r) q
  · intro r
    exact ecm1_family_centred hf hΦ hT0 hχ hR (hmem r)

end RieszChaos.ProofsB.M6
