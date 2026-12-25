module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.ShellTime
public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.ProofsB.SoftCrossBound
public import RieszChaos.ProofsB.E3.SoftGradF

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-! ## Product-measure visit bounds from the fixed-basepoint bounds -/

lemma prod_measure_le_of_sections {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) {C : ℝ}
    (hsec : ∀ z : Phase, μ {z' | (z, z') ∈ S} ≤ ENNReal.ofReal C) :
    (μ.prod μ) S ≤ ENNReal.ofReal C := by
  rw [Measure.prod_apply hS]
  calc ∫⁻ z, μ (Prod.mk z ⁻¹' S) ∂μ ≤ ∫⁻ z, ENNReal.ofReal C ∂μ :=
        lintegral_mono fun z => hsec z
    _ = ENNReal.ofReal C := by rw [lintegral_const]; simp

lemma measurableSet_ballSet_soft (hframe : SoftVlasovFrameFields T0 f Φ) {v : ℝ}
    (hv : v ∈ softTimeInterval T0) (a : ℝ) :
    MeasurableSet (ballSet Φ a v) :=
  (relDistance_continuous_soft hframe hv).measurable measurableSet_Iic

lemma ballSet_measurable_relative {v : ℝ}
    (hcont : Continuous (fun p : Phase × Phase => relDistance Φ v p)) (a : ℝ) :
    MeasurableSet (ballSet Φ a v) :=
  hcont.measurable measurableSet_Iic

lemma prod_ballSet_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (hframe : SoftVlasovFrameFields T0 f Φ)
    {Cb : ℝ}
    (hCb : ∀ r ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → ∀ z : Phase,
      μ {z' : Phase | relDistance Φ r (z, z') ≤ a} ≤
        ENNReal.ofReal (Cb * a ^ 3)) :
    ∀ v ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a →
      (μ.prod μ) (ballSet Φ a v) ≤ ENNReal.ofReal (Cb * a ^ 3) := by
  intro v hv a ha
  refine prod_measure_le_of_sections (measurableSet_ballSet_soft hframe hv a) ?_
  intro z
  have h := hCb v hv a ha z
  simpa [ballSet] using h

lemma prod_ballSet_inter_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (hframe : SoftVlasovFrameFields T0 f Φ)
    {Cc : ℝ}
    (hCc : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → ∀ z : Phase,
        μ {z' : Phase | relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3))) :
    ∀ v ∈ softTimeInterval T0, ∀ v' ∈ softTimeInterval T0,
      ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b →
        (μ.prod μ) (ballSet Φ a v ∩ ballSet Φ b v') ≤
          ENNReal.ofReal (Cc * min (a ^ 3) (b ^ 3)) := by
  intro v hv v' hv' a ha b hb
  have hS : MeasurableSet (ballSet Φ a v ∩ ballSet Φ b v') :=
    (measurableSet_ballSet_soft hframe hv a).inter (measurableSet_ballSet_soft hframe hv' b)
  refine prod_measure_le_of_sections hS ?_
  intro z
  have h := hCc v hv v' hv' a ha b hb z
  simpa [ballSet] using h

lemma prod_ballSet_inter_le_ratio {μ : Measure Phase} [IsProbabilityMeasure μ]
    (hframe : SoftVlasovFrameFields T0 f Φ) (L : ℝ)
    {Cr : ℝ}
    (hCr : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      r ≠ r' → L * |r' - r| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ z : Phase,
        μ {z' : Phase | relDistance Φ r (z, z') ≤ a ∧ relDistance Φ r' (z, z') ≤ b} ≤
          ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |r' - r| ^ 3))) :
    ∀ v ∈ softTimeInterval T0, ∀ v' ∈ softTimeInterval T0,
      v ≠ v' → L * |v' - v| ^ 2 ≤ 1 →
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ b : ℝ, 0 < b → b ≤ 1 →
        (μ.prod μ) (ballSet Φ a v ∩ ballSet Φ b v') ≤
          ENNReal.ofReal (Cr * (a ^ 3 * b ^ 3 / |v' - v| ^ 3)) := by
  intro v hv v' hv' hne hshort a ha ha1 b hb hb1
  have hS : MeasurableSet (ballSet Φ a v ∩ ballSet Φ b v') :=
    (measurableSet_ballSet_soft hframe hv a).inter (measurableSet_ballSet_soft hframe hv' b)
  refine prod_measure_le_of_sections hS ?_
  intro z
  have h := hCr v hv v' hv' hne hshort a ha ha1 b hb hb1 z
  simpa [ballSet] using h

/-! ## Joint measurability of the shell visit set -/

lemma measurableSet_continuousOn_preimage {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y] {s : Set X} (hs : MeasurableSet s)
    {g : X → Y} (hg : ContinuousOn g s) {B : Set Y} (hB : MeasurableSet B) :
    MeasurableSet (s ∩ g ⁻¹' B) := by
  let g' : s → Y := s.domRestrict g
  have hg' : Continuous g' := hg.restrict
  have hpre : MeasurableSet (g' ⁻¹' B) := hg'.measurable hB
  have himg : MeasurableSet (Subtype.val '' (g' ⁻¹' B)) := hs.subtype_image hpre
  have heq : Subtype.val '' (g' ⁻¹' B) = s ∩ g ⁻¹' B := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨hx, hfx⟩; exact ⟨⟨x, hx⟩, hfx, rfl⟩
  rwa [heq] at himg

lemma relDistance_joint_continuousOn (hframe : SoftVlasovFrameFields T0 f Φ) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
  set S : Set (ℝ × (Phase × Phase)) :=
    softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase)) with hSdef
  have hΦc : ContinuousOn (fun q : ℝ × Phase => Φ q.1 0 q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := hframe.contDiffOn.continuousOn
  have hfst1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.1) : ℝ × Phase)) S := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact continuous_fst.continuousOn
    · exact (continuous_fst.comp continuous_snd).continuousOn
  have hfst2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.2) : ℝ × Phase)) S := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact continuous_fst.continuousOn
    · exact (continuous_snd.comp continuous_snd).continuousOn
  have h1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1) S :=
    ContinuousOn.comp hΦc hfst1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.2) S :=
    ContinuousOn.comp hΦc hfst2 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hpos : Continuous (fun z : Phase => position z) := by
    simpa [position] using (continuous_fst : Continuous (Prod.fst : Phase → Pos))
  have c1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.1)) S :=
    Continuous.comp_continuousOn hpos h1
  have c2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.2)) S :=
    Continuous.comp_continuousOn hpos h2
  have hsub := c1.sub c2
  have hsub' : ContinuousOn ((fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.1)) -
      (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.2))) S := hsub
  have hnorm0 : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      ‖((fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.1)) -
        (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.2))) q‖) S :=
    Continuous.comp_continuousOn (continuous_norm : Continuous fun x : Pos => ‖x‖) hsub'
  refine hnorm0.congr fun q _ => ?_
  simp only [Pi.sub_apply]
  rfl


lemma rawGradKernel_nonneg (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (v : ℝ) (z z' : Phase) :
    0 ≤ rawGradKernel χ d f Φ v z z' := by
  unfold rawGradKernel
  exact add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma rawGradShell_nonneg (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a v : ℝ) (z z' : Phase) :
    0 ≤ rawGradShell χ d f Φ a v z z' := by
  unfold rawGradShell rawGradKernel
  by_cases h : (z, z') ∈ shellSet Φ a v
  · simp [Set.indicator, h, add_nonneg]
  · simp [Set.indicator, h]

lemma rpow_three_halves_eq {a : ℝ} (ha : 0 < a) :
    a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    Real.sqrt_eq_rpow]

lemma sqrt_rpow_neg_three {a : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ (-3 : ℝ)) = (a * Real.sqrt a)⁻¹ := by
  have h1 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
  have hsq : (a * Real.sqrt a) ^ 2 = a ^ 3 := by
    rw [mul_pow, Real.sq_sqrt ha.le]; ring
  rw [h1, Real.sqrt_inv]
  congr 1
  rw [← hsq, Real.sqrt_sq (by positivity)]

lemma shellSet_subset_ballSet (Φ : ℝ → ℝ → Phase → Phase) (a v : ℝ) :
    shellSet Φ a v ⊆ ballSet Φ a v := by
  intro p hp
  exact hp.2

lemma shellSet_joint_measurable (hframe : SoftVlasovFrameFields T0 f Φ) (a : ℝ)
    (a0 b0 : ℝ) (ha0 : 0 ≤ a0) (hbT : b0 ≤ T0) :
    MeasurableSet {q : ℝ × (Phase × Phase) |
      q.1 ∈ Set.Icc a0 b0 ∧ q.2 ∈ shellSet Φ a q.1} := by
  have hS : MeasurableSet (Set.Icc a0 b0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hsub : Set.Icc a0 b0 ×ˢ (Set.univ : Set (Phase × Phase)) ⊆
      softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase)) :=
    Set.prod_mono (fun v hv => ⟨le_trans ha0 hv.1, le_trans hv.2 hbT⟩) subset_rfl
  have hcont : ContinuousOn (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2)
      (Set.Icc a0 b0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (relDistance_joint_continuousOn hframe).mono hsub
  have hB : MeasurableSet {x : ℝ | a / 2 < x ∧ x ≤ a} := measurableSet_Ioi.inter measurableSet_Iic
  have hpre := measurableSet_continuousOn_preimage hS hcont hB
  have heq : Set.Icc a0 b0 ×ˢ (Set.univ : Set (Phase × Phase)) ∩
      (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2) ⁻¹' {x : ℝ | a / 2 < x ∧ x ≤ a} =
      {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Icc a0 b0 ∧ q.2 ∈ shellSet Φ a q.1} := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage,
      Set.mem_setOf_eq, shellSet]
  rwa [heq] at hpre

set_option maxHeartbeats 790000 in
/-- Conditional short-interval shell bound: given the pointwise shell gradient
bound `rawGradKernel ≤ M a^{-3}` and the measurability/continuity inputs, the
time-integrated shell gradient kernel has HS norm `≤ C M min(√Δ/a, Δ a^{-3/2})`. -/
theorem eq_softgrad_shell_short
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∀ (L : ℝ), 0 ≤ L →
      (∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (a : ℝ), 0 < a → d ≤ a → a ≤ 1 →
      ∀ (a0 b0 : ℝ), 0 ≤ a0 → b0 ≤ T0 → a0 ≤ b0 → L * (b0 - a0) ^ 2 ≤ 1 →
      ∀ (M : ℝ), 0 ≤ M →
      (∀ v ∈ Set.Icc a0 b0, ∀ z z' : Phase,
        rawGradKernel χ d f Φ v z z' ≤ M * a ^ (-3 : ℝ)) →
      (∀ v ∈ Set.Icc a0 b0, AEStronglyMeasurable
        (Function.uncurry (fun z z' => rawGradShell χ d f Φ a v z z'))
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) →
      AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
        rawGradShell χ d f Φ a q.1 q.2.1 q.2.2)
        ((volume.restrict (Set.uIoc a0 b0)).prod
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) →
      (∀ p : Phase × Phase, ContinuousOn (fun v : ℝ =>
        rawGradShell χ d f Φ a v p.1 p.2) (Set.Icc a0 b0)) →
        IsHilbertSchmidtKernel (vlasovMeasure f 0)
            (timeIntegratedKernel (fun v z z' => rawGradShell χ d f Φ a v z z') a0 b0) ∧
          kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (fun v z z' => rawGradShell χ d f Φ a v z z') a0 b0) ≤
            C * M * min (Real.sqrt (b0 - a0) / a)
              ((b0 - a0) / a ^ (3 / 2 : ℝ)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  intro L hL0 hTaylor
  obtain ⟨Cb, Cc, Cr, hCb0, hCc0, hCr0, hCb, hCc, hCr⟩ :=
    SoftGrad.fixed_z_visit_bounds hf hframe L hL0 hTaylor
  set CV : ℝ := max (max Cb Cc) Cr with hCVdef
  have hCV0 : 0 ≤ CV := le_trans (le_trans hCb0 (le_max_left _ _)) (le_max_left _ _)
  have hCb_le : Cb ≤ CV := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCc_le : Cc ≤ CV := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCr_le : Cr ≤ CV := le_max_right _ _
  refine ⟨Real.sqrt (3 * CV) + 1, by positivity, ?_⟩
  intro d hd0 hd1 a ha had ha1 a0 b0 ha0 hbT hab hshort M hM0 hpoint hmeas_s hmeas_j hcont_p
  set μ : Measure Phase := vlasovMeasure f 0 with hμdef
  set ν : Measure (Phase × Phase) := μ.prod μ with hνdef
  set Δ : ℝ := b0 - a0 with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hab
  set Mbound : ℝ := M * a ^ (-3 : ℝ) with hMbounddef
  have hMbound0 : 0 ≤ Mbound := mul_nonneg hM0 (Real.rpow_nonneg ha.le _)
  let K : ℝ → Phase → Phase → ℝ := fun v z z' => rawGradShell χ d f Φ a v z z'
  have hK_nonneg : ∀ v z z', 0 ≤ K v z z' := fun v z z' => rawGradShell_nonneg χ d f Φ a v z z'
  have hK_abs : ∀ v ∈ Set.Icc a0 b0, ∀ p : Phase × Phase, |K v p.1 p.2| ≤ Mbound := by
    intro v hv p
    have hp : rawGradKernel χ d f Φ v p.1 p.2 ≤ Mbound := by
      simpa [Mbound] using hpoint v hv p.1 p.2
    dsimp only [K, rawGradShell]
    by_cases h : (p.1, p.2) ∈ shellSet Φ a v
    · rw [Set.indicator_of_mem h, abs_of_nonneg (rawGradKernel_nonneg χ d f Φ v p.1 p.2)]
      exact hp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact hMbound0
  have hK_ind : ∀ v ∈ Set.Icc a0 b0, ∀ p : Phase × Phase,
      |K v p.1 p.2| ≤ Mbound * (shellSet Φ a v).indicator (fun _ => (1 : ℝ)) p := by
    intro v hv p
    have hp : rawGradKernel χ d f Φ v p.1 p.2 ≤ Mbound := by
      simpa [Mbound] using hpoint v hv p.1 p.2
    dsimp only [K, rawGradShell]
    by_cases h : (p.1, p.2) ∈ shellSet Φ a v
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        abs_of_nonneg (rawGradKernel_nonneg χ d f Φ v p.1 p.2), mul_one]
      exact hp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, abs_zero, mul_zero]
  -- short-interval two-time branch
  let E : ℝ → Set (Phase × Phase) := fun s =>
    if s ∈ Set.Icc a0 b0 then shellSet Φ a s else ∅
  have hE_shell : ∀ s ∈ Set.Icc a0 b0, E s = shellSet Φ a s := by
    intro s hs; dsimp only [E]; rw [if_pos hs]
  have hEmes : ∀ s ∈ Set.Icc a0 b0, MeasurableSet (E s) := by
    intro s hs
    rw [hE_shell s hs]
    exact measurableSet_shellSet_soft hframe
      ⟨le_trans ha0 hs.1, le_trans hs.2 hbT⟩ a
  have hEjoint : MeasurableSet {q : ℝ × (Phase × Phase) | q.2 ∈ E q.1} := by
    have heq : {q : ℝ × (Phase × Phase) | q.2 ∈ E q.1} =
        {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Icc a0 b0 ∧ q.2 ∈ shellSet Φ a q.1} := by
      ext q
      dsimp only [E]
      by_cases h : q.1 ∈ Set.Icc a0 b0 <;> simp [h]
    rw [heq]
    exact shellSet_joint_measurable hframe a a0 b0 ha0 hbT
  have hone : ∀ s ∈ Set.Icc a0 b0, ν (E s) ≤ ENNReal.ofReal (CV * a ^ 3) := by
    intro s hs
    rw [hE_shell s hs]
    have h1 : ν (shellSet Φ a s) ≤ ν (ballSet Φ a s) :=
      measure_mono (shellSet_subset_ballSet Φ a s)
    have h2 : ν (ballSet Φ a s) ≤ ENNReal.ofReal (Cb * a ^ 3) :=
      prod_ballSet_le hframe hCb s ⟨le_trans ha0 hs.1, le_trans hs.2 hbT⟩ a ha
    refine h1.trans (h2.trans ?_)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCb_le (pow_nonneg ha.le 3))
  have htwo : ∀ s ∈ Set.Icc a0 b0, ∀ s' ∈ Set.Icc a0 b0, s ≠ s' →
      ν (E s ∩ E s') ≤ ENNReal.ofReal (CV * min (a ^ 3) (a ^ 6 / |s - s'| ^ 3)) := by
    intro s hs s' hs' hne
    rw [hE_shell s hs, hE_shell s' hs']
    have hsub : shellSet Φ a s ∩ shellSet Φ a s' ⊆
        ballSet Φ a s ∩ ballSet Φ a s' :=
      Set.inter_subset_inter (shellSet_subset_ballSet Φ a s) (shellSet_subset_ballSet Φ a s')
    have hmono := measure_mono (μ := ν) hsub
    set Δ' : ℝ := |s - s'| with hDdef
    have hΔ'pos : 0 < Δ' := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hΔ'le : Δ' ≤ Δ := by
      rw [hDdef, abs_le]
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2, hΔdef]
    have hΔ'L : L * Δ' ^ 2 ≤ 1 := by
      have hsq : Δ' ^ 2 ≤ Δ ^ 2 := by nlinarith [hΔ'pos, hΔ'le, hΔ0]
      nlinarith [hL0]
    by_cases hcase : Δ' ≤ a
    · have hmin : min (a ^ 3) (a ^ 6 / Δ' ^ 3) = a ^ 3 := by
        rw [min_eq_left]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < Δ' ^ 3)]
        have h3 : Δ' ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hΔ'pos.le hcase 3
        have hpos : 0 < a ^ 3 := pow_pos ha 3
        nlinarith
      have h2 := prod_ballSet_inter_le hframe hCc s ⟨le_trans ha0 hs.1, le_trans hs.2 hbT⟩
        s' ⟨le_trans ha0 hs'.1, le_trans hs'.2 hbT⟩ a ha a ha
      simp only [min_self] at h2
      have h2' : ν (ballSet Φ a s ∩ ballSet Φ a s') ≤ ENNReal.ofReal (CV * a ^ 3) :=
        h2.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hCc_le (pow_nonneg ha.le 3)))
      refine hmono.trans (h2'.trans ?_)
      rw [hmin]
    · push_neg at hcase
      have hmin : min (a ^ 3) (a ^ 6 / Δ' ^ 3) = a ^ 6 / Δ' ^ 3 := by
        rw [min_eq_right]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < Δ' ^ 3)]
        have h3 : a ^ 3 ≤ Δ' ^ 3 := pow_le_pow_left₀ ha.le hcase.le 3
        have hpos : 0 < a ^ 3 := pow_pos ha 3
        nlinarith
      have h2 := prod_ballSet_inter_le_ratio hframe L hCr s ⟨le_trans ha0 hs.1, le_trans hs.2 hbT⟩
        s' ⟨le_trans ha0 hs'.1, le_trans hs'.2 hbT⟩ hne
        (by simpa [hDdef, abs_sub_comm] using hΔ'L) a ha ha1 a ha ha1
      have h2' : ν (ballSet Φ a s ∩ ballSet Φ a s') ≤ ENNReal.ofReal (CV * (a ^ 6 / Δ' ^ 3)) := by
        refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
        have hrew : a ^ 3 * a ^ 3 / |s' - s| ^ 3 = a ^ 6 / Δ' ^ 3 := by
          rw [hDdef, abs_sub_comm]; ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_right hCr_le (by positivity)
      refine hmono.trans (h2'.trans ?_)
      rw [hmin]
  have hshortHS := kernelHSNorm_timeIntegratedKernel_short_le (μ := μ) (K := K) (E := E)
    (a0 := a0) (b0 := b0) (M := Mbound) (a := a) (CV := CV)
    hab hMbound0 ha hCV0 hEmes hEjoint
    (fun s hs p => by rw [hE_shell s hs]; exact hK_ind s hs p)
    hmeas_s hmeas_j hone htwo
  -- trivial Cauchy-Schwarz branch
  have hIvt : ∀ g : ℝ → ℝ, ∫ v in a0..b0, g v =
      ∫ v, g v ∂(volume.restrict (Set.uIoc a0 b0)) := by
    intro g
    rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]
  have hvolfin : volume (Set.uIoc a0 b0) ≠ ⊤ := by
    rw [Set.uIoc_of_le hab, Real.volume_Ioc]; simp
  haveI hvolfinI : IsFiniteMeasure (volume.restrict (Set.uIoc a0 b0)) :=
    isFiniteMeasure_restrict.2 hvolfin
  have hae_v' : ∀ᵐ v : ℝ ∂(volume.restrict (Set.uIoc a0 b0)), v ∈ Set.Icc a0 b0 := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
    have hv' : v ∈ Set.Ioc a0 b0 := by rwa [Set.uIoc_of_le hab] at hv
    exact ⟨hv'.1.le, hv'.2⟩
  let T : Phase × Phase → ℝ := fun p => ∫ v in a0..b0, K v p.1 p.2
  have hT_aem : AEMeasurable T ν := by
    have hsw := hmeas_j.prod_swap
    have h := hsw.integral_prod_right'
    have heq : T = fun p : Phase × Phase =>
        ∫ v, K v p.1 p.2 ∂(volume.restrict (Set.uIoc a0 b0)) := by
      funext p; exact hIvt (fun v => K v p.1 p.2)
    rw [heq]; exact h.aemeasurable
  have hT_sq : ∀ p : Phase × Phase, (T p) ^ 2 ≤
      Δ * ∫ v in a0..b0, (K v p.1 p.2) ^ 2 := by
    intro p
    exact SoftGrad.sq_intervalIntegral_le hab (hcont_p p)
  have hT_abs : ∀ p : Phase × Phase, |T p| ≤ Mbound * Δ := by
    intro p
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a0) (b := b0) (C := Mbound) (f := fun v => K v p.1 p.2) ?_
    · rw [Real.norm_eq_abs] at hb
      have hbma : |b0 - a0| = Δ := abs_of_nonneg hΔ0
      rw [hbma] at hb
      exact hb
    · intro v hv
      rw [Set.uIoc_of_le hab] at hv
      rw [Real.norm_eq_abs]
      exact hK_abs v ⟨le_of_lt hv.1, hv.2⟩ p
  have hT2_int : Integrable (fun p : Phase × Phase => (T p) ^ 2) ν := by
    refine Integrable.of_bound (hT_aem.aestronglyMeasurable.pow 2) ((Mbound * Δ) ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hT_abs p) 2
  have hR_aem : AEMeasurable (fun p : Phase × Phase =>
      ∫ v in a0..b0, (K v p.1 p.2) ^ 2) ν := by
    have h2 : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
        (K q.1 q.2.1 q.2.2) ^ 2)
        ((volume.restrict (Set.uIoc a0 b0)).prod ν) := hmeas_j.pow 2
    have h := h2.prod_swap.integral_prod_right'
    have heq : (fun p : Phase × Phase => ∫ v in a0..b0, (K v p.1 p.2) ^ 2) =
        fun p : Phase × Phase =>
          ∫ v, (K v p.1 p.2) ^ 2 ∂(volume.restrict (Set.uIoc a0 b0)) := by
      funext p; exact hIvt (fun v => (K v p.1 p.2) ^ 2)
    rw [heq]; exact h.aemeasurable
  have hR_int : Integrable (fun p : Phase × Phase =>
      Δ * ∫ v in a0..b0, (K v p.1 p.2) ^ 2) ν := by
    refine Integrable.of_bound ((hR_aem.const_mul Δ).aestronglyMeasurable) (Mbound ^ 2 * Δ ^ 2) ?_
    filter_upwards with p
    have hnn : 0 ≤ Δ * ∫ v in a0..b0, (K v p.1 p.2) ^ 2 :=
      mul_nonneg hΔ0 (intervalIntegral.integral_nonneg hab (fun v _ => sq_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hInt : ∫ v in a0..b0, (K v p.1 p.2) ^ 2 ≤ Mbound ^ 2 * Δ := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a0) (b := b0) (C := Mbound ^ 2) (f := fun v => (K v p.1 p.2) ^ 2) ?_
      · rw [Real.norm_eq_abs] at hb
        have hbma : |b0 - a0| = Δ := abs_of_nonneg hΔ0
        rw [hbma] at hb
        have hnonneg : 0 ≤ ∫ v in a0..b0, (K v p.1 p.2) ^ 2 :=
          intervalIntegral.integral_nonneg hab (fun v _ => sq_nonneg _)
        rwa [abs_of_nonneg hnonneg] at hb
      · intro v hv
        rw [Set.uIoc_of_le hab] at hv
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hK_abs v ⟨le_of_lt hv.1, hv.2⟩ p) 2
    calc Δ * ∫ v in a0..b0, (K v p.1 p.2) ^ 2
        ≤ Δ * (Mbound ^ 2 * Δ) := mul_le_mul_of_nonneg_left hInt hΔ0
      _ = Mbound ^ 2 * Δ ^ 2 := by ring
  have hInnerV : ∀ v ∈ Set.Icc a0 b0,
      ∫ p : Phase × Phase, (K v p.1 p.2) ^ 2 ∂ν ≤ Mbound ^ 2 * (CV * a ^ 3) := by
    intro v hv
    have hSmeas : MeasurableSet (shellSet Φ a v) :=
      measurableSet_shellSet_soft hframe ⟨le_trans ha0 hv.1, le_trans hv.2 hbT⟩ a
    have hpt : ∀ p : Phase × Phase, (K v p.1 p.2) ^ 2 ≤
        Mbound ^ 2 * (shellSet Φ a v).indicator (fun _ => (1 : ℝ)) p := by
      intro p
      by_cases hp : p ∈ shellSet Φ a v
      · rw [Set.indicator_of_mem hp, mul_one]
        have h1 : K v p.1 p.2 ≤ Mbound := le_trans (le_abs_self _) (hK_abs v hv p)
        have h0 : 0 ≤ K v p.1 p.2 := hK_nonneg v p.1 p.2
        nlinarith [hMbound0]
      · rw [Set.indicator_of_notMem hp, mul_zero]
        have h0 : K v p.1 p.2 = 0 := by
          dsimp only [K, rawGradShell]
          rw [Set.indicator_of_notMem hp]
        rw [h0]; norm_num
    have hint1 : Integrable (fun p : Phase × Phase => (K v p.1 p.2) ^ 2) ν := by
      have haes : AEStronglyMeasurable (fun p : Phase × Phase => (K v p.1 p.2) ^ 2) ν := by
        have h := hmeas_s v hv
        exact h.pow 2
      refine Integrable.of_bound haes (Mbound ^ 2) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_abs v hv p) 2
    have hint2 : Integrable (fun p : Phase × Phase =>
        Mbound ^ 2 * (shellSet Φ a v).indicator (fun _ => (1 : ℝ)) p) ν := by
      have hmeas : AEStronglyMeasurable (fun p : Phase × Phase =>
          (shellSet Φ a v).indicator (fun _ => (1 : ℝ)) p) ν :=
        (measurable_const.indicator hSmeas).aestronglyMeasurable
      refine Integrable.of_bound (hmeas.const_mul (Mbound ^ 2)) (Mbound ^ 2) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
        (by by_cases hp : p ∈ shellSet Φ a v <;> simp [Set.indicator, hp]))]
      by_cases hp : p ∈ shellSet Φ a v
      · simp [Set.indicator, hp]
      · simp [Set.indicator, hp, sq_nonneg]
    have hmono := integral_mono hint1 hint2 hpt
    refine hmono.trans ?_
    have hfun : (fun _ : Phase × Phase => (1 : ℝ)) = (1 : Phase × Phase → ℝ) := by
      funext x; simp
    rw [hfun]
    rw [integral_const_mul, integral_indicator_one hSmeas]
    have hball := prod_ballSet_le hframe hCb v ⟨le_trans ha0 hv.1, le_trans hv.2 hbT⟩ a ha
    have h1 : ν (shellSet Φ a v) ≤ ENNReal.ofReal (CV * a ^ 3) := by
      refine (measure_mono (shellSet_subset_ballSet Φ a v)).trans (hball.trans ?_)
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCb_le (pow_nonneg ha.le 3))
    have hreal : ν.real (shellSet Φ a v) ≤ CV * a ^ 3 := by
      rw [Measure.real]
      have h1' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (mul_nonneg hCV0 (pow_nonneg ha.le 3))] at h1'
    exact mul_le_mul_of_nonneg_left hreal (sq_nonneg _)
  have hae_v : ∀ᵐ q : (Phase × Phase) × ℝ ∂(ν.prod (volume.restrict (Set.uIoc a0 b0))),
      q.2 ∈ Set.Icc a0 b0 := by
    have h1 : ν.prod (volume.restrict (Set.uIoc a0 b0)) =
        (ν.prod volume).restrict (Set.univ ×ˢ Set.uIoc a0 b0) := by
      simpa using (Measure.prod_restrict (μ := ν) (ν := volume)
        (Set.univ : Set (Phase × Phase)) (Set.uIoc a0 b0))
    rw [h1]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_uIoc)] with q hq
    have hq2 : q.2 ∈ Set.uIoc a0 b0 := hq.2
    rw [Set.uIoc_of_le hab] at hq2
    exact ⟨hq2.1.le, hq2.2⟩
  have hswap : (∫ p : Phase × Phase, (∫ v in a0..b0, (K v p.1 p.2) ^ 2) ∂ν) =
      ∫ v in a0..b0, (∫ p : Phase × Phase, (K v p.1 p.2) ^ 2 ∂ν) := by
    rw [hIvt (fun v => ∫ p : Phase × Phase, (K v p.1 p.2) ^ 2 ∂ν)]
    have h := integral_integral_swap (μ := ν) (ν := volume.restrict (Set.uIoc a0 b0))
      (f := fun (p : Phase × Phase) (v : ℝ) => (K v p.1 p.2) ^ 2) ?_
    · -- h : ∫ p, ∫ v ... = ∫ v, ∫ p ...
      have hlhs : (∫ p : Phase × Phase, ∫ v, (K v p.1 p.2) ^ 2
          ∂(volume.restrict (Set.uIoc a0 b0)) ∂ν) =
          ∫ p : Phase × Phase, (∫ v in a0..b0, (K v p.1 p.2) ^ 2) ∂ν := by
        congr 1; funext p; rw [hIvt]
      rw [← hlhs]
      exact h
    · have hmeas2 : AEStronglyMeasurable (fun q : (Phase × Phase) × ℝ =>
          (K q.2 q.1.1 q.1.2) ^ 2) (ν.prod (volume.restrict (Set.uIoc a0 b0))) := by
        have hsw := hmeas_j.prod_swap
        exact hsw.pow 2
      refine Integrable.of_bound hmeas2 (Mbound ^ 2) ?_
      filter_upwards [hae_v] with q hq
      change ‖(K q.2 q.1.1 q.1.2) ^ 2‖ ≤ Mbound ^ 2
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK_abs q.2 hq q.1) 2
  have htriv_sq : kernelHSNormSq μ (timeIntegratedKernel K a0 b0) ≤
      (M * Real.sqrt CV * Δ * (a * Real.sqrt a)⁻¹) ^ 2 := by
    unfold kernelHSNormSq
    have h1 : ∫ p : Phase × Phase, (timeIntegratedKernel K a0 b0 p.1 p.2) ^ 2 ∂ν =
        ∫ p : Phase × Phase, (T p) ^ 2 ∂ν := rfl
    rw [h1]
    calc ∫ p : Phase × Phase, (T p) ^ 2 ∂ν
        ≤ ∫ p : Phase × Phase, Δ * (∫ v in a0..b0, (K v p.1 p.2) ^ 2) ∂ν :=
          integral_mono hT2_int hR_int hT_sq
      _ = Δ * ∫ p : Phase × Phase, (∫ v in a0..b0, (K v p.1 p.2) ^ 2) ∂ν := by
          rw [integral_const_mul]
      _ = Δ * ∫ v in a0..b0, ∫ p : Phase × Phase, (K v p.1 p.2) ^ 2 ∂ν := by
          rw [hswap]
      _ ≤ Δ * ∫ v in a0..b0, Mbound ^ 2 * (CV * a ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ hΔ0
          refine intervalIntegral.integral_mono_on hab ?_ ?_ hInnerV
          · -- integrability of the inner function
            have h2 : AEStronglyMeasurable (fun v : ℝ =>
                ∫ p : Phase × Phase, (K v p.1 p.2) ^ 2 ∂ν)
                (volume.restrict (Set.uIoc a0 b0)) := by
              have hmeas2 : AEStronglyMeasurable (fun q : (Phase × Phase) × ℝ =>
                  (K q.2 q.1.1 q.1.2) ^ 2) (ν.prod (volume.restrict (Set.uIoc a0 b0))) := by
                have hsw := hmeas_j.prod_swap
                exact hsw.pow 2
              exact hmeas2.prod_swap.integral_prod_right'
            have hint : Integrable (fun v : ℝ =>
                ∫ p : Phase × Phase, (K v p.1 p.2) ^ 2 ∂ν)
                (volume.restrict (Set.uIoc a0 b0)) := by
              refine Integrable.of_bound h2 (Mbound ^ 2 * (CV * a ^ 3)) ?_
              filter_upwards [hae_v'] with v hv
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun p => sq_nonneg _)]
              exact hInnerV v hv
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
            simpa [IntegrableOn, Set.uIoc_of_le hab] using hint
          · exact intervalIntegrable_const
      _ = Mbound ^ 2 * (CV * a ^ 3) * Δ ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [show b0 - a0 = Δ from hΔdef.symm]
          ring
      _ = (M * Real.sqrt CV * Δ * (a * Real.sqrt a)⁻¹) ^ 2 := by
          dsimp only [Mbound]
          have ha3 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
            rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
              Real.rpow_natCast]
          have hsq : (a * Real.sqrt a) ^ 2 = a ^ 3 := by
            rw [mul_pow, Real.sq_sqrt ha.le]; ring
          have hinv : ((a * Real.sqrt a)⁻¹) ^ 2 = (a ^ 3)⁻¹ := by
            rw [inv_pow, hsq]
          calc (M * a ^ (-3 : ℝ)) ^ 2 * (CV * a ^ 3) * Δ ^ 2
              = M ^ 2 * (a ^ (-3 : ℝ)) ^ 2 * CV * a ^ 3 * Δ ^ 2 := by ring
            _ = M ^ 2 * ((a ^ 3)⁻¹) ^ 2 * CV * a ^ 3 * Δ ^ 2 := by rw [ha3]
            _ = M ^ 2 * ((a ^ 3)⁻¹) * CV * Δ ^ 2 := by
                have h3 : a ^ 3 ≠ 0 := by positivity
                field_simp
            _ = M ^ 2 * ((a * Real.sqrt a)⁻¹) ^ 2 * CV * Δ ^ 2 := by rw [hinv]
            _ = M ^ 2 * (Real.sqrt CV) ^ 2 * ((a * Real.sqrt a)⁻¹) ^ 2 * Δ ^ 2 := by
                rw [Real.sq_sqrt hCV0]; ring
            _ = (M * Real.sqrt CV * Δ * (a * Real.sqrt a)⁻¹) ^ 2 := by ring
  have htriv_bound : kernelHSNorm μ (timeIntegratedKernel K a0 b0) ≤
      M * Real.sqrt CV * Δ * (a * Real.sqrt a)⁻¹ := by
    unfold kernelHSNorm
    refine (Real.sqrt_le_sqrt htriv_sq).trans ?_
    rw [Real.sqrt_sq (show (0 : ℝ) ≤ M * Real.sqrt CV * Δ * (a * Real.sqrt a)⁻¹ by positivity)]
  -- combine the two branches
  have hsh_a2 : Mbound * a ^ 2 * Real.sqrt (3 * CV * Δ) =
      Real.sqrt (3 * CV) * M * (Real.sqrt Δ / a) := by
    dsimp only [Mbound]
    have ha12 : a ^ (-3 : ℝ) * a ^ 2 = a⁻¹ := by
      have h : (-3 : ℝ) + ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha, h, Real.rpow_neg_one]
    have hsqrt_split : Real.sqrt (3 * CV * Δ) = Real.sqrt (3 * CV) * Real.sqrt Δ := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * CV)]
    calc (M * a ^ (-3 : ℝ)) * a ^ 2 * Real.sqrt (3 * CV * Δ)
        = M * (a ^ (-3 : ℝ) * a ^ 2) * Real.sqrt (3 * CV * Δ) := by ring
      _ = M * a⁻¹ * (Real.sqrt (3 * CV) * Real.sqrt Δ) := by rw [ha12, hsqrt_split]
      _ = Real.sqrt (3 * CV) * M * (Real.sqrt Δ / a) := by
          rw [inv_eq_one_div]; ring
  have hshort_le : Mbound * a ^ 2 * Real.sqrt (3 * CV * Δ) ≤
      (Real.sqrt (3 * CV) + 1) * M * (Real.sqrt Δ / a) := by
    rw [hsh_a2]
    have hnn : 0 ≤ M * (Real.sqrt Δ / a) := by positivity
    have hcoef : Real.sqrt (3 * CV) ≤ Real.sqrt (3 * CV) + 1 := by linarith
    calc Real.sqrt (3 * CV) * M * (Real.sqrt Δ / a)
        = Real.sqrt (3 * CV) * (M * (Real.sqrt Δ / a)) := by ring
      _ ≤ (Real.sqrt (3 * CV) + 1) * (M * (Real.sqrt Δ / a)) :=
          mul_le_mul_of_nonneg_right hcoef hnn
      _ = (Real.sqrt (3 * CV) + 1) * M * (Real.sqrt Δ / a) := by ring
  have htriv_le : M * Real.sqrt CV * Δ * (a * Real.sqrt a)⁻¹ ≤
      (Real.sqrt (3 * CV) + 1) * M * (Δ / a ^ (3 / 2 : ℝ)) := by
    rw [rpow_three_halves_eq ha]
    have hle : Real.sqrt CV ≤ Real.sqrt (3 * CV) + 1 := by
      have h1 : Real.sqrt CV ≤ Real.sqrt (3 * CV) := by
        apply Real.sqrt_le_sqrt; nlinarith [hCV0]
      linarith
    have hnn : 0 ≤ M * Δ * (a * Real.sqrt a)⁻¹ := by positivity
    calc M * Real.sqrt CV * Δ * (a * Real.sqrt a)⁻¹
        = Real.sqrt CV * (M * Δ * (a * Real.sqrt a)⁻¹) := by ring
      _ ≤ (Real.sqrt (3 * CV) + 1) * (M * Δ * (a * Real.sqrt a)⁻¹) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = (Real.sqrt (3 * CV) + 1) * M * (Δ / (a * Real.sqrt a)) := by
          field_simp
  constructor
  · exact hshortHS.1
  · have hsh := hshortHS.2
    rcases le_total (Real.sqrt Δ / a) (Δ / a ^ (3 / 2 : ℝ)) with hxy | hxy
    · rw [min_eq_left hxy]
      exact (le_min hsh htriv_bound).trans ((min_le_left _ _).trans hshort_le)
    · rw [min_eq_right hxy]
      exact (le_min hsh htriv_bound).trans ((min_le_right _ _).trans htriv_le)

end RieszChaos.ProofsB.E3
