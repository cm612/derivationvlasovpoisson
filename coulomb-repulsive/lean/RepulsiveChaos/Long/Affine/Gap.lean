module
public import RepulsiveChaos.Long.Affine.Lower
public import RepulsiveChaos.Long.Affine.Defs
public import RepulsiveChaos.Long.Affine.GapPath
public import RepulsiveChaos.Fast.Passage.Basic
public import RepulsiveChaos.Long.Affine.Integrable
public import RepulsiveChaos.Long.Group.Observer
public import RepulsiveChaos.Stress.Pressure.Meas
public import RepulsiveChaos.Stress.Pressure.GridMeas
public import RepulsiveChaos.Fast.Metric.Support
public import RepulsiveChaos.Infra.Convex.Support
public import RepulsiveChaos.Long.Group.Mass
public import RepulsiveChaos.Long.Affine.Cost
public import RepulsiveChaos.Fast.Metric.MarkedBall
public import RepulsiveChaos.Fast.Passage.AffineGap

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (GB1) Barycentre integrability and probability: `groupObservation` is `normalizedObservation` at the minimal centre (`centre_normalization`; the group has
a centre, `Finset.min'`); `frameZ` is continuous on the prefix (`a.x` continuous) hence bounded on `[0,Hs]`, and the law is supported in the prefix (`observationFilter ⊆ [0,Hs]×univ`). -/
theorem groupObservation_facts (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame,
      IsProbabilityMeasure (groupObservation p a H s c fam K) ∧
      Integrable (fun z : ℝ × Fin n => frameZ a P H z.1 b z.2) (groupObservation p a H s c fam K) := by
  obtain ⟨N₀, hN⟩ := centre_normalization D Delta sigma B c hD hDelta hσ hσ' hB hc
  refine ⟨N₀, fun {n d} p a hfix hN0 full P H s rho hL fam hfam hlow K hK b => ?_⟩
  have hL' := hL
  unfold LongData at hL'
  obtain ⟨hsd, -, hspeed, hs, -, -⟩ := hL'
  have hH0 : 0 < H := speedScale_pos hspeed
  have hne : (groupCentres p a H s fam K).Nonempty := by
    unfold groupKeys at hK
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hK
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩⟩
  set q0 := (groupCentres p a H s fam K).min' hne with hq0
  have hdef : groupObservation p a H s c fam K =
      normalizedObservation p a H s (fam.centre q0).time c (fam.centre q0).anchor := by
    unfold groupObservation
    rw [dif_pos hne]
  obtain ⟨hprob, hsupp⟩ := (hN p a hfix hN0 full H s rho hL fam hfam hlow q0).1
  rw [hdef]
  refine ⟨hprob, ?_⟩
  haveI := hprob
  -- the law lives in the prefix `[0, H s]`
  have hae : ∀ᵐ z ∂(normalizedObservation p a H s (fam.centre q0).time c (fam.centre q0).anchor),
      z.1 ∈ Icc 0 (H * s) := by
    rw [ae_iff]
    have hsub : {z : ℝ × Fin n | ¬ z.1 ∈ Icc 0 (H * s)} ⊆
        (observationFilter p a H s (fam.centre q0).time c (fam.centre q0).anchor)ᶜ := by
      intro z hz hfz
      exact hz hfz.1
    exact measure_mono_null hsub hsupp
  -- clamped coordinate, measurable and uniformly bounded
  have hnn : 0 ≤ H * s := mul_nonneg hH0.le hs.1
  have hclamp : ∀ t : ℝ, max 0 (min t (H * s)) ∈ Icc 0 (H * s) := fun t =>
    ⟨le_max_left _ _, max_le hnn (min_le_right _ _)⟩
  have hcont : ∀ i : Fin n, ContinuousOn (fun t => frameZ a P H t b i) (Icc 0 (H * s)) :=
    fun i => (StressChord.chord_frame_facts p a hsd hspeed hs P b i).2.1
  have hGmeas : Measurable (fun z : ℝ × Fin n => frameZ a P H (max 0 (min z.1 (H * s))) b z.2) := by
    apply measurable_from_prod_countable_left
    intro i
    have hcc : Continuous (fun t : ℝ => max 0 (min t (H * s))) :=
      continuous_const.max (continuous_id.min continuous_const)
    exact ((hcont i).comp_continuous hcc hclamp).measurable
  have hb : ∀ i : Fin n, ∃ C : ℝ, ∀ t ∈ Icc 0 (H * s), ‖frameZ a P H t b i‖ ≤ C :=
    fun i => isCompact_Icc.exists_bound_of_continuousOn (hcont i)
  choose C hC using hb
  have hbound : ∀ z : ℝ × Fin n, ‖frameZ a P H (max 0 (min z.1 (H * s))) b z.2‖ ≤
      ∑ i, |C i| := by
    intro z
    have h1 := hC z.2 _ (hclamp z.1)
    have h2 : |C z.2| ≤ ∑ i, |C i| :=
      Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i))
        (Finset.mem_univ z.2)
    linarith [le_abs_self (C z.2)]
  have hG : Integrable (fun z : ℝ × Fin n => frameZ a P H (max 0 (min z.1 (H * s))) b z.2)
      (normalizedObservation p a H s (fam.centre q0).time c (fam.centre q0).anchor) :=
    Integrable.of_bound hGmeas.aestronglyMeasurable _ (ae_of_all _ hbound)
  refine hG.congr ?_
  filter_upwards [hae] with z hz
  rw [min_eq_left hz.2, max_eq_right hz.1]


/-- (GB2) Convexity: if `g` is integrable for a probability measure `μ` and a.e. in a closed ball then `∫ g ∈` the ball (`Convex.integral_mem`). -/
theorem integral_mem_closedBall {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → E) (hg : Integrable g μ) (c : E) (R : ℝ)
    (hmem : ∀ᵐ x ∂μ, g x ∈ Metric.closedBall c R) : ∫ x, g x ∂μ ∈ Metric.closedBall c R :=
  Convex.integral_mem (convex_closedBall c R) Metric.isClosed_closedBall hmem hg

/-- (GB5) A barycentre is a minimiser of the mean gap among all slopes: for `ω` probability on `α`, `Z` integrable with values in a ball `B(c,R)`,
`zG = ∫ Z dω`, `ξ ∈ supportSlopes φ zG` (so `supportCost ξ = ξ·zG - φ zG`), every `ξ'` has `∫ gap_{ξ'}(Z) ≥ ∫ gap_ξ(Z) = ∫ φ(Z) - φ(zG)`.
(`supportCost ≥ ξ'·zG - φ zG` since `zG ∈ B` and linearity of the integral.) -/
theorem mean_gap_minimal {α : Type*} [MeasurableSpace α] {d : ℕ} (ω : Measure α) [IsProbabilityMeasure ω]
    (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ) (Z : α → Space d) (hZ : Integrable Z ω)
    (hball : ∀ x, Z x ∈ Metric.closedBall c R) (hφZ : Integrable (fun x => φ (Z x)) ω)
    (ξ : Space d) (hξ : ξ ∈ supportSlopes φ (∫ x, Z x ∂ω)) (ξ' : Space d) :
    (∫ x, supportGap φ c ξ (Z x) R ∂ω) = (∫ x, φ (Z x) ∂ω) - φ (∫ x, Z x ∂ω) ∧
    (∫ x, supportGap φ c ξ (Z x) R ∂ω) ≤ ∫ x, supportGap φ c ξ' (Z x) R ∂ω := by
  set zG := ∫ x, Z x ∂ω with hzG
  have hzmem : zG ∈ Metric.closedBall c R :=
    integral_mem_closedBall ω Z hZ c R (ae_of_all _ hball)
  have hφc : Continuous φ := hφ.2.continuous
  have hsup : ∀ y, φ zG + inner ℝ ξ (y - zG) ≤ φ y := hξ
  -- the supporting cost is attained at `zG`, for the slope `ξ`
  have hcost : supportingCost φ c ξ R = inner ℝ ξ zG - φ zG := by
    unfold supportingCost
    apply IsGreatest.csSup_eq
    refine ⟨⟨zG, hzmem, rfl⟩, ?_⟩
    rintro _ ⟨y, -, rfl⟩
    have h1 := hsup y
    rw [inner_sub_right] at h1
    show inner ℝ ξ y - φ y ≤ inner ℝ ξ zG - φ zG
    linarith
  -- for every slope `η`, the supporting cost dominates its value at `zG`
  have hcost' : ∀ η : Space d, inner ℝ η zG - φ zG ≤ supportingCost φ c η R := by
    intro η
    unfold supportingCost
    apply le_csSup
    · exact (isCompact_closedBall c R).bddAbove_image
        (((continuous_const.inner continuous_id).sub hφc).continuousOn)
    · exact ⟨zG, hzmem, rfl⟩
  have hIn : ∀ η : Space d, Integrable (fun x => inner ℝ η (Z x)) ω := fun η =>
    (hZ.inner_const η).congr (ae_of_all _ fun x => real_inner_comm η (Z x))
  -- the integral identity for the affine minorant of the gap
  have key : ∀ η : Space d, ∫ x, (φ (Z x) + (inner ℝ η zG - φ zG) - inner ℝ η (Z x)) ∂ω
      = (∫ x, φ (Z x) ∂ω) - φ zG := by
    intro η
    have hA : Integrable (fun x => φ (Z x) + (inner ℝ η zG - φ zG)) ω :=
      hφZ.add (integrable_const _)
    calc ∫ x, (φ (Z x) + (inner ℝ η zG - φ zG) - inner ℝ η (Z x)) ∂ω
        = (∫ x, (φ (Z x) + (inner ℝ η zG - φ zG)) ∂ω) - ∫ x, inner ℝ η (Z x) ∂ω :=
          integral_sub hA (hIn η)
      _ = (∫ x, φ (Z x) ∂ω) - φ zG := by
          rw [integral_add hφZ (integrable_const _), integral_const, integral_inner hZ η]
          simp only [probReal_univ, one_smul]
          ring
  have hgap_eq : ∀ x, supportGap φ c ξ (Z x) R =
      φ (Z x) + (inner ℝ ξ zG - φ zG) - inner ℝ ξ (Z x) := by
    intro x
    unfold supportGap
    rw [hcost]
  have hgap_int : ∀ η : Space d, Integrable (fun x => supportGap φ c η (Z x) R) ω := by
    intro η
    show Integrable (fun x => φ (Z x) + supportingCost φ c η R - inner ℝ η (Z x)) ω
    exact (hφZ.add (integrable_const _)).sub (hIn η)
  have hmin : ∀ η : Space d,
      Integrable (fun x => φ (Z x) + (inner ℝ η zG - φ zG) - inner ℝ η (Z x)) ω := fun η =>
    (hφZ.add (integrable_const _)).sub (hIn η)
  have h1 : (∫ x, supportGap φ c ξ (Z x) R ∂ω) = (∫ x, φ (Z x) ∂ω) - φ zG := by
    have : (fun x => supportGap φ c ξ (Z x) R) =
        fun x => φ (Z x) + (inner ℝ ξ zG - φ zG) - inner ℝ ξ (Z x) := funext hgap_eq
    rw [this, key ξ]
  refine ⟨h1, ?_⟩
  rw [h1, ← key ξ']
  refine integral_mono (hmin ξ') (hgap_int ξ') (fun x => ?_)
  show φ (Z x) + (inner ℝ ξ' zG - φ zG) - inner ℝ ξ' (Z x) ≤
    φ (Z x) + supportingCost φ c ξ' R - inner ℝ ξ' (Z x)
  linarith [hcost' ξ']



/-- (GB4) Integration against a dominated observation law: if `m ≤ (observationBase n).restrict (I ×ˢ univ) |>.withDensity (ofReal ∘ w)` then for measurable `g ≥ 0`
`∫⁻ g ∂m ≤ ∑_l ∫⁻_{u ∈ I} ofReal (w (u,l)) g (u,l)` (`Measure.prod_eq`/`lintegral_prod`, `lintegral_count`, `lintegral_mono'` for `m ≤ m'`). -/
theorem lintegral_dominated_sum {n : ℕ} (I : Set ℝ) (hI : MeasurableSet I) (w : ℝ × Fin n → ℝ) (hw : Measurable w)
    (m : Measure (ℝ × Fin n))
    (hm : m ≤ ((observationBase n).restrict (I ×ˢ univ)).withDensity (fun y => ENNReal.ofReal (w y)))
    (g : ℝ × Fin n → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂m ≤ ∑ l : Fin n, ∫⁻ u in I, ENNReal.ofReal (w (u, l)) * g (u, l) := by
  unfold observationBase at hm
  have hwm : Measurable (fun y : ℝ × Fin n => ENNReal.ofReal (w y)) := hw.ennreal_ofReal
  have hF : Measurable (fun y : ℝ × Fin n => ENNReal.ofReal (w y) * g y) := hwm.mul hg
  have hcount : ∀ u : ℝ, ∫⁻ l, ENNReal.ofReal (w (u, l)) * g (u, l) ∂(Measure.count : Measure (Fin n))
      = ∑ l, ENNReal.ofReal (w (u, l)) * g (u, l) := fun u => by
    rw [lintegral_count, tsum_fintype]
  calc ∫⁻ y, g y ∂m
      ≤ ∫⁻ y, g y ∂((((volume : Measure ℝ).prod (Measure.count : Measure (Fin n))).restrict
          (I ×ˢ univ)).withDensity (fun y => ENNReal.ofReal (w y))) :=
        lintegral_mono' hm le_rfl
    _ = ∫⁻ y, ENNReal.ofReal (w y) * g y ∂(((volume : Measure ℝ).prod (Measure.count : Measure (Fin n))).restrict
          (I ×ˢ univ)) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hwm hg]
        rfl
    _ = ∫⁻ u in I, ∫⁻ l, ENNReal.ofReal (w (u, l)) * g (u, l) ∂(Measure.count : Measure (Fin n)) := by
        rw [← Measure.prod_restrict I univ, lintegral_prod _ hF.aemeasurable]
        simp only [Measure.restrict_univ]
    _ = ∫⁻ u in I, ∑ l, ENNReal.ofReal (w (u, l)) * g (u, l) := lintegral_congr hcount
    _ = ∑ l : Fin n, ∫⁻ u in I, ENNReal.ofReal (w (u, l)) * g (u, l) := by
        have hmeas : ∀ l : Fin n, Measurable (fun u : ℝ => ENNReal.ofReal (w (u, l)) * g (u, l)) :=
          fun l => hF.comp (measurable_id.prodMk measurable_const)
        exact lintegral_finsetSum' Finset.univ (fun l _ => (hmeas l).aemeasurable)


/-- Support gaps are nonnegative at every point of the ball, for every (not necessarily unit) slope. -/
theorem supportGap_nonneg_any {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) (c : Space d) (R : ℝ)
    (η : Space d) {w : Space d} (hw : w ∈ Metric.closedBall c R) : 0 ≤ supportGap φ c η w R := by
  unfold supportGap supportingCost
  have hb : BddAbove ((fun z => inner ℝ η z - φ z) '' Metric.closedBall c R) :=
    (isCompact_closedBall c R).bddAbove_image
      (((continuous_const.inner continuous_id).sub hφ.2.continuous).continuousOn)
  have h := le_csSup hb ⟨w, hw, rfl⟩
  simp only at h
  linarith

/-- (WP1) Width and four gaps (pure convexity): for `z, z'` in the ball `B(c,R)` and slopes `ξ, ξ'` of `φ` at points of the ball,
`(ξ - ξ')·(z - z') ≤ gap_ξ(z') + gap_ξ'(z)`, and `|(ξ - ξ')·(z - z')| ≤ gap_ξ(z)+gap_ξ(z')+gap_ξ'(z)+gap_ξ'(z')`
(`supportGap ≥ 0` on the ball, the affine constants `supportingCost` cancel exactly). -/
theorem slope_difference_gap {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ) (c : Space d) (R : ℝ)
    (z z' ξ ξ' : Space d) (hz : z ∈ Metric.closedBall c R) (hz' : z' ∈ Metric.closedBall c R) :
    |inner ℝ (ξ - ξ') (z - z')| ≤ supportGap φ c ξ z R + supportGap φ c ξ z' R +
      supportGap φ c ξ' z R + supportGap φ c ξ' z' R := by
  have n1 := supportGap_nonneg_any hφ c R ξ hz
  have n2 := supportGap_nonneg_any hφ c R ξ hz'
  have n3 := supportGap_nonneg_any hφ c R ξ' hz
  have n4 := supportGap_nonneg_any hφ c R ξ' hz'
  have key : inner ℝ (ξ - ξ') (z - z') = supportGap φ c ξ z' R - supportGap φ c ξ z R +
      supportGap φ c ξ' z R - supportGap φ c ξ' z' R := by
    unfold supportGap
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [key, abs_le]
  constructor <;> linarith


/-- Continuity of the frame path and its velocity on `[0, H s]`, needing only `0 < H`. -/
theorem frame_contOn {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (b : Frame) (l : Fin n) :
    ContinuousOn (fun τ => frameZ a P H τ b l) (Icc 0 (H * s)) ∧
    ContinuousOn (fun τ => frameH a P H τ b l) (Icc 0 (H * s)) := by
  have hmap : MapsTo (fun t : ℝ => t / H) (Icc 0 (H * s)) (Icc 0 p.T) := by
    intro t ht
    exact ⟨div_nonneg ht.1 hH.le, ((div_le_iff₀ hH).2 (by linarith [ht.2])).trans hs.2⟩
  have hx := (ha.continuous_x l).comp (continuousOn_id.div_const H) hmap
  have hv : ContinuousOn (fun t => scaledV a H t l) (Icc 0 (H * s)) := by
    unfold scaledV
    exact (continuousOn_const (c := H⁻¹)).smul ((ha.continuous_v l).comp (continuousOn_id.div_const H) hmap)
  have hfZ : ∀ t, frameZ a P H t b l = StressChord.chordProjST P (a.x (t / H) l - t • frameVec b) +
      t • spaceTimeVector 1 0 := by
    intro t
    unfold frameZ
    rw [StressChord.chord_spaceTimeVector_add, StressChord.chordProjST_apply]
  have hfH : ∀ t, frameH a P H t b l = StressChord.chordProjST P (scaledV a H t l - frameVec b) +
      spaceTimeVector 1 0 := by
    intro t
    unfold frameH
    rw [StressChord.chord_spaceTimeVector_add, one_smul, StressChord.chordProjST_apply]
  constructor
  · simp_rw [hfZ]
    exact ((StressChord.chordProjST P).continuous.comp_continuousOn
      (hx.sub (continuousOn_id.smul continuousOn_const))).add (continuousOn_id.smul continuousOn_const)
  · simp_rw [hfH]
    exact ((StressChord.chordProjST P).continuous.comp_continuousOn
      (hv.sub continuousOn_const)).add continuousOn_const

/-- FTC of the frame path between two times of `[0, H p.T]`: `frameZ τ = frameZ α + ∫_{[α,τ]} frameH`. -/
theorem frame_ftc {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H : ℝ) (hH : 0 < H) (b : Frame) (l : Fin n) (α τ : ℝ)
    (hα : 0 ≤ α) (hατ : α ≤ τ) (hτ : τ ≤ H * p.T) :
    frameZ a P H τ b l = frameZ a P H α b l + ∫ σ in Icc α τ, frameH a P H σ b l := by
  have hT0 : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have hs0 : p.T ∈ Icc 0 p.T := ⟨hT0, le_rfl⟩
  obtain ⟨hint, hrep⟩ := frameZ_integral_repr p a ha P H p.T hH hs0 b l
  have hHT : 0 ≤ H * p.T := le_trans (mul_nonneg hH.le hT0) le_rfl
  have hτ0 : 0 ≤ τ := hα.trans hατ
  have hIv : ∀ x y, 0 ≤ x → x ≤ y → y ≤ H * p.T →
      IntervalIntegrable (fun σ => frameH a P H σ b l) volume x y := fun x y hx hxy hy =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hint.mono_set (Icc_subset_Icc hx hy))
  have e1 := hrep τ ⟨hτ0, hτ⟩
  have e2 := hrep α ⟨hα, hατ.trans hτ⟩
  have hA : ∀ x, 0 ≤ x → ∫ σ in Icc 0 x, frameH a P H σ b l = ∫ σ in (0:ℝ)..x, frameH a P H σ b l :=
    fun x hx => by rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]
  have hIcc : ∫ σ in Icc α τ, frameH a P H σ b l = ∫ σ in α..τ, frameH a P H σ b l := by
    rw [intervalIntegral.integral_of_le hατ, integral_Icc_eq_integral_Ioc]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hIv 0 α le_rfl hα (hατ.trans hτ))
    (hIv α τ hα hατ hτ)
  rw [e1, e2, hA τ hτ0, hA α hα, hIcc, ← hsplit]
  exact (add_assoc _ _ _).symm


/-- Generic composition (abstract `A`, `B`, avoids unfolding the energy). -/
theorem energy_path_contOn {X : Type*} [TopologicalSpace X] {S : Set X}
    {F : Type*} [TopologicalSpace F] {g : F × F → ℝ} (hg : Continuous g) {A B : X → F}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) : ContinuousOn (fun x => g (A x, B x)) S :=
  hg.comp_continuousOn (hA.prodMk hB)

/-- Squares of the gap metric on the ball: `gapMetric² = κ + supportGap`. -/
theorem gapMetric_sq_eq {D : ℕ} (φ : Space D → ℝ) (hφ : ConvexLip φ) (c : Space D) (R κ : ℝ) (hκ : 0 ≤ κ)
    (ξ w : Space D) (hw : w ∈ Metric.closedBall c R) :
    gapMetric φ c ξ w R κ ^ 2 = κ + supportGap φ c ξ w R := by
  unfold gapMetric
  rw [Real.sq_sqrt]
  have := supportGap_nonneg_any hφ c R ξ hw
  linarith

/-- (GB3 core) Squared gap difference along the time path of label `i` from `t` to `s`, then the chord `i → l` at `s`:
`(gap_ξ(Z_l(s)) - gap_ξ(Z_i(t)))²` in the gap metric is at most `C (|s-t| ∫ metricKinetic_i + metricChord_{il}(s))`. -/
theorem gap_square_diff (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame)
      (φ : Space (d + 1) → ℝ), StressData p a → 0 < H → ConvexLip φ → ∀ ξ ∈ Metric.closedBall (0 : Space (d + 1)) 1,
      ∀ (i l : Fin n) (t s : ℝ), 0 ≤ t → 0 ≤ s → t ≤ H * p.T → s ≤ H * p.T →
      (∀ τ ∈ uIcc t s, frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      frameZ a P H s b l ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) →
      0 < metricKappa p → metricKappa p ≤ metricRadius p →
      (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) (metricKappa p) -
        gapMetric φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) (metricKappa p)) ^ 2 ≤
        C * (|s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i) + metricChord p a P H s b φ i l) := by
  obtain ⟨C0, hC0, hpath⟩ := gapMetric_path_sq (d + 1) (by omega)
  refine ⟨2 * C0, by positivity, ?_⟩
  intro n p a P H b φ ha hH hφ ξ hξ i l t s ht hs htT hsT hball hsl hκ hκR
  have hT0 : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have hs0 : p.T ∈ Icc 0 p.T := ⟨hT0, le_rfl⟩
  have hR0 : 0 ≤ metricRadius p := by unfold metricRadius; positivity
  have hκ0 : 0 ≤ metricKappa p := by unfold metricKappa; positivity
  -- squares of the gap metric
  have hsq : ∀ w ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p),
      gapMetric φ (frameCenter a P H b) ξ w (metricRadius p) (metricKappa p) ^ 2 =
        metricKappa p + supportGap φ (frameCenter a P H b) ξ w (metricRadius p) := by
    intro w hw
    unfold gapMetric
    rw [Real.sq_sqrt]
    have := supportGap_nonneg_any hφ (frameCenter a P H b) (metricRadius p) ξ hw
    linarith
  -- the time path, on an ordered interval
  have hkey : ∀ a1 b1 : ℝ, 0 ≤ a1 → a1 ≤ b1 → b1 ≤ H * p.T →
      (∀ τ ∈ Icc a1 b1, frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H b1 b i) (metricRadius p) (metricKappa p) -
        gapMetric φ (frameCenter a P H b) ξ (frameZ a P H a1 b i) (metricRadius p) (metricKappa p)) ^ 2 ≤
        C0 * (b1 - a1) * ∫ τ in Icc a1 b1, metricKinetic p a P H τ b φ i := by
    intro a1 b1 h1 h2 h3 hb
    obtain ⟨hZc, hHc⟩ := frame_contOn p a ha P H p.T hH hs0 b i
    have hsub : Icc a1 b1 ⊆ Icc 0 (H * p.T) := Icc_subset_Icc h1 h3
    have hint : IntegrableOn (fun τ => frameH a P H τ b i) (Icc a1 b1) :=
      (hHc.mono hsub).integrableOn_Icc
    have hEcont : Continuous (fun q : Space (d + 1) × Space (d + 1) =>
        metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p) q.1 q.2) :=
      metricEnergy_cont (d := d + 1) (by omega) hφ _ _ _ hR0 hκ0
    have hEc : ContinuousOn (fun τ => metricEnergy φ (frameCenter a P H b) (metricRadius p)
        (metricKappa p) (frameZ a P H τ b i) (frameH a P H τ b i)) (Icc 0 (H * p.T)) :=
      energy_path_contOn hEcont hZc hHc
    have hEint : IntegrableOn (fun τ => metricEnergy φ (frameCenter a P H b) (metricRadius p)
        (metricKappa p) (frameZ a P H τ b i) (frameH a P H τ b i)) (Icc a1 b1) :=
      (hEc.mono hsub).integrableOn_Icc
    exact hpath φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ hκR
      (fun τ => frameZ a P H τ b i) (fun τ => frameH a P H τ b i) a1 b1 h1 h2
      hint hEint hb (fun t ht => frame_ftc p a ha P H hH b i a1 t h1 ht.1 (ht.2.trans h3)) ξ hξ
  -- time bound, both orders of `t, s`
  have hTime : (gapMetric φ (frameCenter a P H b) ξ (frameZ a P H s b i) (metricRadius p) (metricKappa p) -
      gapMetric φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) (metricKappa p)) ^ 2 ≤
      C0 * |s - t| * ∫ τ in uIcc t s, metricKinetic p a P H τ b φ i := by
    rcases le_total t s with hts | hst
    · rw [Set.uIcc_of_le hts]
      have h := hkey t s ht hts hsT (fun τ hτ => hball τ (by rw [Set.uIcc_of_le hts]; exact hτ))
      rw [abs_of_nonneg (sub_nonneg.2 hts)]
      exact h
    · rw [Set.uIcc_of_ge hst]
      have h := hkey s t hs hst htT (fun τ hτ => hball τ (by rw [Set.uIcc_of_ge hst]; exact hτ))
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      nlinarith [h]
  -- chord from `Z_i(s)` (at u = 1) to `Z_l(s)` (at u = 0)
  have hzi : frameZ a P H s b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) :=
    hball s Set.right_mem_uIcc
  have hzl := hsl
  have hchord_ball : ∀ u ∈ Icc (0:ℝ) 1, chord u (frameZ a P H s b i) (frameZ a P H s b l) ∈
      Metric.closedBall (frameCenter a P H b) (metricRadius p) := by
    intro u hu
    unfold chord
    exact (convex_closedBall _ _) hzl hzi (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hFTC : ∀ u ∈ Icc (0:ℝ) 1, chord u (frameZ a P H s b i) (frameZ a P H s b l) =
      chord 0 (frameZ a P H s b i) (frameZ a P H s b l) +
        ∫ σ in Icc 0 u, (frameZ a P H s b i - frameZ a P H s b l) := by
    intro u hu
    rw [setIntegral_const, Real.volume_real_Icc_of_le hu.1]
    unfold chord
    module
  have hchord_cont : Continuous (fun u : ℝ => chord u (frameZ a P H s b i) (frameZ a P H s b l)) := by
    unfold chord
    fun_prop
  have hEcont : Continuous (fun q : Space (d + 1) × Space (d + 1) =>
      metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p) q.1 q.2) :=
    metricEnergy_cont (d := d + 1) (by omega) hφ _ _ _ hR0 hκ0
  have hEchord : IntegrableOn (fun u : ℝ => metricEnergy φ (frameCenter a P H b) (metricRadius p)
      (metricKappa p) (chord u (frameZ a P H s b i) (frameZ a P H s b l))
      (frameZ a P H s b i - frameZ a P H s b l)) (Icc 0 1) :=
    (energy_path_contOn hEcont hchord_cont.continuousOn
      (continuousOn_const : ContinuousOn (fun _ : ℝ => frameZ a P H s b i - frameZ a P H s b l) _)).integrableOn_Icc
  have hCh := hpath φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ hκR
    (fun u => chord u (frameZ a P H s b i) (frameZ a P H s b l))
    (fun _ => frameZ a P H s b i - frameZ a P H s b l) 0 1 le_rfl zero_le_one
    (continuousOn_const : ContinuousOn (fun _ : ℝ => frameZ a P H s b i - frameZ a P H s b l) _).integrableOn_Icc
    hEchord hchord_ball hFTC ξ hξ
  have hZ1 : chord 1 (frameZ a P H s b i) (frameZ a P H s b l) = frameZ a P H s b i := by
    unfold chord; simp
  have hZ0 : chord 0 (frameZ a P H s b i) (frameZ a P H s b l) = frameZ a P H s b l := by
    unfold chord; simp
  rw [hZ1, hZ0] at hCh
  have hM : metricChord p a P H s b φ i l = ∫ u in Icc (0:ℝ) 1, metricEnergy φ (frameCenter a P H b)
      (metricRadius p) (metricKappa p) (chord u (frameZ a P H s b i) (frameZ a P H s b l))
      (frameZ a P H s b i - frameZ a P H s b l) := rfl
  rw [← hM] at hCh
  -- squares and the algebra
  have hx2 := hsq _ hzl
  have hy2 := hsq _ hzi
  have hw2 := hsq _ (hball t Set.left_mem_uIcc)
  have hK0 : 0 ≤ ∫ τ in uIcc t s, metricKinetic p a P H τ b φ i :=
    setIntegral_nonneg measurableSet_uIcc (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i)
  have hM0 : 0 ≤ metricChord p a P H s b φ i l := metricChord_nn p a P H s b φ hφ i l
  have hA := hTime
  set x := gapMetric φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) (metricKappa p)
    with hxdef
  set y := gapMetric φ (frameCenter a P H b) ξ (frameZ a P H s b i) (metricRadius p) (metricKappa p)
    with hydef
  set w := gapMetric φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) (metricKappa p)
    with hwdef
  have hB : (x - y) ^ 2 ≤ C0 * metricChord p a P H s b φ i l := by
    have e : (x - y) ^ 2 = (y - x) ^ 2 := by ring
    rw [e]
    have hC' : (y - x) ^ 2 ≤ C0 * (1 - 0) * metricChord p a P H s b φ i l := hCh
    linarith [hC']
  have h2 : (x - w) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (y - w) ^ 2 := by
    nlinarith [sq_nonneg ((x - y) - (y - w))]
  have e3 : 2 * C0 * (|s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i) + metricChord p a P H s b φ i l) =
      2 * (C0 * |s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i)) +
        2 * (C0 * metricChord p a P H s b φ i l) := by
    ring
  rw [e3]
  linarith [h2, hA, hB]

/-- (GB3) Gap along the time path of label `i` then along the chord `i → l`: for `ξ` in the unit ball, `Z_i(t), Z_i(s), Z_l(s)` in the metric ball (F7 first conjunct;
here an hypothesis), `κ = metricKappa`, `R = metricRadius`:
`gap_ξ(Z_l(s)) + κ ≤ 2 (gap_ξ(Z_i(t)) + κ) + 2C (|s-t| ∫_{[t,s]} metricKinetic_i + metricChord_{il}(s))`
(`convex_gap_metric` twice, `(x+y)² ≤ 2x²+2y²`, `gapMetric² = κ + gap`, `Z' = frameH` for the path and `Z' = Z_i - Z_l` for the chord). -/
theorem gap_square_bound (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame)
      (φ : Space (d + 1) → ℝ), StressData p a → 0 < H → ConvexLip φ → ∀ ξ ∈ Metric.closedBall (0 : Space (d + 1)) 1,
      ∀ (i l : Fin n) (t s : ℝ), 0 ≤ t → 0 ≤ s → t ≤ H * p.T → s ≤ H * p.T →
      (∀ τ ∈ uIcc t s, frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      frameZ a P H s b l ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) →
      0 < metricKappa p → metricKappa p ≤ metricRadius p →
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) + metricKappa p ≤
        2 * (supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) + metricKappa p) +
        2 * C * (|s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i) + metricChord p a P H s b φ i l) := by
  obtain ⟨C, hC, hdiff⟩ := gap_square_diff d hd
  refine ⟨C, hC, ?_⟩
  intro n p a P H b φ ha hH hφ ξ hξ i l t s ht hs htT hsT hball hsl hκ hκR
  have hκ0 : (0:ℝ) ≤ metricKappa p := hκ.le
  have hd' := hdiff p a P H b φ ha hH hφ ξ hξ i l t s ht hs htT hsT hball hsl hκ hκR
  have hx2 := gapMetric_sq_eq φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ _ hsl
  have hw2 := gapMetric_sq_eq φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ _
    (hball t Set.left_mem_uIcc)
  set x := gapMetric φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) (metricKappa p) with hxdef
  set w := gapMetric φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) (metricKappa p) with hwdef
  nlinarith [sq_nonneg (x - 2 * w), hd', hx2, hw2]

/-- (GB3, reversed) The same estimate with the roles of the two gap points exchanged: the gap at `Z_i(t)` is bounded
by the gap at `Z_l(s)`, with the same path and chord costs. -/
theorem gap_square_bound_rev (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d) (H : ℝ) (b : Frame)
      (φ : Space (d + 1) → ℝ), StressData p a → 0 < H → ConvexLip φ → ∀ ξ ∈ Metric.closedBall (0 : Space (d + 1)) 1,
      ∀ (i l : Fin n) (t s : ℝ), 0 ≤ t → 0 ≤ s → t ≤ H * p.T → s ≤ H * p.T →
      (∀ τ ∈ uIcc t s, frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      frameZ a P H s b l ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) →
      0 < metricKappa p → metricKappa p ≤ metricRadius p →
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) + metricKappa p ≤
        2 * (supportGap φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) + metricKappa p) +
        2 * C * (|s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i) + metricChord p a P H s b φ i l) := by
  obtain ⟨C, hC, hdiff⟩ := gap_square_diff d hd
  refine ⟨C, hC, ?_⟩
  intro n p a P H b φ ha hH hφ ξ hξ i l t s ht hs htT hsT hball hsl hκ hκR
  have hκ0 : (0:ℝ) ≤ metricKappa p := hκ.le
  have hd' := hdiff p a P H b φ ha hH hφ ξ hξ i l t s ht hs htT hsT hball hsl hκ hκR
  have hx2 := gapMetric_sq_eq φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ _ hsl
  have hw2 := gapMetric_sq_eq φ hφ (frameCenter a P H b) (metricRadius p) (metricKappa p) hκ0 ξ _
    (hball t Set.left_mem_uIcc)
  set x := gapMetric φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) (metricKappa p) with hxdef
  set w := gapMetric φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) (metricKappa p) with hwdef
  nlinarith [sq_nonneg (2 * x - w), hd', hx2, hw2]



/-- Slice decomposition of the observation base restricted to `I × univ`. -/
theorem slice_lintegral {n : ℕ} (I : Set ℝ) (h : ℝ × Fin n → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, h y ∂((observationBase n).restrict (I ×ˢ univ)) = ∑ l : Fin n, ∫⁻ u in I, h (u, l) := by
  unfold observationBase
  have hcount : ∀ u : ℝ, ∫⁻ l, h (u, l) ∂(Measure.count : Measure (Fin n)) = ∑ l, h (u, l) :=
    fun u => by rw [lintegral_count, tsum_fintype]
  calc ∫⁻ y, h y ∂(((volume : Measure ℝ).prod (Measure.count : Measure (Fin n))).restrict (I ×ˢ univ))
      = ∫⁻ u in I, ∫⁻ l, h (u, l) ∂(Measure.count : Measure (Fin n)) := by
        rw [← Measure.prod_restrict I univ, lintegral_prod _ hh.aemeasurable]
        simp only [Measure.restrict_univ]
    _ = ∫⁻ u in I, ∑ l, h (u, l) := lintegral_congr hcount
    _ = ∑ l : Fin n, ∫⁻ u in I, h (u, l) :=
        lintegral_finsetSum' Finset.univ
          (fun l _ => (hh.comp (measurable_id.prodMk measurable_const)).aemeasurable)

/-- (GB6core) General normalised-observation bound: for `ν = ((observationBase).restrict F).withDensity dens`
with `dens ≤ w` on `F ⊆ I × univ` and `ν univ ≥ c > 0`, the normalised measure `(ν univ)⁻¹ • ν` integrates
`ofReal (K₀ + c₁ χ)` to at most `ofReal K₀ + (ν univ)⁻¹ ∑_l ∫_I c₁ w χ`. -/
theorem gb6_core {n : ℕ} (I : Set ℝ) (F : Set (ℝ × Fin n)) (hF : MeasurableSet F)
    (hFI : F ⊆ I ×ˢ univ) (dens w χ : ℝ × Fin n → ℝ) (hdens : Measurable (fun y => ENNReal.ofReal (dens y)))
    (hwχ : Measurable (fun y => w y * χ y))
    (hχ0 : ∀ y, 0 ≤ χ y) (hdw : ∀ y ∈ F, dens y ≤ w y)
    (ν : Measure (ℝ × Fin n)) (hν : ν = ((observationBase n).restrict F).withDensity
      (fun y => ENNReal.ofReal (dens y)))
    (c : ℝ) (hc : 0 < c) (hmass : ENNReal.ofReal c ≤ ν univ) (K0 c1 : ℝ) (hK0 : 0 ≤ K0) (hc1 : 0 ≤ c1) :
    ∫⁻ y, ENNReal.ofReal (K0 + c1 * χ y) ∂((ν univ)⁻¹ • ν) ≤
      ENNReal.ofReal K0 + (ν univ)⁻¹ * ∑ l : Fin n, ∫⁻ u in I, ENNReal.ofReal (c1 * (w (u, l) * χ (u, l))) := by
  have hν0 : ν univ ≠ 0 := by
    intro h0
    rw [h0] at hmass
    exact absurd (le_zero_iff.1 hmass) (ENNReal.ofReal_pos.2 hc).ne'
  have hinv : (ν univ)⁻¹ * ν univ ≤ 1 := by
    by_cases ht : ν univ = ⊤
    · rw [ht]; simp
    · exact le_of_eq (ENNReal.inv_mul_cancel hν0 ht)
  have hsplit : ∀ y, ENNReal.ofReal (K0 + c1 * χ y) = ENNReal.ofReal K0 + ENNReal.ofReal (c1 * χ y) :=
    fun y => ENNReal.ofReal_add hK0 (mul_nonneg hc1 (hχ0 y))
  have hA : ∫⁻ y, ENNReal.ofReal (c1 * χ y) ∂ν ≤
      ∑ l : Fin n, ∫⁻ u in I, ENNReal.ofReal (c1 * (w (u, l) * χ (u, l))) := by
    have hwm : Measurable (fun y => ENNReal.ofReal (c1 * (w y * χ y))) :=
      (hwχ.const_mul c1).ennreal_ofReal
    calc ∫⁻ y, ENNReal.ofReal (c1 * χ y) ∂ν
        ≤ ∫⁻ y, (fun y => ENNReal.ofReal (dens y)) y * ENNReal.ofReal (c1 * χ y)
            ∂((observationBase n).restrict F) := by
          rw [hν]
          exact lintegral_withDensity_le_lintegral_mul _ hdens _
      _ ≤ ∫⁻ y, ENNReal.ofReal (c1 * (w y * χ y)) ∂((observationBase n).restrict F) := by
          refine lintegral_mono_ae ((ae_restrict_mem hF).mono (fun y hy => ?_))
          show ENNReal.ofReal (dens y) * ENNReal.ofReal (c1 * χ y) ≤ ENNReal.ofReal (c1 * (w y * χ y))
          rw [← ENNReal.ofReal_mul' (mul_nonneg hc1 (hχ0 y))]
          apply ENNReal.ofReal_le_ofReal
          have h1 := hdw y hy
          have h2 : 0 ≤ c1 * χ y := mul_nonneg hc1 (hχ0 y)
          nlinarith [mul_le_mul_of_nonneg_right h1 h2]
      _ ≤ ∫⁻ y, ENNReal.ofReal (c1 * (w y * χ y)) ∂((observationBase n).restrict (I ×ˢ univ)) :=
          lintegral_mono' (Measure.restrict_mono hFI le_rfl) le_rfl
      _ = ∑ l : Fin n, ∫⁻ u in I, ENNReal.ofReal (c1 * (w (u, l) * χ (u, l))) :=
          slice_lintegral I (fun y => ENNReal.ofReal (c1 * (w y * χ y))) hwm
  rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [hsplit]
  rw [lintegral_add_left measurable_const, lintegral_const]
  have e : (ν univ)⁻¹ * (ENNReal.ofReal K0 * ν univ + ∫⁻ y, ENNReal.ofReal (c1 * χ y) ∂ν) =
      ENNReal.ofReal K0 * ((ν univ)⁻¹ * ν univ) + (ν univ)⁻¹ * ∫⁻ y, ENNReal.ofReal (c1 * χ y) ∂ν := by
    ring
  rw [e]
  calc ENNReal.ofReal K0 * ((ν univ)⁻¹ * ν univ) + (ν univ)⁻¹ * ∫⁻ y, ENNReal.ofReal (c1 * χ y) ∂ν
      ≤ ENNReal.ofReal K0 * 1 + (ν univ)⁻¹ * ∑ l : Fin n, ∫⁻ u in I, ENNReal.ofReal (c1 * (w (u, l) * χ (u, l))) :=
        add_le_add (mul_le_mul_of_nonneg_left hinv zero_le) (mul_le_mul_of_nonneg_left hA zero_le)
    _ = _ := by rw [mul_one]


/-- Clamped-time measurability of the marked weight (`i ≠ l`, and the constant `ell` for `i = l`). -/
theorem markedWeight_clamp_measurable {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i l : Fin n) :
    Measurable (fun u => markedWeight p a H (pressureClamp H s u) i l) := by
  have hHs : 0 ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  by_cases hil : i = l
  · subst hil
    simp only [markedWeight, if_true]
    exact measurable_const
  · have hW : Measurable (fun u => ‖scaledW a H (pressureClamp H s u) i l‖) :=
      (((pressure_scaledV_cont p a ha H s hH hs i).comp_continuous (pressureClamp_cont H s)
        (pressureClamp_mem hHs)).sub
        ((pressure_scaledV_cont p a ha H s hH hs l).comp_continuous (pressureClamp_cont H s)
        (pressureClamp_mem hHs))).norm.measurable
    have hR : Measurable (fun u => scaledForce p a H (pressureClamp H s u) i l /
        scaledR a H (pressureClamp H s u) i l) :=
      ((scaledForce_ratio_contOn ha hH hs hil).comp_continuous (pressureClamp_cont H s)
        (pressureClamp_mem hHs)).measurable
    unfold markedWeight
    simp only [if_neg hil]
    exact Measurable.ite (measurableSet_le hW measurable_const) hR measurable_const

/-- Clamped-time measurability of the metric chord. -/
theorem metricChord_clamp_measurable {n d : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    {φ : Space (d+1) → ℝ} (hφ : ConvexLip φ) (i l : Fin n) :
    Measurable (fun u => metricChord p a P H (pressureClamp H s u) b φ i l) := by
  have hHs : 0 ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  exact ((metricChord_contOn ha P hH hs b hφ i l).comp_continuous (pressureClamp_cont H s)
    (pressureClamp_mem hHs)).measurable


/-- (GB6 pointwise) On an interval `I` of times with length `≤ Lw`, the support gap at an observed point
`(u, l)` with `u ∈ I` is at most `κ + 2C (Lw ∫_I metricKinetic_i) + 2C metricChord_{i l}(u)`, for any slope `ξ`
supporting at `Z_i(t)`, `t ∈ I` (the gap at `Z_i(t)` vanishes). Uses the specialised form `hgs` of `gap_square_bound`. -/
theorem gap_filter_pointwise {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H s : ℝ) (b : Frame) (φ : Space (d+1) → ℝ) (hφ : ConvexLip φ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T)
    (C Lw : ℝ) (hC : 0 ≤ C)
    (hgs : ∀ ξ ∈ Metric.closedBall (0 : Space (d+1)) 1, ∀ (i l : Fin n) (t s' : ℝ), 0 ≤ t → 0 ≤ s' →
      t ≤ H * p.T → s' ≤ H * p.T →
      (∀ τ ∈ uIcc t s', frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      frameZ a P H s' b l ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) →
      0 < metricKappa p → metricKappa p ≤ metricRadius p →
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H s' b l) (metricRadius p) + metricKappa p ≤
        2 * (supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) + metricKappa p) +
        2 * C * (|s' - t| * (∫ τ in uIcc t s', metricKinetic p a P H τ b φ i) +
          metricChord p a P H s' b φ i l))
    (hball : ∀ τ ∈ Icc 0 (H * s), ∀ j, frameZ a P H τ b j ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p))
    (hκ : 0 < metricKappa p) (hκR : metricKappa p ≤ metricRadius p)
    (I : Set ℝ) (hIsub : I ⊆ Icc 0 (H * s)) (hIconv : ∀ x ∈ I, ∀ y ∈ I, uIcc x y ⊆ I)
    (hIlen : ∀ x ∈ I, ∀ y ∈ I, |x - y| ≤ Lw)
    (i : Fin n) (hIK : IntegrableOn (fun τ => metricKinetic p a P H τ b φ i) I)
    (t : ℝ) (ht : t ∈ I) (ξ : Space (d+1)) (hξ : ξ ∈ supportSlopes φ (frameZ a P H t b i))
    (u : ℝ) (hu : u ∈ I) (l : Fin n) :
    supportGap φ (frameCenter a P H b) ξ (frameZ a P H u b l) (metricRadius p) ≤
      metricKappa p + 2 * C * (Lw * ∫ τ in I, metricKinetic p a P H τ b φ i) +
        2 * C * metricChord p a P H u b φ i l := by
  have hR0 : 0 ≤ metricRadius p := by unfold metricRadius; positivity
  have hκ0 : 0 ≤ metricKappa p := hκ.le
  have hTs : H * s ≤ H * p.T := mul_le_mul_of_nonneg_left hs.2 hH.le
  have hball_t := hball t (hIsub ht)
  have hball_u := hball u (hIsub hu)
  have hgap0 : supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) = 0 :=
    ((supportGap_facts hφ (frameCenter a P H b) hR0 (hball t (hIsub ht) i)).2.1) ξ hξ
  have ht0 : 0 ≤ t := (hIsub ht).1
  have ht1 : t ≤ H * p.T := le_trans (hIsub ht).2 hTs
  have hu0 : 0 ≤ u := (hIsub hu).1
  have hu1 : u ≤ H * p.T := le_trans (hIsub hu).2 hTs
  have hsl := hgs ξ (ConvexProof.supportSlopes_subset_ball hφ _ hξ) i l t u ht0 hu0 ht1 hu1
    (fun τ hτ => hball τ (hIsub (hIconv t ht u hu hτ)) i) (hball_u l) hκ hκR
  rw [hgap0] at hsl
  -- the time integral over `uIcc t u` is bounded by the integral over `I`
  have hX : (∫ τ in uIcc t u, metricKinetic p a P H τ b φ i) ≤ ∫ τ in I, metricKinetic p a P H τ b φ i :=
    setIntegral_mono_set hIK (ae_of_all _ (fun τ => metricKinetic_nn p a P H τ b φ hφ i))
      (ae_of_all _ (fun τ hτ => hIconv t ht u hu hτ))
  have hX0 : 0 ≤ ∫ τ in uIcc t u, metricKinetic p a P H τ b φ i :=
    setIntegral_nonneg measurableSet_uIcc (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i)
  have hL : |u - t| * (∫ τ in uIcc t u, metricKinetic p a P H τ b φ i) ≤
      Lw * ∫ τ in I, metricKinetic p a P H τ b φ i :=
    mul_le_mul (hIlen u hu t ht) hX hX0 (le_trans (abs_nonneg _) (hIlen u hu t ht))
  have hL' : 2 * C * (|u - t| * (∫ τ in uIcc t u, metricKinetic p a P H τ b φ i)) ≤
      2 * C * (Lw * ∫ τ in I, metricKinetic p a P H τ b φ i) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  nlinarith [hsl, hL']


/-- Real arithmetic for GB6: the three terms of the normalised bound are at most a constant times `L^8 U G`,
where `G = κ/U + Kint + Sint`. -/
theorem gb6_real (κ U Kint Sint G Cd C3 Cg κo L : ℝ) (hU : 0 < U) (hκ : 0 ≤ κ) (hK : 0 ≤ Kint)
    (hS : 0 ≤ Sint) (hG : G = κ / U + Kint + Sint) (hCd : 0 ≤ Cd) (hCC : Cd ≤ C3) (hCg : 0 ≤ Cg)
    (hκo : 0 < κo) (hL : 1 ≤ L) :
    κ + 12 * Cd * (U * Kint) + 2 * Cd * (Cg * U * L ^ 8 * Sint) / (5 * κo) ≤
      ((1 + 12 * C3) + 2 * C3 * Cg / (5 * κo)) * L ^ 8 * U * G := by
  have hC3 : 0 ≤ C3 := le_trans hCd hCC
  have hden : 0 < 5 * κo := by linarith
  have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL
  have hL80 : 0 ≤ L ^ 8 := by linarith
  have hUk : U * (κ / U) = κ := by field_simp
  have hUG : U * G = κ + U * Kint + U * Sint := by
    rw [hG, mul_add, mul_add, hUk]
  have hgk : 0 ≤ κ / U := div_nonneg hκ hU.le
  have hKG : Kint ≤ G := by rw [hG]; linarith
  have hSG : Sint ≤ G := by rw [hG]; linarith
  have hUKG : U * Kint ≤ U * G := mul_le_mul_of_nonneg_left hKG hU.le
  have hUSG : U * Sint ≤ U * G := mul_le_mul_of_nonneg_left hSG hU.le
  have hUG0 : 0 ≤ U * G := mul_nonneg hU.le (by rw [hG]; linarith)
  have hT1 : κ ≤ L ^ 8 * (U * G) := by
    have h : κ ≤ U * G := by rw [hUG]; nlinarith [mul_nonneg hU.le hK, mul_nonneg hU.le hS]
    exact le_trans h (le_mul_of_one_le_left hUG0 hL8)
  have hT2 : 12 * Cd * (U * Kint) ≤ 12 * C3 * (L ^ 8 * (U * G)) := by
    have h1 : 12 * Cd * (U * Kint) ≤ 12 * C3 * (U * G) :=
      calc 12 * Cd * (U * Kint) ≤ 12 * C3 * (U * Kint) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hU.le hK)
        _ ≤ 12 * C3 * (U * G) := mul_le_mul_of_nonneg_left hUKG (by linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hUG0 hL8) (by linarith))
  have hA3 : 0 ≤ 2 * C3 * Cg / (5 * κo) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC3) hCg) hden.le
  have hcoef : 2 * Cd * Cg / (5 * κo) ≤ 2 * C3 * Cg / (5 * κo) := by
    apply div_le_div_of_nonneg_right _ hden.le
    nlinarith [mul_le_mul_of_nonneg_right hCC hCg]
  have hT3 : 2 * Cd * (Cg * U * L ^ 8 * Sint) / (5 * κo) =
      (2 * Cd * Cg / (5 * κo)) * (L ^ 8 * (U * Sint)) := by ring
  have hT3' : (2 * Cd * Cg / (5 * κo)) * (L ^ 8 * (U * Sint)) ≤
      (2 * C3 * Cg / (5 * κo)) * (L ^ 8 * (U * G)) := by
    have hB : L ^ 8 * (U * Sint) ≤ L ^ 8 * (U * G) := mul_le_mul_of_nonneg_left hUSG hL80
    have hBnn : 0 ≤ L ^ 8 * (U * Sint) := mul_nonneg hL80 (mul_nonneg hU.le hS)
    calc (2 * Cd * Cg / (5 * κo)) * (L ^ 8 * (U * Sint))
        ≤ (2 * C3 * Cg / (5 * κo)) * (L ^ 8 * (U * Sint)) :=
          mul_le_mul_of_nonneg_right hcoef hBnn
      _ ≤ (2 * C3 * Cg / (5 * κo)) * (L ^ 8 * (U * G)) :=
          mul_le_mul_of_nonneg_left hB hA3
  rw [hT3]
  have hR : ((1 + 12 * C3) + 2 * C3 * Cg / (5 * κo)) * L ^ 8 * U * G =
      (1 + 12 * C3) * (L ^ 8 * (U * G)) + (2 * C3 * Cg / (5 * κo)) * (L ^ 8 * (U * G)) := by ring
  rw [hR]
  have hE : (1 + 12 * C3) * (L ^ 8 * (U * G)) = L ^ 8 * (U * G) + 12 * C3 * (L ^ 8 * (U * G)) := by ring
  rw [hE]
  linarith [hT1, hT2, hT3']

/-- The conclusion of `gap_square_bound` in dimension `d` with the constant `C` (used to get a uniform constant in GB6). -/
def GapSqBoundP (d : ℕ) (C : ℝ) : Prop := ∀ {n : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) (φ : Space (d + 1) → ℝ), StressData p a → 0 < H → ConvexLip φ →
    ∀ ξ ∈ Metric.closedBall (0 : Space (d + 1)) 1, ∀ (i l : Fin n) (t s : ℝ), 0 ≤ t → 0 ≤ s →
      t ≤ H * p.T → s ≤ H * p.T →
      (∀ τ ∈ uIcc t s, frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) →
      frameZ a P H s b l ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) →
      0 < metricKappa p → metricKappa p ≤ metricRadius p →
      supportGap φ (frameCenter a P H b) ξ (frameZ a P H s b l) (metricRadius p) + metricKappa p ≤
        2 * (supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) + metricKappa p) +
        2 * C * (|s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i) + metricChord p a P H s b φ i l)

/-- (GB6) Gap of the observed marks against a slope supporting at an anchor point: for a tent point `z`, a label `i`, `t ∈ interior`, `ξ ∈ supportSlopes φ (Z_i(t))` (gap `0` at `Z_i(t)`),
`∫⁻ ofReal(supportGap ξ (Z y)) ∂ normalizedObservation z ≤ ofReal (C L^A U groupLabelCost i)`.  `gap_square_bound`, `observer_density_pointwise`
(via `withDensity_dominated`), `lintegral_dominated_sum` with `w = C U/η · markedWeight`, and `η⁻¹ = L^8`. -/
theorem gap_observed_anchor_slope (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (P : CoordinateProj d) H s rho, (d = 1 ∨ d = 2) → LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ → ∀ i ∈ groupLabels p a H s fam K,
    ∀ t ∈ groupInterior p a H s fam K, ∀ ξ ∈ supportSlopes φ (frameZ a P H t b i),
    ∀ z ∈ groupTentPoints p a H s fam K,
      (∫⁻ y, ENNReal.ofReal (supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p))
        ∂normalizedObservation p a H s z.2 c z.1) ≤
      ENNReal.ofReal (C * (logScale p.N) ^ A * heightUnit K.scale * groupLabelCost p a P H s fam K b φ i) := by
  obtain ⟨C1, hC1, hg1⟩ := gap_square_bound 1 le_rfl
  obtain ⟨C2, hC2, hg2⟩ := gap_square_bound 2 (by norm_num)
  obtain ⟨Cg, hCg, Ng, hobsD⟩ := observer_density_pointwise D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨Ns, hsupp⟩ := observer_support_interior D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨Nt, htent⟩ := tent_point_mass D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  have hgsAll : ∀ d : ℕ, (d = 1 ∨ d = 2) → ∃ Cd : ℝ, 0 < Cd ∧ Cd ≤ max C1 C2 ∧ GapSqBoundP d Cd := by
    rintro d (rfl | rfl)
    · exact ⟨C1, hC1, le_max_left _ _, hg1⟩
    · exact ⟨C2, hC2, le_max_right _ _, hg2⟩
  have hκo : 0 < obsKappa := by unfold obsKappa longTheta; norm_num
  have hC3 : 0 < max C1 C2 := lt_max_of_lt_left hC1
  refine ⟨(1 + 12 * max C1 C2) + 2 * max C1 C2 * Cg / (5 * obsKappa), 8, ?_, by norm_num,
    max (max Ng Ns) (max (max Nt Nm) 2), ?_⟩
  · have h0 : 0 ≤ 2 * max C1 C2 * Cg / (5 * obsKappa) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC3.le) hCg.le) (by linarith)
    linarith
  intro n d p a hfix hN full P H s rho hd12 hL fam hfam hobs K hK b hb φ hφ i hi t ht ξ hξ z hz
  have hN1 := le_trans (le_max_left (max Ng Ns) (max (max Nt Nm) 2)) hN
  have hN2 := le_trans (le_max_right (max Ng Ns) (max (max Nt Nm) 2)) hN
  have hNg : Ng ≤ p.N := le_trans (le_max_left Ng Ns) hN1
  have hNs : Ns ≤ p.N := le_trans (le_max_right Ng Ns) hN1
  have hNt : Nt ≤ p.N := le_trans (le_trans (le_max_left Nt Nm) (le_max_left _ 2)) hN2
  have hNm : Nm ≤ p.N := le_trans (le_trans (le_max_right Nt Nm) (le_max_left _ 2)) hN2
  have hN2' : 2 ≤ p.N := le_trans (le_max_right _ 2) hN2
  obtain ⟨Cd, hCd, hCdC3, hgsd⟩ := hgsAll d hd12
  unfold GapSqBoundP at hgsd
  unfold LongData at hL
  have ha : StressData p a := hL.1
  have hH : speedScale p H := hL.2.2.1
  have hs : s ∈ Icc 0 p.T := hL.2.2.2.1
  have hrho : rho ∈ Icc (1/2:ℝ) 1 := hL.2.2.2.2.1
  have hH0 : 0 < H := speedScale_pos hH
  have hLpos : 1 ≤ logScale p.N := one_le_logScale_of hN2'
  obtain ⟨hκpos, hκR⟩ := frameKappa_le_radius p ha.valid
  have hball := hmark p a hfix.1 hNm ha P H s hH hs b hb
  obtain ⟨-, -, -, hlo, hhi, hsubB⟩ := group_base_bounds p a ha H s rho hH hs fam hfam K hK
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hL2 : 0 ≤ (logScale p.N) ^ 2 := sq_nonneg _
  have hIsub : groupInterior p a H s fam K ⊆ Icc 0 (H * s) := by
    intro x hx
    unfold groupInterior at hx
    exact hsubB ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hIconv : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      uIcc x y ⊆ groupInterior p a H s fam K := by
    intro x hx y hy
    unfold groupInterior at hx hy ⊢
    exact Set.uIcc_subset_Icc hx hy
  have hIlen : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      |x - y| ≤ 6 * heightUnit K.scale := by
    intro x hx y hy
    unfold groupInterior at hx hy
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hIcomp : IsCompact (groupInterior p a H s fam K) := by
    unfold groupInterior; exact isCompact_Icc
  have hIK : IntegrableOn (fun τ => metricKinetic p a P H τ b φ i) (groupInterior p a H s fam K) :=
    ((metricKinetic_cont p a ha P H s hH hs b φ hφ i).mono hIsub).integrableOn_compact hIcomp
  have hmwI : ∀ j : Fin n, IntegrableOn (fun τ => markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) := fun j =>
    IntegrableOn.mul_continuousOn ((markedWeight_integrableOn ha hH hs i j).mono_set hIsub)
      ((metricChord_contOn ha P hH hs b hφ i j).mono hIsub) hIcomp
  have hSI : IntegrableOn (fun τ => ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupInterior p a H s fam K) :=
    integrable_finsetSum _ (fun j _ => hmwI j)
  have hKint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i :=
    setIntegral_nonneg hIm (fun τ _ => metricKinetic_nn p a P H τ b φ hφ i)
  have hSint0 : 0 ≤ ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j :=
    setIntegral_nonneg hIm (fun τ _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (markedWeight_nonneg_on ha hH0 τ i j) (metricChord_nn p a P H τ b φ hφ i j)))
  have hGdec : groupLabelCost p a P H s fam K b φ i =
      metricKappa p / heightUnit K.scale + (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
        (∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) := by
    unfold groupLabelCost
    rw [integral_add hIK hSI, add_assoc]
  have hobsPt := hobsD p a hfix hNg full H s rho hL fam hfam K hK z hz i hi
  have hsuppPt := hsupp p a hfix hNs full H s rho hL fam hfam K hK z hz
  have hmassPt := htent p a hfix hNt ha H s rho hH hs hrho fam hfam hobs K hK z hz
  have hFm : MeasurableSet (observationFilter p a H s z.2 c z.1) := norm_meas_filter ha H s z.2 c hH0 hs z.1
  have hdensm : Measurable (fun y : ℝ × Fin n => ENNReal.ofReal (observationDensity p a H s z.2 z.1 y)) := by
    apply Measurable.ennreal_ofReal
    apply measurable_from_prod_countable_left
    intro k
    exact observationDensity_section_measurable p a ha H s z.2 hH0 hs z.1 k
  have hdw : ∀ y ∈ observationFilter p a H s z.2 c z.1,
      observationDensity p a H s z.2 z.1 y ≤
        Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s y.1) i y.2 := by
    intro y hy
    have hy' := hy
    unfold observationFilter at hy'
    obtain ⟨hy1, hy2, -⟩ := hy'
    have hyI : y.1 ∈ groupInterior p a H s fam K := (hsuppPt hy).1
    unfold observationDensity
    rw [if_pos ⟨hy1, hy2⟩, pressureClamp_eq hy1]
    exact hobsPt y hy hyI
  have hgap : ∀ y ∈ observationFilter p a H s z.2 c z.1,
      ENNReal.ofReal (supportGap φ (frameCenter a P H b) ξ (frameZ a P H y.1 b y.2) (metricRadius p)) ≤
        ENNReal.ofReal ((metricKappa p + 2 * Cd * (6 * heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i)) +
          2 * Cd * metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    intro y hy
    have hy' := hy
    unfold observationFilter at hy'
    obtain ⟨hy1, -, -⟩ := hy'
    have hyI : y.1 ∈ groupInterior p a H s fam K := (hsuppPt hy).1
    have hg := gap_filter_pointwise p a P H s b φ hφ hH0 hs Cd (6 * heightUnit K.scale) hCd.le
      (fun ξ' hξ' i' l' t' s' h1 h2 h3 h4 h5 h6 h7 h8 =>
        hgsd p a P H b φ ha hH0 hφ ξ' hξ' i' l' t' s' h1 h2 h3 h4 h5 h6 h7 h8)
      hball hκpos hκR (groupInterior p a H s fam K) hIsub hIconv hIlen i hIK t ht ξ hξ y.1 hyI y.2
    rw [pressureClamp_eq hy1]
    exact ENNReal.ofReal_le_ofReal (by linarith [hg])
  have hν_eq : (observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1) =
      ((observationBase n).restrict (observationFilter p a H s z.2 c z.1)).withDensity
        (fun y => ENNReal.ofReal (observationDensity p a H s z.2 z.1 y)) := by
    unfold observations
    rw [restrict_withDensity hFm]
  have hmass' : ENNReal.ofReal (5 * obsKappa) ≤
      ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ := by
    rw [Measure.restrict_apply_univ]; exact hmassPt
  have hκo' : 0 < 5 * obsKappa := by linarith
  have hη : 0 < tentEta p := by
    unfold tentEta; exact Real.rpow_pos_of_pos (by linarith) _
  have hη1 : 1 / tentEta p = logScale p.N ^ (8:ℝ) := by
    unfold tentEta; rw [Real.rpow_neg (by linarith), one_div, inv_inv]
  have h8 : logScale p.N ^ (8:ℝ) = logScale p.N ^ 8 := by
    rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hCw : Cg * heightUnit K.scale / tentEta p = Cg * heightUnit K.scale * logScale p.N ^ (8:ℝ) := by
    rw [div_eq_mul_one_div, hη1]
  have hwχ : Measurable (fun y : ℝ × Fin n =>
      (Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s y.1) i y.2) *
        metricChord p a P H (pressureClamp H s y.1) b φ i y.2) := by
    apply measurable_from_prod_countable_left
    intro l
    exact ((markedWeight_clamp_measurable ha P hH hs i l).const_mul _).mul
      (metricChord_clamp_measurable ha P hH hs b hφ i l)
  have hcore := gb6_core (groupInterior p a H s fam K) (observationFilter p a H s z.2 c z.1) hFm
    (fun y hy => hsuppPt hy) (fun y => observationDensity p a H s z.2 z.1 y)
    (fun y => Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s y.1) i y.2)
    (fun y => metricChord p a P H (pressureClamp H s y.1) b φ i y.2)
    hdensm hwχ (fun y => metricChord_nn p a P H _ b φ hφ i y.2) hdw
    ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) hν_eq
    (5 * obsKappa) hκo' hmass'
    (metricKappa p + 2 * Cd * (6 * heightUnit K.scale * ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i))
    (2 * Cd) (by
      have h1 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hCd.le)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hU.le)) hKint0
      linarith [hκpos]) (by linarith)
  have hcnn : 0 ≤ 2 * Cd * (Cg * heightUnit K.scale / tentEta p) :=
    mul_nonneg (by linarith) (div_nonneg (mul_nonneg hCg.le hU.le) hη.le)
  have hl : ∀ l : Fin n, ∫⁻ u in groupInterior p a H s fam K,
      ENNReal.ofReal (2 * Cd * ((Cg * heightUnit K.scale / tentEta p * markedWeight p a H (pressureClamp H s u) i l) *
        metricChord p a P H (pressureClamp H s u) b φ i l)) =
      ENNReal.ofReal (∫ u in groupInterior p a H s fam K,
        (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l)) := by
    intro l
    have hfi : IntegrableOn (fun u => (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
        (markedWeight p a H u i l * metricChord p a P H u b φ i l)) (groupInterior p a H s fam K) :=
      (hmwI l).const_mul _
    have hnn : 0 ≤ᵐ[volume.restrict (groupInterior p a H s fam K)] (fun u =>
        (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
          (markedWeight p a H u i l * metricChord p a P H u b φ i l)) := by
      refine (ae_restrict_iff' hIm).2 (ae_of_all _ (fun u hu => ?_))
      exact mul_nonneg hcnn (mul_nonneg (markedWeight_nonneg_on ha hH0 u i l) (metricChord_nn p a P H u b φ hφ i l))
    rw [ofReal_integral_eq_lintegral_ofReal hfi hnn]
    refine setLIntegral_congr_fun hIm (fun u hu => ?_)
    rw [pressureClamp_eq (hIsub hu)]
    congr 1
    ring
  have hnnl : ∀ l : Fin n, 0 ≤ ∫ u in groupInterior p a H s fam K,
      (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l) :=
    fun l => setIntegral_nonneg hIm (fun u _ => mul_nonneg hcnn
      (mul_nonneg (markedWeight_nonneg_on ha hH0 u i l) (metricChord_nn p a P H u b φ hφ i l)))
  have hsum : ∑ l : Fin n, ENNReal.ofReal (∫ u in groupInterior p a H s fam K,
      (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l)) =
      ENNReal.ofReal ((2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
        ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => hnnl l)]
    congr 1
    calc ∑ l : Fin n, ∫ u in groupInterior p a H s fam K,
          (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) * (markedWeight p a H u i l * metricChord p a P H u b φ i l)
        = ∑ l : Fin n, (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
            ∫ u in groupInterior p a H s fam K, (markedWeight p a H u i l * metricChord p a P H u b φ i l) :=
          Finset.sum_congr rfl (fun l _ => integral_const_mul _ _)
      _ = (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
            ∑ l : Fin n, ∫ u in groupInterior p a H s fam K, (markedWeight p a H u i l * metricChord p a P H u b φ i l) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
            ∫ u in groupInterior p a H s fam K, ∑ l : Fin n, (markedWeight p a H u i l * metricChord p a P H u b φ i l) := by
          rw [integral_finsetSum _ (fun l _ => hmwI l)]
  have hreal : metricKappa p + 2 * Cd * (6 * heightUnit K.scale *
        ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
      (5 * obsKappa)⁻¹ * ((2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
        ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) ≤
      ((1 + 12 * max C1 C2) + 2 * max C1 C2 * Cg / (5 * obsKappa)) * (logScale p.N) ^ (8:ℝ) *
        heightUnit K.scale * groupLabelCost p a P H s fam K b φ i := by
    rw [hCw, h8]
    have key := gb6_real (metricKappa p) (heightUnit K.scale)
      (∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i)
      (∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
      (groupLabelCost p a P H s fam K b φ i) Cd (max C1 C2) Cg (obsKappa) (logScale p.N)
      hU hκpos.le hKint0 hSint0 hGdec hCd.le hCdC3 hCg.le hκo hLpos
    calc metricKappa p + 2 * Cd * (6 * heightUnit K.scale *
          ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
        (5 * obsKappa)⁻¹ * ((2 * Cd * (Cg * heightUnit K.scale * logScale p.N ^ 8)) *
          ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j)
        = metricKappa p + 12 * Cd * (heightUnit K.scale *
            ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) +
          2 * Cd * (Cg * heightUnit K.scale * logScale p.N ^ 8 *
            ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j) /
            (5 * obsKappa) := by ring
      _ ≤ _ := key
  have hnorm : normalizedObservation p a H s z.2 c z.1 =
      ((((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹) •
        ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) := rfl
  rw [hnorm]
  have hstep1 := lintegral_mono_ae (Measure.ae_smul_measure ((ae_restrict_mem (μ := observations p a H s z.2 z.1) hFm).mono (fun y hy => hgap y hy))
    ((((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹))
  refine le_trans hstep1 (le_trans hcore ?_)
  simp only [hl]
  rw [hsum]
  have hinv : ((((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹) ≤
      ENNReal.ofReal (5 * obsKappa)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hκo']
    exact ENNReal.inv_le_inv.2 hmass'
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hinv zero_le)) ?_
  have hK0nn : 0 ≤ metricKappa p + 2 * Cd * (6 * heightUnit K.scale *
      ∫ τ in groupInterior p a H s fam K, metricKinetic p a P H τ b φ i) :=
    add_nonneg hκpos.le (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hU.le) hKint0))
  have hcS : 0 ≤ (2 * Cd * (Cg * heightUnit K.scale / tentEta p)) *
      ∫ τ in groupInterior p a H s fam K, ∑ j, markedWeight p a H τ i j * metricChord p a P H τ b φ i j :=
    mul_nonneg hcnn hSint0
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκo'.le), ← ENNReal.ofReal_add hK0nn (mul_nonneg (inv_nonneg.2 hκo'.le) hcS)]
  exact ENNReal.ofReal_le_ofReal hreal

end RepulsiveChaos
