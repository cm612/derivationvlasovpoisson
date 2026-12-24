module
public import RepulsiveChaos.Long.Affine.Lower
public import RepulsiveChaos.Long.Affine.Defs
public import RepulsiveChaos.Long.Affine.GapPath
public import RepulsiveChaos.Fast.Passage.Basic

@[expose] public section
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
  have h1 : x ^ 2 ≤ 2 * w ^ 2 + 2 * (x - w) ^ 2 := by nlinarith [sq_nonneg (x - 2 * w)]
  have h2 : (x - w) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 * (y - w) ^ 2 := by
    nlinarith [sq_nonneg ((x - y) - (y - w))]
  have e2 : 2 * (2 * C0) * (|s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i) +
      metricChord p a P H s b φ i l) =
      4 * (C0 * |s - t| * (∫ τ in uIcc t s, metricKinetic p a P H τ b φ i)) +
        4 * (C0 * metricChord p a P H s b φ i l) := by ring
  rw [e2]
  nlinarith [h1, h2, hA, hB, hx2, hw2, hy2]

end RepulsiveChaos
