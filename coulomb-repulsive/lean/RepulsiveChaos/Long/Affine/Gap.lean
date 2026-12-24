module
public import RepulsiveChaos.Long.Affine.Lower
public import RepulsiveChaos.Long.Affine.Defs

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

end RepulsiveChaos
