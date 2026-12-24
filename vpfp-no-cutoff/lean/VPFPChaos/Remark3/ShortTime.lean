module

public import VPFPChaos.Remark3.Limit
public import VPFPChaos.Remark3.Weak
public import VPFPChaos.Remark3.Trace
public import VPFPChaos.Remark3.Field

/-! # Remark 3 on a short time interval: the weak equation down to `t = 0` and the identification

Proofs of `weak_form_zero`, `hFam_basic`, `Efield_identified` and `smooth_isProbSolution` (R3.22-R3.23 of
`harness/blueprint/REMARK3.md`), with the auxiliary bound `pdeOp_bdd` on the test operator. -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open CoulombCutoff
open scoped NNReal ENNReal

namespace VPFPChaos.Remark3

/-- A point of the domain outside the box `B_ρ × B_ρ` has velocity beyond `ρ`, or (whole space) position beyond `ρ`. -/
lemma outside_box (G : Geometry) {ρ : ℝ} (hρ : 2 ≤ ρ) {z : Phase} (hz : z ∈ G.domain) (h2 : ‖z.2‖ ≤ ρ)
    (hK : ¬ (‖z.1‖ ≤ ρ ∧ ‖z.2‖ ≤ ρ)) : G = .whole ∧ ρ < ‖z.1‖ := by
  cases G with
  | whole => exact ⟨rfl, lt_of_not_ge fun h => hK ⟨h, h2⟩⟩
  | torus =>
    exfalso
    have h1 : ‖z.1‖ ≤ 2 := mem_closedBall_zero_iff.1 (cell_subset_closedBall hz.1)
    exact hK ⟨h1.trans hρ, h2⟩

/-- A uniform bound of `pdeOp E Ψ` on the domain, for every field `E` bounded by `CE`. -/
lemma pdeOp_bdd (I : Interaction) {Ψ : Phase → ℝ} (hΨ : IsPhaseTest I.geom Ψ) (CE : ℝ) :
    ∃ M : ℝ, ∀ E : Pos → Pos, (∀ x, ‖E x‖ ≤ CE) → ∀ z ∈ I.geom.domain, |pdeOp I E Ψ z| ≤ M := by
  obtain ⟨ρ, hρ2, hΨv, hΨx⟩ := exists_radius_phase I.geom Ψ hΨ
  set K : Set Phase := Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hc1 : Continuous fun z : Phase => ‖gradient (fun x => Ψ (x, z.2)) z.1‖ :=
    (Stops.partial_fst_cont Ψ hΨ.1).norm
  have hc2 : Continuous fun z : Phase => ‖gradient (fun v => Ψ (z.1, v)) z.2‖ :=
    (continuous_gradient_partial_v Ψ hΨ.1).norm
  have hc3 : Continuous fun z : Phase => |Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2| :=
    (Stops.lap_snd_cont Ψ hΨ.1).abs
  obtain ⟨A, hA⟩ := hKc.exists_bound_of_continuousOn (hc1.continuousOn)
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hc2.continuousOn)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hc3.continuousOn)
  have hρ0 : 0 ≤ ρ := by linarith
  refine ⟨ρ * |A| + |CE| * |B| + |I.σ| * |C|, fun E hE z hz => ?_⟩
  -- the three terms of `pdeOp`
  have hterm : |pdeOp I E Ψ z| ≤ ‖z.2‖ * ‖gradient (fun x => Ψ (x, z.2)) z.1‖
      + |CE| * ‖gradient (fun v => Ψ (z.1, v)) z.2‖
      + |I.σ| * |Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2| := by
    unfold pdeOp
    have e1 := abs_real_inner_le_norm z.2 (gradient (fun x => Ψ (x, z.2)) z.1)
    have e2 : |inner ℝ (E z.1) (gradient (fun v => Ψ (z.1, v)) z.2)|
        ≤ |CE| * ‖gradient (fun v => Ψ (z.1, v)) z.2‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact (hE z.1).trans (le_abs_self CE)
    have e3 : |I.σ * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2|
        = |I.σ| * |Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2| := abs_mul _ _
    calc |inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1)
          + inner ℝ (E z.1) (gradient (fun v => Ψ (z.1, v)) z.2)
          + I.σ * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2|
        ≤ |inner ℝ z.2 (gradient (fun x => Ψ (x, z.2)) z.1)|
          + |inner ℝ (E z.1) (gradient (fun v => Ψ (z.1, v)) z.2)|
          + |I.σ * Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2| := abs_add_three _ _ _
      _ ≤ _ := by linarith [e1, e2, e3]
  have hM : 0 ≤ ρ * |A| + |CE| * |B| + |I.σ| * |C| :=
    add_nonneg (add_nonneg (mul_nonneg hρ0 (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  by_cases hzK : z ∈ K
  · have hz2 : ‖z.2‖ ≤ ρ := mem_closedBall_zero_iff.1 hzK.2
    have hg1 : ‖gradient (fun x => Ψ (x, z.2)) z.1‖ ≤ |A| := by
      have := hA z hzK
      simp only [Real.norm_eq_abs, abs_norm] at this
      exact this.trans (le_abs_self _)
    have hg2 : ‖gradient (fun v => Ψ (z.1, v)) z.2‖ ≤ |B| := by
      have := hB z hzK
      simp only [Real.norm_eq_abs, abs_norm] at this
      exact this.trans (le_abs_self _)
    have hl : |Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2| ≤ |C| := by
      have := hC z hzK
      simp only [Real.norm_eq_abs, abs_abs] at this
      exact this.trans (le_abs_self _)
    have t1 : ‖z.2‖ * ‖gradient (fun x => Ψ (x, z.2)) z.1‖ ≤ ρ * |A| :=
      mul_le_mul hz2 hg1 (norm_nonneg _) hρ0
    have t2 : |CE| * ‖gradient (fun v => Ψ (z.1, v)) z.2‖ ≤ |CE| * |B| :=
      mul_le_mul_of_nonneg_left hg2 (abs_nonneg _)
    have t3 : |I.σ| * |Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2| ≤ |I.σ| * |C| :=
      mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    linarith
  · have hcase : ρ < ‖z.2‖ ∨ (I.geom = Geometry.whole ∧ ρ < ‖z.1‖) := by
      by_cases h2 : ρ < ‖z.2‖
      · exact Or.inl h2
      · refine Or.inr (outside_box I.geom hρ2 hz (not_lt.1 h2) ?_)
        rintro ⟨h1, h2'⟩
        exact hzK ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2'⟩
    have hres : ‖gradient (fun x => Ψ (x, z.2)) z.1‖ = 0 ∧ ‖gradient (fun v => Ψ (z.1, v)) z.2‖ = 0
        ∧ |Laplacian.laplacian (fun v => Ψ (z.1, v)) z.2| = 0 := by
      rcases hcase with h2 | ⟨hG, hx⟩
      · exact ⟨by rw [grad_fst_zero_v Ψ ρ hΨv z h2, norm_zero],
          by rw [grad_snd_zero_v Ψ ρ hΨv z h2, norm_zero],
          by rw [lap_snd_zero_v Ψ ρ hΨv z h2, abs_zero]⟩
      · exact ⟨by rw [grad_fst_zero_x Ψ ρ (hΨx hG) z hx, norm_zero],
          by rw [grad_snd_zero_x Ψ ρ (hΨx hG) z hx, norm_zero],
          by rw [lap_snd_zero_x Ψ ρ (hΨx hG) z hx, abs_zero]⟩
    rw [hres.1, hres.2.1, hres.2.2] at hterm
    simp only [mul_zero, add_zero] at hterm
    linarith

/-- The integral against the density measure `hDens`-type `withDensity` of a nonnegative `g`. -/
lemma integral_dens_eq (G : Geometry) {g : Phase → ℝ} (hm : Measurable g) (h0 : ∀ z, 0 ≤ g z)
    (φ : Phase → ℝ) :
    ∫ z, φ z ∂((volume.restrict G.domain).withDensity fun z => ENNReal.ofReal (g z))
      = ∫ z in G.domain, g z * φ z := by
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (g z))
    (ENNReal.measurable_ofReal.comp hm : Measurable fun z => ENNReal.ofReal (g z))
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]

/-- The integral against an initial measure, computed on the domain. -/
lemma integral_initial_eq (G : Geometry) {f : Phase → ℝ} (hm : Measurable f) (h0 : ∀ z, 0 ≤ f z)
    (hz : ∀ z, z ∉ G.domain → f z = 0) (φ : Phase → ℝ) :
    ∫ z, φ z ∂(initialMeasure f) = ∫ z in G.domain, f z * φ z := by
  unfold initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (f z))
    (ENNReal.measurable_ofReal.comp hm : Measurable fun z => ENNReal.ofReal (f z))
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _), smul_eq_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz' => by simp [hz z hz'])).symm

/-- A density of mass one on the domain gives a probability measure. -/
lemma dens_isProb (G : Geometry) {g : Phase → ℝ}
    (hmass : ∫⁻ z in G.domain, ENNReal.ofReal (g z) = 1) :
    IsProbabilityMeasure ((volume.restrict G.domain).withDensity fun z => ENNReal.ofReal (g z)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hmass

/-- A density on the domain is carried by the domain. -/
lemma dens_carried (G : Geometry) (g : Phase → ℝ) :
    ((volume.restrict G.domain).withDensity fun z => ENNReal.ofReal (g z)) G.domainᶜ = 0 := by
  rw [withDensity_apply _ (measurableSet_domain' G).compl,
    Measure.restrict_restrict (measurableSet_domain' G).compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- An initial density vanishes off the domain. -/
lemma initial_carried (G : Geometry) {f : Phase → ℝ} (hz : ∀ z, z ∉ G.domain → f z = 0) :
    initialMeasure f G.domainᶜ = 0 := by
  unfold initialMeasure
  rw [withDensity_apply _ (measurableSet_domain' G).compl]
  rw [setLIntegral_congr_fun (measurableSet_domain' G).compl (g := fun _ => 0)
    (fun z hz' => by simp [hz z hz'])]
  simp

/-- The `L¹` distance of two densities against a weight bounded on the domain. -/
lemma abs_dens_sub_le (G : Geometry) {f g φ : Phase → ℝ} (hf : Integrable f (volume.restrict G.domain))
    (hg : Integrable g (volume.restrict G.domain)) (hfm : Measurable f) (hgm : Measurable g)
    (hφm : Measurable φ) {C0 : ℝ} (hφC : ∀ z ∈ G.domain, |φ z| ≤ C0) :
    |(∫ z in G.domain, f z * φ z) - ∫ z in G.domain, g z * φ z|
      ≤ C0 * ∫ z in G.domain, |f z - g z| := by
  have hdom := measurableSet_domain' G
  have hfφ : Integrable (fun z => f z * φ z) (volume.restrict G.domain) := by
    refine Integrable.mono' (hf.norm.const_mul C0) ((hfm.mul hφm).aestronglyMeasurable)
      ((ae_restrict_iff' hdom).2 (ae_of_all _ fun z hz => ?_))
    rw [norm_mul, mul_comm C0]
    exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hφC z hz) (norm_nonneg _)
  have hgφ : Integrable (fun z => g z * φ z) (volume.restrict G.domain) := by
    refine Integrable.mono' (hg.norm.const_mul C0) ((hgm.mul hφm).aestronglyMeasurable)
      ((ae_restrict_iff' hdom).2 (ae_of_all _ fun z hz => ?_))
    rw [norm_mul, mul_comm C0]
    exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hφC z hz) (norm_nonneg _)
  have hD : Integrable (fun z => C0 * |f z - g z|) (volume.restrict G.domain) :=
    ((hf.sub hg).norm).const_mul C0
  have hpt : ∀ᵐ z ∂(volume.restrict G.domain), ‖f z * φ z - g z * φ z‖ ≤ C0 * |f z - g z| :=
    (ae_restrict_iff' hdom).2 (ae_of_all _ fun z hz => by
      rw [← sub_mul, norm_mul, mul_comm C0]
      simp only [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hφC z hz) (abs_nonneg _))
  have key := norm_integral_le_of_norm_le (f := fun z => f z * φ z - g z * φ z) hD hpt
  rw [integral_const_mul] at key
  rw [← integral_sub hfφ hgφ, ← Real.norm_eq_abs]
  exact key

/-- The same with the weight on the left. -/
lemma abs_dens_sub_le_left (G : Geometry) {f g φ : Phase → ℝ} (hf : Integrable f (volume.restrict G.domain))
    (hg : Integrable g (volume.restrict G.domain)) (hfm : Measurable f) (hgm : Measurable g)
    (hφm : Measurable φ) {C0 : ℝ} (hφC : ∀ z ∈ G.domain, |φ z| ≤ C0) :
    |(∫ z in G.domain, φ z * f z) - ∫ z in G.domain, φ z * g z|
      ≤ C0 * ∫ z in G.domain, |f z - g z| := by
  have e1 : (∫ z in G.domain, φ z * f z) = ∫ z in G.domain, f z * φ z := by
    congr 1; funext z; ring
  have e2 : (∫ z in G.domain, φ z * g z) = ∫ z in G.domain, g z * φ z := by
    congr 1; funext z; ring
  rw [e1, e2]
  exact abs_dens_sub_le G hf hg hfm hgm hφm hφC

/-- A phase test function is bounded on the domain. -/
lemma phase_bdd_dom (G : Geometry) {Ψ : Phase → ℝ} (hΨ : IsPhaseTest G Ψ) :
    ∃ C : ℝ, ∀ z ∈ G.domain, |Ψ z| ≤ C := by
  obtain ⟨ρ, hρ, hΨv, hΨx⟩ := exists_radius_phase G Ψ hΨ
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Pos) ρ).prod (isCompact_closedBall (0 : Pos) ρ)).exists_bound_of_continuousOn
    (hΨ.1.continuous.continuousOn)
  refine ⟨max C 0, fun z hz => ?_⟩
  by_cases hzK : z ∈ Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ
  · have := hC z hzK
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [zero_off_box G Ψ ρ hρ hΨv hΨx z hz hzK]
    simp

/-- The `L¹` trace, in real form. -/
lemma trace_real {I : Interaction} {T : ℝ≥0} (hT : 0 < T) {α Mα Λ : ℝ} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hfI : IsInitialDensity I.geom α Mα Λ fIn) (hS : IsSmoothProbSolution I T fIn h) :
    Tendsto (fun t => ∫ z in I.geom.domain, |h t z - fIn z|) (𝓝[>] 0) (𝓝 0) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hfm : Measurable fIn := hfI.1
  have hf0 : ∀ z, 0 ≤ fIn z := hfI.2.1
  have hfdom : ∫⁻ z in I.geom.domain, ENNReal.ofReal (fIn z) = 1 := initial_domain_mass hfI
  have htr := trace_L1 hT hfI hS
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∫ z in I.geom.domain, |h t z - fIn z|
      = (∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z|).toReal := by
    filter_upwards [Ioo_mem_nhdsGT hT'] with t ht
    refine integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z => abs_nonneg _) ?_
    exact (continuous_abs.measurable.comp ((slice_integrable_meas hS ht).2.sub hfm)).aestronglyMeasurable
  have hd : Tendsto (fun t => (∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z|).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (ENNReal.tendsto_toReal (a := 0) ENNReal.zero_ne_top).comp htr
    rw [ENNReal.toReal_zero] at this
    exact this
  exact hd.congr' (by filter_upwards [heq] with t ht; exact ht.symm)

/-- Narrow continuity of the curve `hFam` on `[0,T']`. -/
lemma narrow_cont {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ} {α Mα Λ : ℝ}
    (hfI : IsInitialDensity I.geom α Mα Λ fIn) (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0}
    (hT' : (T' : ℝ) < T) (φ : Phase → ℝ) (hφ : IsPhaseBCF I.geom φ) :
    ContinuousOn (fun t => ∫ z, φ z ∂(hFam I fIn h t)) (Icc (0 : ℝ) T') := by
  obtain ⟨C0, hC0⟩ := hφ.2.1
  have hφm : Measurable φ := hφ.1.measurable
  have hT0 : (0 : ℝ) < T := lt_of_le_of_lt (NNReal.coe_nonneg T') hT'
  have hTpos : 0 < T := by exact_mod_cast hT0
  have hF_pos : ∀ t ∈ Ioo (0 : ℝ) T, ∫ z, φ z ∂(hFam I fIn h t)
      = ∫ z in I.geom.domain, h t z * φ z := by
    intro t ht
    simp only [hFam, not_le.2 ht.1, ↓reduceIte]
    unfold hDens
    exact integral_dens_eq I.geom ((slice_contDiff hS ht).continuous.measurable) (hS.nonneg t ht) φ
  have hGc : ∀ t0 ∈ Ioo (0 : ℝ) T, ContinuousAt (fun s => ∫ z in I.geom.domain, h s z * φ z) t0 := by
    intro t0 ht0
    have hL := L1_slice_cont hS ht0
    rw [nhdsWithin_eq_nhds.2 (Ioo_mem_nhds ht0.1 ht0.2)] at hL
    unfold ContinuousAt
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_
      (by simpa using hL.const_mul C0)
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with s hs
    rw [Real.norm_eq_abs]
    exact abs_dens_sub_le I.geom (slice_integrable_meas hS hs).1 (slice_integrable_meas hS ht0).1
      (slice_integrable_meas hS hs).2 (slice_integrable_meas hS ht0).2 hφm (fun z _ => hC0 z)
  have hcont : ∀ t0 ∈ Ioo (0 : ℝ) T, ContinuousAt (fun t => ∫ z, φ z ∂(hFam I fIn h t)) t0 := by
    intro t0 ht0
    refine (hGc t0 ht0).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with s hs
    exact hF_pos s hs
  have hzero : ContinuousWithinAt (fun t => ∫ z, φ z ∂(hFam I fIn h t)) (Ici (0 : ℝ)) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have hF0 : ∫ z, φ z ∂(hFam I fIn h 0) = ∫ z in I.geom.domain, fIn z * φ z := by
      simp only [hFam, le_refl, ↓reduceIte]
      exact integral_initial_eq I.geom hfI.1 hfI.2.1 hfI.2.2.2.1 φ
    have hfI1 : Integrable fIn (volume.restrict I.geom.domain) :=
      integrable_dom_of_lintegral hfI.1 hfI.2.1 (by rw [initial_domain_mass hfI]; exact ENNReal.one_ne_top)
    show Tendsto (fun t => ∫ z, φ z ∂(hFam I fIn h t)) (𝓝[>] 0) (𝓝 (∫ z, φ z ∂(hFam I fIn h 0)))
    rw [hF0, tendsto_iff_norm_sub_tendsto_zero]
    have hD := trace_real hTpos hfI hS
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ (by simpa using hD.const_mul C0)
    filter_upwards [Ioo_mem_nhdsGT hT0] with t ht
    have ht' : t ∈ Ioo (0 : ℝ) T := ht
    rw [hF_pos t ht', Real.norm_eq_abs]
    exact abs_dens_sub_le I.geom (slice_integrable_meas hS ht').1 hfI1 (slice_integrable_meas hS ht').2
      hfI.1 hφm (fun z _ => hC0 z)
  intro t0 ht0
  by_cases hz : t0 = 0
  · subst hz
    exact (hzero.mono Icc_subset_Ici_self)
  · have hpos : 0 < t0 := lt_of_le_of_ne ht0.1 (Ne.symm hz)
    exact (hcont t0 ⟨hpos, lt_of_le_of_lt ht0.2 hT'⟩).continuousWithinAt

/-- **R3.21 (`weak_form_zero`).** The weak equation down to `t = 0` once `h ≤ Λ` and `E[h]` is bounded on `(0,T']`
(the initial test, via `trace_L1`; the TeX's "tightness"). -/
theorem weak_form_zero (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ) {α Mα Λ : ℝ}
    (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) {CE : ℝ}
    (hh : ∀ t ∈ Ioc (0 : ℝ) T', ∀ z, h t z ≤ Λ) (hE : ∀ t ∈ Ioc (0 : ℝ) T', ∀ x, ‖fieldOf I h t x‖ ≤ CE)
    (Ψ : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T') :
    IntervalIntegrable (fun s => ∫ z, pdeOp I (Efield I T h s) Ψ z ∂(hFam I fIn h s)) volume 0 t ∧
      ∫ z, Ψ z ∂(hFam I fIn h t) = ∫ z, Ψ z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (Efield I T h s) Ψ z ∂(hFam I fIn h s) := by
  have hTt : t < T := lt_of_le_of_lt ht.2 hT'
  have ht0 : 0 < t := ht.1
  have hT0' : (0 : ℝ) < T := lt_trans ht0 hTt
  have hTNN : 0 < T := by exact_mod_cast hT0'
  have hIoo : ∀ s ∈ Ioc (0 : ℝ) T', s ∈ Ioo (0 : ℝ) T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hT'⟩
  set F : ℝ → ℝ := fun s => ∫ z, pdeOp I (Efield I T h s) Ψ z ∂(hFam I fIn h s) with hFdef
  have hEq : ∀ s ∈ Ioo (0 : ℝ) T, Efield I T h s = fieldOf I h s := by
    intro s hs
    funext x
    simp [Efield, hs]
  have hG : ∀ s ∈ Ioo (0 : ℝ) T, F s = ∫ z in I.geom.domain, pdeOp I (fieldOf I h s) Ψ z * h s z := by
    intro s hs
    simp only [hFdef]
    rw [hEq s hs]
    simp only [hFam, not_le.2 hs.1, ↓reduceIte]
    unfold hDens
    rw [integral_dens_eq I.geom ((slice_contDiff hS hs).continuous.measurable) (hS.nonneg s hs)
      (fun z => pdeOp I (fieldOf I h s) Ψ z)]
    congr 1
    funext z
    ring
  have hdens : ∀ s ∈ Ioo (0 : ℝ) T, ∫ z, Ψ z ∂(hFam I fIn h s) = ∫ z in I.geom.domain, Ψ z * h s z := by
    intro s hs
    simp only [hFam, not_le.2 hs.1, ↓reduceIte]
    unfold hDens
    rw [integral_dens_eq I.geom ((slice_contDiff hS hs).continuous.measurable) (hS.nonneg s hs) Ψ]
    congr 1
    funext z
    ring
  obtain ⟨M, hM⟩ := pdeOp_bdd I hΨ CE
  set M₁ : ℝ := max M 0 with hM₁
  have hM₁0 : 0 ≤ M₁ := le_max_right _ _
  -- uniform bound of `F` on `(0,T']`
  have hbd : ∀ s ∈ Ioc (0 : ℝ) T', ‖F s‖ ≤ M₁ := by
    intro s hs
    have hsO := hIoo s hs
    rw [hG s hsO]
    have hint : Integrable (fun z => M₁ * h s z) (volume.restrict I.geom.domain) :=
      (slice_integrable_meas hS hsO).1.const_mul M₁
    have hpt : ∀ᵐ z ∂(volume.restrict I.geom.domain),
        ‖pdeOp I (fieldOf I h s) Ψ z * h s z‖ ≤ M₁ * h s z :=
      (ae_restrict_iff' (measurableSet_domain' I.geom)).2 (ae_of_all _ fun z hz => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hS.nonneg s hsO z)]
        have hP : |pdeOp I (fieldOf I h s) Ψ z| ≤ M₁ :=
          (hM (fieldOf I h s) (hE s hs) z hz).trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hP (hS.nonneg s hsO z))
    have key := norm_integral_le_of_norm_le (f := fun z => pdeOp I (fieldOf I h s) Ψ z * h s z) hint hpt
    refine key.trans (le_of_eq ?_)
    rw [integral_const_mul, integral_dom_eq_one_of (slice_integrable_meas hS hsO).1 (hS.nonneg s hsO)
      (hS.mass s hsO), mul_one]
  -- interval integrability on `(0,t]`
  have hfi : ∀ n : ℕ, IntegrableOn F (Ioc (1 / ((n : ℝ) + 1)) t) := by
    intro n
    by_cases hn : 1 / ((n : ℝ) + 1) < t
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hWP := (weak_eq_pos hS Ψ hΨ hpos hn hTt).1
      have hGi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hn.le).1 hWP
      exact hGi.congr_fun (fun τ hτ => (hG τ ⟨lt_of_lt_of_le hpos hτ.1.le, lt_of_le_of_lt hτ.2 hTt⟩).symm)
        measurableSet_Ioc
    · rw [Ioc_eq_empty hn]
      exact integrableOn_empty
  have hIF : IntervalIntegrable F volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (l := atTop)
      (a := fun n : ℕ => 1 / ((n : ℝ) + 1)) (I := M₁ * t) hfi tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n => ?_)
    by_cases hn : 1 / ((n : ℝ) + 1) < t
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      calc ∫ x in Ioc (1 / ((n : ℝ) + 1)) t, ‖F x‖
          ≤ ∫ x in Ioc (1 / ((n : ℝ) + 1)) t, M₁ :=
            setIntegral_mono_on (hfi n).norm (integrableOn_const (by simp)) measurableSet_Ioc
              (fun x hx => hbd x ⟨lt_trans hpos hx.1, hx.2.trans ht.2⟩)
        _ = M₁ * (t - 1 / ((n : ℝ) + 1)) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hn.le, smul_eq_mul, mul_comm]
        _ ≤ M₁ * t := mul_le_mul_of_nonneg_left (by linarith) hM₁0
    · rw [Ioc_eq_empty hn, setIntegral_empty]
      exact mul_nonneg hM₁0 ht0.le
  -- splitting the time integral at `s`
  have hsub : ∀ s ∈ Ioo (0 : ℝ) t, (∫ τ in (0 : ℝ)..s, F τ) + ∫ τ in s..t, F τ = ∫ τ in (0 : ℝ)..t, F τ := by
    intro s hs
    have h1 : IntervalIntegrable F volume 0 s := hIF.mono_set (by
      rw [uIcc_of_le hs.1.le, uIcc_of_le ht0.le]; exact Icc_subset_Icc le_rfl hs.2.le)
    have h2 : IntervalIntegrable F volume s t := hIF.mono_set (by
      rw [uIcc_of_le hs.2.le, uIcc_of_le ht0.le]; exact Icc_subset_Icc hs.1.le le_rfl)
    exact intervalIntegral.integral_add_adjacent_intervals h1 h2
  -- the weak identity at `s`
  set R : ℝ → ℝ := fun s => ∫ z in I.geom.domain, Ψ z * h s z with hRdef
  have hkey : ∀ s ∈ Ioo (0 : ℝ) t,
      R s + ((∫ τ in (0 : ℝ)..t, F τ) - ∫ τ in (0 : ℝ)..s, F τ) = R t := by
    intro s hs
    have hw := (weak_eq_pos hS Ψ hΨ hs.1 hs.2 hTt).2
    have hc : ∫ τ in s..t, F τ = ∫ τ in s..t, ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * h τ z := by
      refine intervalIntegral.integral_congr (fun τ hτ => hG τ ?_)
      rw [uIcc_of_le hs.2.le] at hτ
      exact ⟨lt_of_lt_of_le hs.1 hτ.1, lt_of_le_of_lt hτ.2 hTt⟩
    have hsplit := hsub s hs
    simp only [hRdef]
    linarith [hw, hc, hsplit]
  -- the limits as `s → 0+`
  obtain ⟨CΨ, hCΨ⟩ := phase_bdd_dom I.geom hΨ
  have hΨm : Measurable Ψ := hΨ.1.continuous.measurable
  have hfI1 : Integrable fIn (volume.restrict I.geom.domain) :=
    integrable_dom_of_lintegral hfI.1 hfI.2.1 (by rw [initial_domain_mass hfI]; exact ENNReal.one_ne_top)
  have hR : Tendsto R (𝓝[>] 0) (𝓝 (∫ z in I.geom.domain, Ψ z * fIn z)) := by
    have hD := trace_real hTNN hfI hS
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ (by simpa using hD.const_mul CΨ)
    filter_upwards [Ioo_mem_nhdsGT hT0'] with s hs
    have hsO : s ∈ Ioo (0 : ℝ) T := hs
    rw [Real.norm_eq_abs]
    exact abs_dens_sub_le_left I.geom (slice_integrable_meas hS hsO).1 hfI1 (slice_integrable_meas hS hsO).2
      hfI.1 hΨm (fun z hz => hCΨ z hz)
  have hI0 : Tendsto (fun s => ∫ τ in (0 : ℝ)..s, F τ) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => M₁ * |s - 0|) := by fun_prop
    have hlim : Tendsto (fun s : ℝ => M₁ * |s - 0|) (𝓝[>] 0) (𝓝 0) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [sub_zero]
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim
    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
    rw [sub_zero, Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := M₁) (f := F)
      (fun x hx => by
        rw [uIoc_of_le hs.1.le] at hx
        exact hbd x ⟨hx.1, hx.2.trans (hs.2.le.trans ht.2)⟩)
    simpa [sub_zero, abs_of_pos hs.1] using this
  have hsum : Tendsto (fun s => R s + ((∫ τ in (0 : ℝ)..t, F τ) - ∫ τ in (0 : ℝ)..s, F τ)) (𝓝[>] 0)
      (𝓝 ((∫ z in I.geom.domain, Ψ z * fIn z) + ((∫ τ in (0 : ℝ)..t, F τ) - 0))) :=
    hR.add (tendsto_const_nhds.sub hI0)
  have heq : (fun _ : ℝ => R t) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun s => R s + ((∫ τ in (0 : ℝ)..t, F τ) - ∫ τ in (0 : ℝ)..s, F τ)) := by
    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
    exact (hkey s hs).symm
  have hlimeq := tendsto_nhds_unique (tendsto_const_nhds.congr' heq) hsum
  have hinit : ∫ z, Ψ z ∂(initialMeasure fIn) = ∫ z in I.geom.domain, Ψ z * fIn z := by
    rw [integral_initial_eq I.geom hfI.1 hfI.2.1 hfI.2.2.2.1 Ψ]
    congr 1
    funext z
    ring
  refine ⟨hIF, ?_⟩
  rw [hdens t (hIoo t ht), hinit]
  simp only [hRdef] at hlimeq
  linarith [hlimeq]

/-- **R3.22 (`hFam_basic`).** Probability, support, initial value and narrow continuity of the curve `hFam` on `[0,T']`. -/
theorem hFam_basic (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ) {α Mα Λ : ℝ}
    (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) :
    (∀ t ∈ Icc (0 : ℝ) T', IsProbabilityMeasure (hFam I fIn h t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T', hFam I fIn h t I.geom.domainᶜ = 0) ∧ hFam I fIn h 0 = initialMeasure fIn ∧
      ∀ φ : Phase → ℝ, IsPhaseBCF I.geom φ → ContinuousOn (fun t => ∫ z, φ z ∂(hFam I fIn h t)) (Icc (0 : ℝ) T') := by
  have hdens : ∀ t ∈ Icc (0 : ℝ) T', 0 < t → t ∈ Ioo (0 : ℝ) T := fun t ht h0 =>
    ⟨h0, lt_of_le_of_lt ht.2 hT'⟩
  refine ⟨?_, ?_, ?_, fun φ hφ => narrow_cont hfI hS hT' φ hφ⟩
  · intro t ht
    by_cases h0 : t ≤ 0
    · have : t = 0 := le_antisymm h0 ht.1
      subst this
      simp only [hFam, le_refl, ↓reduceIte]
      exact initialMeasure_isProbabilityMeasure hfI
    · have ht0 : 0 < t := not_le.1 h0
      have ht' := hdens t ht ht0
      simp only [hFam, h0, ↓reduceIte]
      unfold hDens
      exact dens_isProb I.geom (hS.mass t ht')
  · intro t ht
    by_cases h0 : t ≤ 0
    · have : t = 0 := le_antisymm h0 ht.1
      subst this
      simp only [hFam, le_refl, ↓reduceIte]
      exact initial_carried I.geom hfI.2.2.2.1
    · simp only [hFam, h0, ↓reduceIte]
      exact dens_carried I.geom (h t)
  · simp [hFam]

/-- **R3.22 (`Efield_identified`).** The field of `hFam` is the canonical field on `(0,T']`, and it is bounded on `[0,T']`. -/
theorem Efield_identified (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ)
    (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) {CE : ℝ}
    (hCE : 0 ≤ CE) (hE : ∀ t ∈ Ioc (0 : ℝ) T', ∀ x, ‖fieldOf I h t x‖ ≤ CE) :
    (∀ t ∈ Ioc (0 : ℝ) T', ∀ x : Pos, Efield I T h t x = canonicalField I (hFam I fIn h) t x) ∧
      (∀ t ∈ Icc (0 : ℝ) T', ∀ x : Pos, ‖Efield I T h t x‖ ≤ CE) := by
  constructor
  · intro t ht x
    have ht' : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, lt_of_le_of_lt ht.2 hT'⟩
    have hm : Measurable (h t) := (slice_contDiff hS ht').continuous.measurable
    have hf : hFam I fIn h t
        = (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h t z)) := by
      simp only [hFam, not_le.2 ht.1, ↓reduceIte]
      rfl
    have hid := canonicalField_eq I h (hFam I fIn h) t hf (ae_of_all _ fun z => hS.nonneg t ht' z) hm
      (slice_integrable_meas hS ht').1 x
    unfold Efield
    simp only [ht', ↓reduceIte]
    exact hid.symm
  · intro t ht x
    by_cases h0 : 0 < t
    · have ht2 : t ∈ Ioc (0 : ℝ) T' := ⟨h0, ht.2⟩
      have ht' : t ∈ Ioo (0 : ℝ) T := ⟨h0, lt_of_le_of_lt ht.2 hT'⟩
      unfold Efield
      simp only [ht', ↓reduceIte]
      exact hE t ht2 x
    · have : t = 0 := le_antisymm (not_lt.1 h0) ht.1
      subst this
      simp [Efield, hCE]

/-- Product form of the restriction of the volume to the domain. -/
lemma restrict_dom_eq (G : Geometry) :
    (volume : Measure Phase).restrict G.domain
      = (volume.restrict G.cell).prod (volume : Measure Pos) := by
  rw [show G.domain = G.cell ×ˢ (Set.univ : Set Pos) from rfl,
    show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    ← Measure.prod_restrict, Measure.restrict_univ]

/-- The kernel integral `∫_cell ρ(y) |K(x - y)| dy`. -/
noncomputable def kerLint (I : Interaction) (ρ : Pos → ℝ) (x : Pos) : ℝ≥0∞ :=
  ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ

lemma measurable_kerLint (I : Interaction) {ρ : Pos → ℝ} (hρm : Measurable ρ) :
    Measurable (kerLint I ρ) := by
  unfold kerLint
  refine Measurable.lintegral_prod_right'
    (f := fun p : Pos × Pos => ENNReal.ofReal (ρ p.2) * ‖I.K (p.1 - p.2)‖ₑ) ?_
  exact (ENNReal.measurable_ofReal.comp (hρm.comp measurable_snd)).mul
    (((kernel_measurable I).comp (measurable_fst.sub measurable_snd)).eNorm)

/-- For a density `ρ` on the cell with mass at most one, `kerLint I ρ x` is finite for
Lebesgue-a.e. `x` in the cell (Tonelli over countably many unit balls). -/
lemma ae_kerLint_finite (I : Interaction) {ρ : Pos → ℝ} (hρm : Measurable ρ)
    (hrmass : ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) ≤ 1) :
    ∀ᵐ x ∂(volume.restrict I.geom.cell), kerLint I ρ x < ⊤ := by
  have hF2 : Measurable fun p : Pos × Pos => ENNReal.ofReal (ρ p.2) * ‖I.K (p.1 - p.2)‖ₑ :=
    (ENNReal.measurable_ofReal.comp (hρm.comp measurable_snd)).mul
      (((kernel_measurable I).comp (measurable_fst.sub measurable_snd)).eNorm)
  have hball : ∀ n : Pos, ∀ᵐ x ∂(volume.restrict (Metric.closedBall n 1)), kerLint I ρ x < ⊤ := by
    intro n
    obtain ⟨M, hMt, hM⟩ := kernel_ball_bound I n
    have hint : ∫⁻ x in Metric.closedBall n 1, kerLint I ρ x ≠ ⊤ := by
      refine ne_top_of_le_ne_top hMt ?_
      calc ∫⁻ x in Metric.closedBall n 1, kerLint I ρ x
          = ∫⁻ x in Metric.closedBall n 1, ∫⁻ y in I.geom.cell,
              ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ := rfl
        _ = ∫⁻ y in I.geom.cell, ∫⁻ x in Metric.closedBall n 1,
              ENNReal.ofReal (ρ y) * ‖I.K (x - y)‖ₑ :=
            lintegral_lintegral_swap hF2.aemeasurable
        _ ≤ ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) * M := by
            refine lintegral_mono fun y => ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul_of_nonneg_left (hM y) zero_le
        _ = (∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y)) * M := lintegral_mul_const' _ _ hMt
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right hrmass zero_le
        _ = M := one_mul M
    exact ae_lt_top' (measurable_kerLint I hρm).aemeasurable hint
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense (α := Pos)
  have := hsc.to_subtype
  have hU : ∀ᵐ x ∂(volume.restrict (⋃ n : s, Metric.closedBall (n : Pos) 1)),
      kerLint I ρ x < ⊤ :=
    (ae_restrict_iUnion_iff (fun n : s => Metric.closedBall (n : Pos) 1) _).2 fun n => hball n
  have hUniv : (⋃ n : s, Metric.closedBall (n : Pos) 1) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn, hd⟩ := Metric.mem_closure_iff.1 (hsd x) 1 one_pos
    exact mem_iUnion.2 ⟨⟨n, hn⟩, mem_closedBall.2 hd.le⟩
  rw [hUniv, Measure.restrict_univ] at hU
  exact ae_restrict_of_ae hU

/-- **Integrability of the field kernel against the marginal.** For a nonnegative `h` with mass one on
the domain, `K(x - ·)` is integrable against the position marginal of `h dz` for almost every `x`. -/
theorem marginal_kernel_ae (I : Interaction) {h : Phase → ℝ} (hm : Measurable h) (hnn : ∀ z, 0 ≤ h z)
    (hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h z) = 1) :
    ∀ᵐ x ∂(marginalX ((volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h z)))),
      Integrable (fun y => I.K (x - y))
        (marginalX ((volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h z)))) := by
  set μ := (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h z)) with hμ
  set ρ := rhoOf h with hρdef
  have hρm : Measurable ρ := measurable_rhoOf hm
  have hρ0 : ∀ y, 0 ≤ ρ y := fun y => integral_nonneg fun v => hnn _
  have hmeasOf : Measurable fun z => ENNReal.ofReal (h z) := ENNReal.measurable_ofReal.comp hm
  have hrmass : ∫⁻ y in I.geom.cell, ENNReal.ofReal (ρ y) ≤ 1 := by
    refine le_of_le_of_eq ?_ hmass
    rw [restrict_dom_eq I.geom, lintegral_prod _ hmeasOf.aemeasurable]
    refine lintegral_mono fun y => ?_
    exact ofReal_integral_le_lintegral_nonneg (μ := volume) (fun v => h (y, v)) (fun v => hnn _)
  have hint : Integrable h (volume.restrict I.geom.domain) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_eq_of_lt (lintegral_congr fun z => Real.eNorm_of_nonneg (hnn z)) ?_
    rw [hmass]
    exact ENNReal.one_lt_top
  have hnn' : ∀ᵐ z ∂(volume.restrict I.geom.domain), 0 ≤ h z := ae_of_all _ hnn
  have hQint : ∀ x, kerLint I ρ x < ⊤ → Integrable (fun y => I.K (x - y)) (marginalX μ) := by
    intro x hx
    unfold kerLint at hx
    have h1 : Integrable (fun y => ρ y • I.K (x - y)) (volume.restrict I.geom.cell) := by
      refine ⟨(hρm.smul ((kernel_measurable I).comp (measurable_const.sub measurable_id))).aestronglyMeasurable,
        ?_⟩
      unfold HasFiniteIntegral
      refine lt_of_eq_of_lt (lintegral_congr fun y => ?_) hx
      rw [eNorm_smul, Real.eNorm_of_nonneg (hρ0 y)]
    have h2 := (integrable_dom_iff I hm hint hnn' x).2 h1
    have hB : Integrable (fun z : Phase => I.K (x - z.1)) μ ↔
        Integrable (fun z : Phase => h z • I.K (x - z.1)) (volume.restrict I.geom.domain) := by
      rw [hμ]
      refine (integrable_withDensity_iff_integrable_smul
        (f := fun z => (h z).toNNReal) hm.real_toNNReal).trans ?_
      refine integrable_congr ?_
      filter_upwards [hnn'] with z hz
      simp only [NNReal.smul_def, Real.coe_toNNReal _ hz]
    have hA : Integrable (fun y => I.K (x - y)) (marginalX μ) ↔
        Integrable (fun z : Phase => I.K (x - z.1)) μ := by
      unfold marginalX
      exact integrable_map_measure
        ((kernel_measurable I).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        measurable_fst.aemeasurable
    exact hA.2 (hB.2 h2)
  have hae : ∀ᵐ x ∂(volume.restrict I.geom.cell), kerLint I ρ x < ⊤ :=
    ae_kerLint_finite I hρm hrmass
  have hprod : ∀ᵐ z ∂((volume.restrict I.geom.cell).prod (volume : Measure Pos)),
      kerLint I ρ z.1 < ⊤ := by
    rw [ae_iff]
    have hs : {z : Phase | ¬ kerLint I ρ z.1 < ⊤}
        = {x : Pos | ¬ kerLint I ρ x < ⊤} ×ˢ (univ : Set Pos) := by
      ext z
      simp
    rw [hs, Measure.prod_prod, ae_iff.1 hae, zero_mul]
  have hdomAE : ∀ᵐ z ∂(volume.restrict I.geom.domain), kerLint I ρ z.1 < ⊤ := by
    rw [restrict_dom_eq I.geom]
    exact hprod
  have hμAE : ∀ᵐ z ∂μ, kerLint I ρ z.1 < ⊤ := by
    rw [hμ, ae_withDensity_iff hmeasOf]
    exact hdomAE.mono fun z hz _ => hz
  have hQmeas : Measurable (kerLint I ρ) := measurable_kerLint I hρm
  have hmargAE : ∀ᵐ x ∂(marginalX μ), kerLint I ρ x < ⊤ := by
    unfold marginalX
    exact (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_lt hQmeas measurable_const)).2 hμAE
  exact hmargAE.mono fun x hx => hQint x hx

/-- **R3.23 (`smooth_isProbSolution`).** The smooth probability solution `h` on `[0, T)` is, on
`[0, T']` with `T' < T`, a probability solution in the sense of `IsProbSolution`, with field
`Efield I T h`. -/
theorem smooth_isProbSolution (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ)
    {α Mα Λ : ℝ} (hfI : IsInitialDensity I.geom α Mα Λ fIn)
    (hS : IsSmoothProbSolution I T fIn h) {T' : ℝ≥0} (hT' : (T' : ℝ) < T) {CE : ℝ}
    (hh : ∀ t ∈ Ioc (0 : ℝ) T', ∀ z, h t z ≤ Λ) (hE : ∀ t ∈ Ioc (0 : ℝ) T', ∀ x, ‖fieldOf I h t x‖ ≤ CE) :
    IsProbSolution I T' fIn (hFam I fIn h) (Efield I T h) := by
  obtain ⟨hprob, hcar, hinit, hnarrow⟩ := hFam_basic I T fIn h hfI hS hT'
  have hE' : ∀ t ∈ Ioc (0 : ℝ) T', ∀ x, ‖fieldOf I h t x‖ ≤ max CE 0 :=
    fun t ht x => (hE t ht x).trans (le_max_left _ _)
  obtain ⟨hEq, hEb⟩ := Efield_identified I T fIn h hS hT' (le_max_right CE 0) hE'
  have hfieldId : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T')),
      ∀ᵐ x ∂(marginalX (hFam I fIn h t)),
        Integrable (fun y => I.K (x - y)) (marginalX (hFam I fIn h t)) ∧
          Efield I T h t x = ∫ y, I.K (x - y) ∂(marginalX (hFam I fIn h t)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_
    have hsO : t ∈ Ioo (0 : ℝ) T := ⟨ht.1, lt_trans ht.2 hT'⟩
    have hfam : hFam I fIn h t
        = (volume.restrict I.geom.domain).withDensity (fun z => ENNReal.ofReal (h t z)) := by
      simp only [hFam, not_le.2 ht.1, ↓reduceIte]
      rfl
    have hmarg : ∀ᵐ x ∂(marginalX (hFam I fIn h t)),
        Integrable (fun y => I.K (x - y)) (marginalX (hFam I fIn h t)) := by
      rw [hfam]
      exact marginal_kernel_ae I (slice_integrable_meas hS hsO).2 (fun z => hS.nonneg t hsO z)
        (hS.mass t hsO)
    have hEq' : ∀ x, Efield I T h t x = ∫ y, I.K (x - y) ∂(marginalX (hFam I fIn h t)) :=
      fun x => hEq t ⟨ht.1, ht.2.le⟩ x
    filter_upwards [hmarg] with x hx
    exact ⟨hx, hEq' x⟩
  have hweak : ∀ φ : Phase → ℝ, IsPhaseTest I.geom φ → ∀ t ∈ Set.Icc (0 : ℝ) T',
      IntervalIntegrable (fun s => ∫ z, pdeOp I (Efield I T h s) φ z ∂(hFam I fIn h s)) volume 0 t ∧
        ∫ z, φ z ∂(hFam I fIn h t) = ∫ z, φ z ∂(initialMeasure fIn)
          + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (Efield I T h s) φ z ∂(hFam I fIn h s) := by
    intro φ hφ t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      refine ⟨by simp [IntervalIntegrable], ?_⟩
      rw [hinit, intervalIntegral.integral_same, add_zero]
    · exact weak_form_zero I T fIn h hfI hS hT' (CE := max CE 0) hh hE' φ hφ ⟨h0, ht.2⟩
  exact ⟨hprob, hcar, hinit, hnarrow, ⟨max CE 0, hEb⟩, (field_basic hS).2, hfieldId, hweak⟩

end VPFPChaos.Remark3
