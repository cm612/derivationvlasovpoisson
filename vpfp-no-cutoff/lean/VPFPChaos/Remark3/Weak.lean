module

public import VPFPChaos.Remark3.Ibp
public import VPFPChaos.Remark3.Field

/-! # The weak formulation in time (Remark 3, R3.12-R3.13)

For a smooth probability solution `h` and a smooth concave `Θ`, the pointwise chain rule `concave_chain`
turns the time integral of `∫ Ψ Θ(h)` into the generator `pdeOp` applied to `Ψ`, up to a nonnegative
remainder. The continuity lemmas here give the joint regularity of `h` on `(0,T) × Phase` that the
time integrations need. -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology Asymptotics
open VPFPChaos
open scoped NNReal ENNReal

variable {I : Interaction} {T : ℝ≥0} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}

/-- For a fixed time in `(0,T)` the solution is smooth in the phase variable. -/
theorem slice_contDiff (hS : IsSmoothProbSolution I T fIn h) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) T) :
    ContDiff ℝ (⊤ : ℕ∞) (h τ) := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) ((fun p : ℝ × Phase => h p.1 p.2) ∘ fun z : Phase => (τ, z)) univ :=
    hS.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z _ => ⟨hτ, trivial⟩)
  exact contDiffOn_univ.1 h1

/-- The time derivative of `Θ (h · z)` is jointly continuous on `(0,T) × Phase`. -/
theorem continuousOn_time_deriv (hS : IsSmoothProbSolution I T fIn h) (Θ : ℝ → ℝ)
    (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) :
    ContinuousOn (fun q : ℝ × Phase => deriv (fun s => Θ (h s q.2)) q.1)
      (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)) := by
  have hΦc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => Θ (h p.1 p.2)) (Ioo (0 : ℝ) T ×ˢ univ) :=
    hΘ.comp_contDiffOn hS.smooth
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hcont := hΦc.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hc1 : ContinuousOn (fun q : ℝ × Phase =>
      fderiv ℝ (fun p : ℝ × Phase => Θ (h p.1 p.2)) q ((1 : ℝ), (0 : Phase)))
      (Ioo (0 : ℝ) T ×ˢ univ) := hcont.clm_apply continuousOn_const
  refine hc1.congr ?_
  intro q hq
  have hd : HasFDerivAt (fun p : ℝ × Phase => Θ (h p.1 p.2)) (fderiv ℝ (fun p : ℝ × Phase => Θ (h p.1 p.2)) q)
      q := ((hΦc.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hq)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : Phase)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  exact (hd.comp_hasDerivAt q.1 hl).deriv

/-- The velocity gradient of `h` is jointly continuous on `(0,T) × Phase`. -/
theorem continuousOn_grad_v (hS : IsSmoothProbSolution I T fIn h) :
    ContinuousOn (fun q : ℝ × Phase => gradient (fun v => h q.1 (q.2.1, v)) q.2.2)
      (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)) := by
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hcont := hS.smooth.continuousOn_fderiv_of_isOpen hopen (by simp)
  let L : Pos →L[ℝ] (ℝ × Phase) :=
    (0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))
  have hfun : ContinuousOn (fun q : ℝ × Phase => (fderiv ℝ (fun p : ℝ × Phase => h p.1 p.2) q).comp L)
      (Ioo (0 : ℝ) T ×ˢ univ) := hcont.clm_comp continuousOn_const
  have hc2 := (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn hfun
  refine hc2.congr ?_
  intro q hq
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × Phase => h p.1 p.2) q :=
    (hS.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hq)
  have hA : HasFDerivAt (fun v : Pos => ((q.1, (q.2.1, v)) : ℝ × Phase)) L q.2.2 :=
    (hasFDerivAt_const q.1 q.2.2).prodMk ((hasFDerivAt_const q.2.1 q.2.2).prodMk (hasFDerivAt_id q.2.2))
  have hdiff' : HasFDerivAt (fun p : ℝ × Phase => h p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => h p.1 p.2) q) (q.1, (q.2.1, q.2.2)) := hdiff.hasFDerivAt
  have hcomp : HasFDerivAt ((fun p : ℝ × Phase => h p.1 p.2) ∘ fun v : Pos => (q.1, (q.2.1, v)))
      ((fderiv ℝ (fun p : ℝ × Phase => h p.1 p.2) (q.1, (q.2.1, q.2.2))).comp L) q.2.2 :=
    HasFDerivAt.comp q.2.2 hdiff' hA
  have hd : fderiv ℝ (fun v : Pos => h q.1 (q.2.1, v)) q.2.2
      = (fderiv ℝ (fun p : ℝ × Phase => h p.1 p.2) q).comp L := hcomp.fderiv
  show gradient (fun v : Pos => h q.1 (q.2.1, v)) q.2.2 = _
  unfold gradient
  rw [hd]
  rfl

/-- The `iteratedDeriv 2 Θ` factor is jointly continuous along the solution. -/
theorem continuousOn_iter2 (hS : IsSmoothProbSolution I T fIn h) (Θ : ℝ → ℝ)
    (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ) :
    ContinuousOn (fun q : ℝ × Phase => iteratedDeriv 2 Θ (h q.1 q.2))
      (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)) :=
  ((hΘ.continuous_iteratedDeriv 2 (by simp)).comp_continuousOn hS.smooth.continuousOn)

/-- A phase function vanishing for large velocities (and large positions on the whole space) vanishes on
the domain outside the box of radius `ρ`. -/
theorem zero_off_box (G : Geometry) (F : Phase → ℝ) (ρ : ℝ) (hρ : 2 ≤ ρ)
    (hv : ∀ z : Phase, ρ < ‖z.2‖ → F z = 0)
    (hx : G = .whole → ∀ z : Phase, ρ < ‖z.1‖ → F z = 0) :
    ∀ z ∈ G.domain, z ∉ (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) → F z = 0 := by
  rintro z hz hzb
  by_cases h2 : ρ < ‖z.2‖
  · exact hv z h2
  have h2' : ‖z.2‖ ≤ ρ := not_lt.1 h2
  unfold Geometry.domain at hz
  cases G with
  | whole =>
    apply hx rfl z
    by_contra h1
    exact hzb ⟨mem_closedBall_zero_iff.2 (not_lt.1 h1), mem_closedBall_zero_iff.2 h2'⟩
  | torus =>
    exfalso
    have h1 : ‖z.1‖ ≤ 2 := mem_closedBall_zero_iff.1 (cell_subset_closedBall hz.1)
    exact hzb ⟨mem_closedBall_zero_iff.2 (h1.trans hρ), mem_closedBall_zero_iff.2 h2'⟩

/-- Integrability of `Ψ · F` over the domain for a continuous `F`. -/
theorem integrableOn_domain_mul (G : Geometry) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest G Ψ)
    (F : Phase → ℝ) (hF : Continuous F) :
    IntegrableOn (fun z => Ψ z * F z) G.domain := by
  obtain ⟨ρ, hρ, hΨv, hΨx⟩ := exists_radius_phase G Ψ hΨ
  refine integrableOn_domain_of_box G (fun z => Ψ z * F z) ρ hρ ?_
    (fun z hz => by simp [hΨv z hz]) (fun hG z hz => by simp [hΨx hG z hz])
  exact (hΨ.1.continuous.mul hF).continuousOn.integrableOn_compact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

/-- Integrability over `(s,t] × domain` of `(z,τ) ↦ Ψ z · g τ z`, for `g` continuous on `(0,T) × Phase`. -/
theorem integrableOn_time_domain (G : Geometry) (F : ℝ × Phase → ℝ) (ρ s t : ℝ)
    (hF : ContinuousOn F (Icc s t ×ˢ (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)))
    (hz : ∀ (τ : ℝ) (z : Phase), z ∈ G.domain →
      z ∉ (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ) → F (τ, z) = 0) :
    IntegrableOn F (Ioc s t ×ˢ G.domain) (volume.prod volume) := by
  have hK : IsCompact (Icc s t ×ˢ (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hdm : MeasurableSet G.domain := (measurableSet_cell G).prod MeasurableSet.univ
  refine IntegrableOn.of_forall_sdiff_eq_zero (hF.integrableOn_compact hK)
    (measurableSet_Ioc.prod hdm) ?_
  rintro ⟨τ, z⟩ ⟨⟨hτ, hz1⟩, hnot⟩
  exact hz τ z hz1 (fun hB => hnot ⟨Ioc_subset_Icc_self hτ, hB⟩)

/-- The product integrability of `(τ,z) ↦ Ψ z · g τ z` on `Ioc s t × domain`, for `s < t < T`. -/
theorem timeProd_integrable (G : Geometry) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest G Ψ)
    (g : ℝ → Phase → ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T)
    (hg : ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) (Ioo (0 : ℝ) T ×ˢ univ)) :
    Integrable (fun q : ℝ × Phase => Ψ q.2 * g q.1 q.2)
      ((volume.restrict (Ioc s t)).prod (volume.restrict G.domain)) := by
  obtain ⟨ρ, hρ, hΨv, hΨx⟩ := exists_radius_phase G Ψ hΨ
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) T := fun τ hτ => ⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  have hFc : ContinuousOn (fun q : ℝ × Phase => Ψ q.2 * g q.1 q.2)
      (Icc s t ×ˢ (Metric.closedBall (0 : Pos) ρ ×ˢ Metric.closedBall (0 : Pos) ρ)) :=
    ((hΨ.1.continuous.comp continuous_snd).continuousOn).mul
      (hg.mono (Set.prod_mono hsub (subset_univ _)))
  have hprod := integrableOn_time_domain G (fun q : ℝ × Phase => Ψ q.2 * g q.1 q.2) ρ s t hFc
    (fun τ z hz1 hzB => by simp [zero_off_box G Ψ ρ hρ hΨv hΨx z hz1 hzB])
  rw [Measure.prod_restrict]
  exact hprod

/-- Interval integrability in time of `τ ↦ ∫ Ψ g(τ,·)` over the domain. -/
theorem intervalIntegrable_timeInt (G : Geometry) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest G Ψ)
    (g : ℝ → Phase → ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T)
    (hg : ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) (Ioo (0 : ℝ) T ×ˢ univ)) :
    IntervalIntegrable (fun τ => ∫ z in G.domain, Ψ z * g τ z) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
  exact (timeProd_integrable G Ψ hΨ g hs hst ht hg).integral_prod_left

/-- The fundamental theorem of calculus in time, with Fubini, for `∫ Ψ Θ(h)` over the domain. -/
theorem timeFTC (G : Geometry) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest G Ψ) (Θ : ℝ → ℝ)
    (g : ℝ → Phase → ℝ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T)
    (hΘc : ∀ τ ∈ Ioo (0 : ℝ) T, Continuous (fun z => Θ (h τ z)))
    (hd : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun r => Θ (h r z)) (g τ z) τ)
    (hg : ContinuousOn (fun q : ℝ × Phase => g q.1 q.2) (Ioo (0 : ℝ) T ×ˢ univ)) :
    (∫ z in G.domain, Ψ z * Θ (h t z)) - (∫ z in G.domain, Ψ z * Θ (h s z))
      = ∫ τ in s..t, ∫ z in G.domain, Ψ z * g τ z := by
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) T := fun τ hτ => ⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  have ht' : t ∈ Ioo (0 : ℝ) T := ⟨by linarith, ht⟩
  have hs' : s ∈ Ioo (0 : ℝ) T := ⟨hs, by linarith [show (t : ℝ) < T from ht]⟩
  have hpt : ∀ z : Phase, ∫ τ in s..t, Ψ z * g τ z = Ψ z * (Θ (h t z) - Θ (h s z)) := by
    intro z
    have hgz : ContinuousOn (fun τ => g τ z) (uIcc s t) := by
      rw [uIcc_of_le hst.le]
      exact hg.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun τ hτ => ⟨hsub hτ, mem_univ _⟩)
    have hderiv : ∀ x ∈ uIcc s t, HasDerivAt (fun r => Θ (h r z)) (g x z) x := by
      intro x hx
      rw [uIcc_of_le hst.le] at hx
      exact hd x (hsub hx) z
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      hgz.intervalIntegrable]
  have hit : IntegrableOn (fun z => Ψ z * Θ (h t z)) G.domain :=
    integrableOn_domain_mul G Ψ hΨ (fun z => Θ (h t z)) (hΘc t ht')
  have his : IntegrableOn (fun z => Ψ z * Θ (h s z)) G.domain :=
    integrableOn_domain_mul G Ψ hΨ (fun z => Θ (h s z)) (hΘc s hs')
  have hsw := integral_integral_swap (μ := volume.restrict (Ioc s t)) (ν := volume.restrict G.domain)
    (f := fun τ z => Ψ z * g τ z) (timeProd_integrable G Ψ hΨ g hs hst ht hg)
  rw [← integral_sub hit his, intervalIntegral.integral_of_le hst.le, hsw]
  congr 1
  funext z
  rw [← mul_sub, ← hpt z, intervalIntegral.integral_of_le hst.le]

/-- A time slice of a function continuous on `(0,T) × Phase` is continuous in the phase variable. -/
theorem continuous_timeSlice {F : ℝ × Phase → ℝ} {τ : ℝ} (hF : ContinuousOn F (Ioo (0 : ℝ) T ×ˢ univ))
    (hτ : τ ∈ Ioo (0 : ℝ) T) : Continuous fun z : Phase => F (τ, z) := by
  have : ContinuousOn (fun z : Phase => F (τ, z)) univ :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun z _ => ⟨hτ, trivial⟩)
  exact continuousOn_univ.1 this

/-- The core identity of the time weak formulation: `∫ Ψ Θ(h)` changes by the generator term up to the
remainder `R = -σ Θ''(h) |∇_v h|²` of `concave_chain`. -/
theorem weak_core (hS : IsSmoothProbSolution I T fIn h) (Θ : ℝ → ℝ) (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ)
    (Ψ : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ) {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z)) volume s t ∧
      (∫ z in I.geom.domain, Ψ z * Θ (h s z))
        + (∫ τ in s..t, ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z))
      = (∫ z in I.geom.domain, Ψ z * Θ (h t z))
        - ∫ τ in s..t, ∫ z in I.geom.domain,
            Ψ z * (-I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2) := by
  have hsub : Icc s t ⊆ Ioo (0 : ℝ) T := fun τ hτ => ⟨lt_of_lt_of_le hs hτ.1, lt_of_le_of_lt hτ.2 ht⟩
  have hopen : IsOpen (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hΘc : ∀ τ ∈ Ioo (0 : ℝ) T, Continuous (fun z => Θ (h τ z)) := fun τ hτ =>
    (hΘ.comp (slice_contDiff hS hτ)).continuous
  have hd : ∀ τ ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun r => Θ (h r z)) (deriv (fun r => Θ (h r z)) τ) τ := by
    intro τ hτ z
    have hdiffh : DifferentiableAt ℝ (fun r => h r z) τ := by
      have hΦ : DifferentiableAt ℝ (fun p : ℝ × Phase => h p.1 p.2) (τ, z) :=
        (hS.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hτ, trivial⟩)
      exact hΦ.comp τ (differentiableAt_id.prodMk (differentiableAt_const z))
    have hΘd : DifferentiableAt ℝ Θ (h τ z) := (hΘ.differentiable (by simp)) _
    exact (hΘd.comp τ hdiffh).hasDerivAt
  have hg1 := continuousOn_time_deriv hS Θ hΘ
  have hg2 : ContinuousOn (fun q : ℝ × Phase =>
      -I.σ * iteratedDeriv 2 Θ (h q.1 q.2) * ‖gradient (fun v => h q.1 (q.2.1, v)) q.2.2‖ ^ 2)
      (Ioo (0 : ℝ) T ×ˢ univ) :=
    (continuousOn_const.mul (continuousOn_iter2 hS Θ hΘ)).mul ((continuousOn_grad_v hS).norm.pow 2)
  have hJi : IntervalIntegrable (fun τ => ∫ z in I.geom.domain, Ψ z * deriv (fun r => Θ (h r z)) τ)
      volume s t :=
    intervalIntegrable_timeInt I.geom Ψ hΨ (fun τ z => deriv (fun r => Θ (h r z)) τ) hs hst ht hg1
  have hRi : IntervalIntegrable (fun τ => ∫ z in I.geom.domain,
      Ψ z * (-I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2)) volume s t :=
    intervalIntegrable_timeInt I.geom Ψ hΨ
      (fun τ z => -I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2) hs hst ht hg2
  have hFTC : (∫ z in I.geom.domain, Ψ z * Θ (h t z)) - (∫ z in I.geom.domain, Ψ z * Θ (h s z))
      = ∫ τ in s..t, ∫ z in I.geom.domain, Ψ z * deriv (fun r => Θ (h r z)) τ :=
    timeFTC I.geom Ψ hΨ Θ (fun τ z => deriv (fun r => Θ (h r z)) τ) hs hst ht hΘc hd hg1
  -- the identity at each fixed time in (0,T)
  have hid : ∀ τ ∈ Ioo (0 : ℝ) T, (∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z))
      = (∫ z in I.geom.domain, Ψ z * deriv (fun r => Θ (h r z)) τ)
        - ∫ z in I.geom.domain, Ψ z * (-I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2) := by
    intro τ hτ
    have hW : ContDiff ℝ (⊤ : ℕ∞) (fun z => Θ (h τ z)) := hΘ.comp (slice_contDiff hS hτ)
    have hWp : IsPeriodicPhase I.geom (fun z => Θ (h τ z)) := fun z y hy =>
      congrArg Θ (hS.periodic τ hτ z y hy)
    have hib : (∫ z in I.geom.domain, Ψ z * (-inner ℝ z.2 (gradient (fun x => Θ (h τ (x, z.2))) z.1)
        - inner ℝ (fieldOf I h τ z.1) (gradient (fun v => Θ (h τ (z.1, v))) z.2)
        + I.σ * Laplacian.laplacian (fun v => Θ (h τ (z.1, v))) z.2))
        = ∫ z in I.geom.domain, Θ (h τ z) * pdeOp I (fieldOf I h τ) Ψ z :=
      ibp_pdeOp I (fieldOf I h τ) ((field_basic hS).1 τ hτ) Ψ (fun z => Θ (h τ z)) hΨ hW hWp
    have hae : ∀ᵐ z ∂(volume : Measure Phase), Ψ z * (-inner ℝ z.2 (gradient (fun x => Θ (h τ (x, z.2))) z.1)
        - inner ℝ (fieldOf I h τ z.1) (gradient (fun v => Θ (h τ (z.1, v))) z.2)
        + I.σ * Laplacian.laplacian (fun v => Θ (h τ (z.1, v))) z.2)
        = Ψ z * (deriv (fun r => Θ (h r z)) τ
          - (-I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2)) := by
      filter_upwards [hS.equation τ hτ] with z hz
      have hc := concave_chain hS Θ hΘ hτ z hz
      linear_combination (-Ψ z) * hc
    have hcong := integral_congr_ae (μ := volume.restrict I.geom.domain) (ae_restrict_of_ae hae)
    have hDc : Continuous (fun z => deriv (fun r => Θ (h r z)) τ) := continuous_timeSlice hg1 hτ
    have hRc : Continuous (fun z : Phase =>
        -I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2) :=
      continuous_timeSlice hg2 hτ
    have hiD : IntegrableOn (fun z => Ψ z * deriv (fun r => Θ (h r z)) τ) I.geom.domain :=
      integrableOn_domain_mul I.geom Ψ hΨ _ hDc
    have hiR : IntegrableOn (fun z => Ψ z * (-I.σ * iteratedDeriv 2 Θ (h τ z)
        * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2)) I.geom.domain :=
      integrableOn_domain_mul I.geom Ψ hΨ _ hRc
    have hmul : (fun z => pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z))
        = fun z => Θ (h τ z) * pdeOp I (fieldOf I h τ) Ψ z := funext fun z => mul_comm _ _
    rw [hmul, ← hib, hcong]
    simp only [mul_sub]
    rw [integral_sub hiD hiR]
  have hGeq : (∫ τ in s..t, ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z))
      = ∫ τ in s..t, ((∫ z in I.geom.domain, Ψ z * deriv (fun r => Θ (h r z)) τ)
        - ∫ z in I.geom.domain, Ψ z * (-I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2)) :=
    intervalIntegral.integral_congr (fun τ hτ => hid τ (hsub (by rwa [uIcc_of_le hst.le] at hτ)))
  have hint : IntervalIntegrable (fun τ => ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z))
      volume s t := by
    have hJR := hJi.sub hRi
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le] at hJR ⊢
    exact hJR.congr_fun (fun τ hτ => (hid τ (hsub ⟨hτ.1.le, hτ.2⟩)).symm) measurableSet_Ioc
  refine ⟨hint, ?_⟩
  rw [hGeq, intervalIntegral.integral_sub hJi hRi]
  linarith [hFTC]


/-- **Weak supersolution inequality** for `Θ(h)`, `Θ` smooth and concave, tested with `Ψ ≥ 0`, between two positive times
(`d/dt ∫ Ψ Θ(h) ≥ ∫ pdeOp(E[h]) Ψ · Θ(h)`). -/
theorem weak_super_time (hS : IsSmoothProbSolution I T fIn h) (Θ : ℝ → ℝ) (hΘ : ContDiff ℝ (⊤ : ℕ∞) Θ)
    (hconc : ∀ r, iteratedDeriv 2 Θ r ≤ 0) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ) (hΨ0 : ∀ z, 0 ≤ Ψ z)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z)) volume s t ∧
      (∫ z in I.geom.domain, Ψ z * Θ (h s z))
        + ∫ τ in s..t, ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * Θ (h τ z)
      ≤ ∫ z in I.geom.domain, Ψ z * Θ (h t z) := by
  obtain ⟨hi, heq⟩ := weak_core hS Θ hΘ Ψ hΨ hs hst ht
  refine ⟨hi, ?_⟩
  have hR0 : 0 ≤ ∫ τ in s..t, ∫ z in I.geom.domain,
      Ψ z * (-I.σ * iteratedDeriv 2 Θ (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2) := by
    refine intervalIntegral.integral_nonneg hst.le (fun τ _ => ?_)
    refine integral_nonneg (fun z => ?_)
    exact mul_nonneg (hΨ0 z) (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [I.σ_pos]) (hconc _))
      (sq_nonneg _))
  linarith [heq, hR0]

/-- The same for `Θ = id` and any test function: the weak equation on `[s,t] ⊂ (0,T)`. -/
theorem weak_eq_pos (hS : IsSmoothProbSolution I T fIn h) (Ψ : Phase → ℝ) (hΨ : IsPhaseTest I.geom Ψ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < T) :
    IntervalIntegrable (fun τ => ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * h τ z) volume s t ∧
      (∫ z in I.geom.domain, Ψ z * h s z)
        + ∫ τ in s..t, ∫ z in I.geom.domain, pdeOp I (fieldOf I h τ) Ψ z * h τ z
      = ∫ z in I.geom.domain, Ψ z * h t z := by
  have hiter : ∀ r : ℝ, iteratedDeriv 2 (id : ℝ → ℝ) r = 0 := fun r => by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  have hi0 := weak_core hS id contDiff_id Ψ hΨ hs hst ht
  have hR0 : ∫ τ in s..t, ∫ z in I.geom.domain,
      Ψ z * (-I.σ * iteratedDeriv 2 id (h τ z) * ‖gradient (fun v => h τ (z.1, v)) z.2‖ ^ 2) = 0 := by
    simp [hiter]
  obtain ⟨hi, heq⟩ := hi0
  simp only [id_eq] at hi heq
  refine ⟨hi, ?_⟩
  rw [hR0, sub_zero] at heq
  exact heq

end VPFPChaos.Remark3
