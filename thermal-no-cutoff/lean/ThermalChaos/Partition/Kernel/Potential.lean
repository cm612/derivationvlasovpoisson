module
public import ThermalChaos.Partition.Marks.Fixed
public import ThermalChaos.Infra.Green
public import ThermalChaos.Infra.Torus.Prelude
public import ThermalChaos.Setting.GeometryProofs

/-! Gate E2b, block P, JP1-JP2 and `jKernel_potential`.  The potential of the truncated kernel
`j = (1/r - 1/q)_+` is bounded by the Coulomb integral over a ball of radius `q` (trap: translation;
torus: the nearest lattice translate dominates `j`, then `tile_lintegral`). -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

/-- The truncated Coulomb kernel `|z|⁻¹ 1_{|z| < r}`. -/
noncomputable def psiQ (r : ℝ) (z : Pos) : ℝ := if ‖z‖ < r then ‖z‖⁻¹ else 0

theorem psiQ_nonneg (r : ℝ) (z : Pos) : 0 ≤ psiQ r z := by
  unfold psiQ; split_ifs <;> positivity

theorem psiQ_measurable (r : ℝ) : Measurable (psiQ r) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const) measurable_norm.inv
    measurable_const

theorem psiQ_lintegral {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, ENNReal.ofReal (psiQ r z) = ENNReal.ofReal (2 * Real.pi * r ^ 2) := by
  have hI : IntegrableOn (fun z : Pos => ‖z‖ ^ (-(1:ℝ))) (Metric.ball 0 r) :=
    CoulombCutoff.integrableOn_rpow_norm_ball (by norm_num) hr
  have hind : psiQ r = (Metric.ball (0 : Pos) r).indicator (fun z : Pos => ‖z‖ ^ (-(1:ℝ))) := by
    funext z
    by_cases h : ‖z‖ < r
    · simp [psiQ, h, Real.rpow_neg_one]
    · simp [psiQ, h]
  have hint : Integrable (psiQ r) := by
    rw [hind]; exact (integrable_indicator_iff measurableSet_ball).2 hI
  have hval : ∫ z, psiQ r z = 2 * Real.pi * r ^ 2 := by
    rw [hind, integral_indicator measurableSet_ball,
      CoulombCutoff.integral_rpow_norm_ball (by norm_num) hr]
    norm_num [Real.rpow_two]
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (psiQ_nonneg r)), hval]

/-- Pointwise domination of `j` by the truncated kernel, for `N ≥ 1`. -/
theorem jK_le_psiQ {N : ℕ} (hN : 1 ≤ N) (z : Pos) :
    max (1 / ‖z‖ - (q N)⁻¹) 0 ≤ psiQ (q N) z := by
  have hqpos : 0 < q N := by
    unfold q; have : (1:ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hinv : 0 ≤ (q N)⁻¹ := inv_nonneg.2 hqpos.le
  unfold psiQ
  split_ifs with h
  · rw [one_div]
    exact max_le (by linarith [inv_nonneg.2 (norm_nonneg z)]) (inv_nonneg.2 (norm_nonneg z))
  · push_neg at h
    apply max_le _ le_rfl
    rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
    · rw [← h0] at h; linarith
    · have h1 : 1 / ‖z‖ ≤ 1 / q N := one_div_le_one_div_of_le hqpos h
      have e : (q N)⁻¹ = 1 / q N := (one_div _).symm
      linarith
/-- JP2.  `jKernel` is measurable. -/
theorem jKernel_measurable (g : Geometry) (N : ℕ) : Measurable (jKernel g N) := by
  obtain ⟨-, -, -, -, -, -, -, -, hcont, -⟩ := geometry_facts
  have hcc : Continuous (fun p : Pos × Pos => distance g p.1 p.2) := hcont g
  have hc0 := hcc.comp (continuous_id.prodMk (continuous_const (y := (0 : Pos))))
  have hc : Continuous (fun x : Pos => distance g x 0) := by exact hc0
  have h1 : Measurable (fun x : Pos => 1 / distance g x 0) := measurable_const.div hc.measurable
  have h2 : Measurable (fun x : Pos => 1 / distance g x 0 - (q N)⁻¹) := h1.sub measurable_const
  unfold jKernel
  exact h2.max measurable_const

/-- The position integral of a function of the periodic point is a Lebesgue integral over the domain. -/
theorem lintegral_position (g : Geometry) (F : Pos → ℝ≥0∞) :
    ∫⁻ y : Position g, F y.val ∂positionMeasure g = ∫⁻ z in positionDomain g, F z := by
  have hD : MeasurableSet (positionDomain g) := by
    cases g with
    | torus => exact (GreenProofs.ga_cell).1
    | trap ω => exact MeasurableSet.univ
  exact lintegral_subtype_comap hD F

/-- Translation and reflection invariance of the truncated kernel integral. -/
theorem psiQ_translate (r : ℝ) (x : Pos) :
    ∫⁻ y, ENNReal.ofReal (psiQ r (x - y)) = ∫⁻ y, ENNReal.ofReal (psiQ r y) := by
  have e : ∀ y : Pos, psiQ r (x - y) = psiQ r (y + -x) := by
    intro y
    unfold psiQ
    rw [show y + -x = -(x - y) by abel, norm_neg]
  simp_rw [e]
  exact lintegral_add_right_eq_self (fun y => ENNReal.ofReal (psiQ r y)) (-x)

/-- Bound of the integral over the periodic position space by the integral of the truncated
kernel over `Pos`: pointwise domination (trap) or nearest-translate domination (torus). -/
theorem jp_domination (g : Geometry) {N : ℕ} (hN : 1 ≤ N) (x : Pos) :
    ∫⁻ z in positionDomain g, ENNReal.ofReal (jKernel g N (x - z)) ≤
      ∫⁻ y, ENNReal.ofReal (psiQ (q N) (x - y)) := by
  cases g with
  | trap ω =>
    simp only [positionDomain, Measure.restrict_univ]
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    have hd : jKernel (.trap ω) N (x - z) = max (1 / ‖x - z‖ - (q N)⁻¹) 0 := by
      unfold jKernel distance
      rw [sub_zero]
    rw [hd]
    exact jK_le_psiQ hN (x - z)
  | torus =>
    have hpt : ∀ z : Pos, ENNReal.ofReal (jKernel .torus N (x - z)) ≤
        ∑' m : latticeSub, ENNReal.ofReal (psiQ (q N) (x - (z + (m : Pos)))) := by
      intro z
      obtain ⟨k, hk, hd, -⟩ := GreenProofs.ga_distance_attained (x - z) 0
      have hkm : -k ∈ latticeSub := GreenProofs.gp_lat_neg hk
      refine le_trans ?_ (ENNReal.le_tsum (⟨-k, hkm⟩ : latticeSub))
      apply ENNReal.ofReal_le_ofReal
      have e : x - (z + ((⟨-k, hkm⟩ : latticeSub) : Pos)) = x - z + k := by
        show x - (z + -k) = x - z + k
        abel
      rw [e]
      unfold jKernel
      rw [hd, sub_zero]
      exact jK_le_psiQ hN _
    calc ∫⁻ z in positionDomain .torus, ENNReal.ofReal (jKernel .torus N (x - z))
        ≤ ∫⁻ z in positionDomain .torus,
            ∑' m : latticeSub, ENNReal.ofReal (psiQ (q N) (x - (z + (m : Pos)))) :=
          lintegral_mono fun z => hpt z
      _ = ∑' m : latticeSub, ∫⁻ z in positionDomain .torus,
            ENNReal.ofReal (psiQ (q N) (x - (z + (m : Pos)))) := by
          refine lintegral_tsum fun m => ?_
          exact (ENNReal.measurable_ofReal.comp ((psiQ_measurable _).comp
            (measurable_const.sub (measurable_id.add measurable_const)))).aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (psiQ (q N) (x - y)) :=
          (tile_lintegral (fun y => ENNReal.ofReal (psiQ (q N) (x - y)))).symm

/-- JP1.  `∫ j(x - y) dy ≤ C₀ q²` over the periodic position space, uniformly in `x` and `N ≥ 1`. -/
theorem jp_lintegral (g : Geometry) (hg : ValidGeometry g) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ N : ℕ, 1 ≤ N → ∀ x : Position g,
      ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂positionMeasure g ≤
        ENNReal.ofReal (C₀ * (q N)^2) := by
  refine ⟨2 * Real.pi, by positivity, fun N hN x => ?_⟩
  have hqpos : 0 < q N := by
    unfold q; have : (1:ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hF : Measurable (fun y : Pos => ENNReal.ofReal (jKernel g N (x.val - y))) :=
    ENNReal.measurable_ofReal.comp ((jKernel_measurable g N).comp (measurable_const.sub measurable_id))
  rw [lintegral_position g (fun y => ENNReal.ofReal (jKernel g N (x.val - y)))]
  calc ∫⁻ z in positionDomain g, ENNReal.ofReal (jKernel g N (x.val - z))
      ≤ ∫⁻ y, ENNReal.ofReal (psiQ (q N) (x.val - y)) := jp_domination g hN x.val
    _ = ∫⁻ y, ENNReal.ofReal (psiQ (q N) y) := psiQ_translate (q N) x.val
    _ = ENNReal.ofReal (2 * Real.pi * (q N)^2) := psiQ_lintegral hqpos
  
/-- A1b, `‖j * ρ‖_∞ ≤ C q²` in the integrated form: `j(x - ·)` is `mu`-integrable with mean `≤ C q²`. -/
theorem jKernel_potential_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 1 ≤ N → ∀ x : Position g,
        Integrable (fun y : Position g => jKernel g N (x.val - y.val)) (mu g ρ) ∧
        (∫ y, jKernel g N (x.val - y.val) ∂mu g ρ) ≤ C * (q N)^2 := by
  obtain ⟨C₀, hC₀, hj⟩ := jp_lintegral g hg
  refine ⟨Cρ * C₀, by positivity, fun ρ hρ N hN x => ?_⟩
  obtain ⟨hρm, hρb, -, -⟩ := hρ
  have hjm : Measurable (fun y : Position g => jKernel g N (x.val - y.val)) :=
    (jKernel_measurable g N).comp (measurable_const.sub measurable_subtypeVal)
  have hnn : ∀ y : Position g, 0 ≤ jKernel g N (x.val - y.val) := fun y => le_max_right _ _
  have hl : ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂mu g ρ ≤
      ENNReal.ofReal (Cρ * (C₀ * (q N)^2)) := by
    unfold mu
    rw [lintegral_withDensity_eq_lintegral_mul (positionMeasure g)
      (show Measurable (fun x => ENNReal.ofReal (ρ x)) from ENNReal.measurable_ofReal.comp hρm)
      (show Measurable (fun y : Position g => ENNReal.ofReal (jKernel g N (x.val - y.val))) from
        ENNReal.measurable_ofReal.comp hjm)]
    calc ∫⁻ y : Position g, ((fun x => ENNReal.ofReal (ρ x)) * fun y : Position g => ENNReal.ofReal (jKernel g N (x.val - y.val))) y
            ∂positionMeasure g
        ≤ ∫⁻ y, ENNReal.ofReal Cρ * ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂positionMeasure g := by
          refine lintegral_mono_ae (hρb.mono fun y hy => ?_)
          show ENNReal.ofReal (ρ y) * ENNReal.ofReal (jKernel g N (x.val - y.val)) ≤ _
          gcongr
          exact hy.2
      _ = ENNReal.ofReal Cρ * ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂positionMeasure g :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal Cρ * ENNReal.ofReal (C₀ * (q N)^2) := by gcongr; exact hj N hN x
      _ = _ := (ENNReal.ofReal_mul hCρ.le).symm
  refine ⟨⟨hjm.aestronglyMeasurable, ?_⟩, ?_⟩
  · unfold HasFiniteIntegral
    calc ∫⁻ y, ‖jKernel g N (x.val - y.val)‖ₑ ∂mu g ρ
        = ∫⁻ y, ENNReal.ofReal (jKernel g N (x.val - y.val)) ∂mu g ρ := by
          congr 1; ext y; exact Real.eNorm_eq_ofReal (hnn y)
      _ < ⊤ := hl.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hjm.aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    nlinarith

end ThermalChaos.PartitionProofs
