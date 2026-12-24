module

public import ThermalChaos.Setting.Equilibrium.Force
public import ThermalChaos.Infra.Flow.Potential

/-! Part E, block EB, steps EB2-EB3: the potential is `C¹` with gradient the force, and the
frozen statement `potential_bounds` (proved here as `potential_bounds_proof`). -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set Filter Topology

/-- Uniform bound on the force `‖∫ ∇G(x − y) dμ(y)‖ ≤ B`, from the row bounds with exponents `0` and `2`. -/
theorem pb_force_bound (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      ‖∫ y, gradient (green g) (x - y.val) ∂mu g ρ‖ ≤ B := by
  obtain ⟨K, hK, hb⟩ := eb_green_bounds g hg
  obtain ⟨B0, hB0, hrow0⟩ := eb_row_pt g hg 0 (by norm_num) (by norm_num) C hC
  obtain ⟨B2, hB2, hrow2⟩ := eb_row_pt g hg 2 (by norm_num) (by norm_num) C hC
  refine ⟨K * (B0 + B2), by positivity, fun ρ hρ x => ?_⟩
  have hint0 := (hrow0 ρ hρ x).1
  have hint2 := (hrow2 ρ hρ x).1
  have hI := (hrow0 ρ hρ x).2
  have hJ := (hrow2 ρ hρ x).2
  have hgI : Integrable (fun y : Position g => K * distance g (x - y.val) 0 ^ (-(0 : ℝ)) +
      K * distance g (x - y.val) 0 ^ (-(2 : ℝ))) (mu g ρ) :=
    (hint0.const_mul K).add (hint2.const_mul K)
  calc ‖∫ y, gradient (green g) (x - y.val) ∂mu g ρ‖
      ≤ ∫ y, (K * distance g (x - y.val) 0 ^ (-(0 : ℝ)) +
          K * distance g (x - y.val) 0 ^ (-(2 : ℝ))) ∂mu g ρ := by
        apply norm_integral_le_of_norm_le hgI
        have := eb_mu_finite g C ρ hρ
        filter_upwards [eb_ae_mu g ρ ((fun s => x - s) '' singularSet g)
          (((eb_sing_countable g).image _).measure_zero volume)] with y hy
        have hn : x - y.val ∉ singularSet g := fun h => hy ⟨x - y.val, h, by abel⟩
        have h := (hb _ hn).2
        calc ‖gradient (green g) (x - y.val)‖ ≤ K * (1 + distance g (x - y.val) 0 ^ (-2 : ℝ)) := h
          _ = K * distance g (x - y.val) 0 ^ (-(0 : ℝ)) +
              K * distance g (x - y.val) 0 ^ (-(2 : ℝ)) := by
            rw [neg_zero, Real.rpow_zero]; ring
    _ = K * ∫ y, distance g (x - y.val) 0 ^ (-(0 : ℝ)) ∂mu g ρ +
          K * ∫ y, distance g (x - y.val) 0 ^ (-(2 : ℝ)) ∂mu g ρ := by
        rw [integral_add (hint0.const_mul K) (hint2.const_mul K), integral_const_mul, integral_const_mul]
    _ ≤ K * B0 + K * B2 :=
        add_le_add (mul_le_mul_of_nonneg_left hI hK.le) (mul_le_mul_of_nonneg_left hJ hK.le)
    _ = K * (B0 + B2) := by ring

/-- Little-o expansion: the potential is differentiable with derivative `⟪F(x), ·⟫`. -/
theorem eb_hasFDerivAt (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (x : Pos) :
    HasFDerivAt (potential g ρ)
      (InnerProductSpace.toDual ℝ Pos (∫ y, gradient (green g) (x - y.val) ∂mu g ρ)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hFc : Continuous (fun w : Pos => ∫ y, gradient (green g) (w - y.val) ∂mu g ρ) :=
    eb_force_continuous g hg C hC ρ hρ
  obtain ⟨η, hη, hηF⟩ := Metric.continuousAt_iff.1 (hFc.continuousAt (x := x)) c hc
  have hev : ∀ᶠ h : Pos in 𝓝 0, ‖h‖ < η :=
    tendsto_norm_zero.eventually (gt_mem_nhds hη)
  filter_upwards [hev] with h hh
  show ‖potential g ρ (x + h) - potential g ρ x - (InnerProductSpace.toDual ℝ Pos
    (∫ y, gradient (green g) (x - y.val) ∂mu g ρ)) h‖ ≤ c * ‖h‖
  rw [InnerProductSpace.toDual_apply_apply]
  have hseg := eb_segment g hg C hC ρ hρ x h
  have hcont : Continuous (fun t : ℝ => inner ℝ
      (∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) h) :=
    (hFc.comp (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hint : IntervalIntegrable (fun t : ℝ => inner ℝ
      (∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) h) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have key : potential g ρ (x + h) - potential g ρ x - inner ℝ
      (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) h =
      ∫ t in (0 : ℝ)..1, (inner ℝ (∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) h -
        inner ℝ (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) h) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const, ← hseg]
    simp
  rw [key]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := c * ‖h‖) (f := fun t : ℝ => inner ℝ
      (∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) h -
        inner ℝ (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) h) (by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hdist : dist (x + t • h) x < η := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)).trans_lt (by rw [one_mul]; exact hh)
      have hF := hηF hdist
      rw [dist_eq_norm] at hF
      have hF' : ‖(∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) -
          (∫ y, gradient (green g) (x - y.val) ∂mu g ρ)‖ ≤ c := hF.le
      rw [← inner_sub_left]
      calc ‖inner ℝ ((∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) -
            (∫ y, gradient (green g) (x - y.val) ∂mu g ρ)) h‖
          ≤ ‖(∫ y, gradient (green g) (x + t • h - y.val) ∂mu g ρ) -
            (∫ y, gradient (green g) (x - y.val) ∂mu g ρ)‖ * ‖h‖ := norm_inner_le_norm _ _
        _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hF' (norm_nonneg _))
  simpa using hbd

/-- The gradient of the potential is the force. -/
theorem eb_gradient_eq (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) (x : Pos) :
    gradient (potential g ρ) x = ∫ y, gradient (green g) (x - y.val) ∂mu g ρ := by
  rw [gradient, (eb_hasFDerivAt g hg C hC ρ hρ x).fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- EB3. `C¹` and the gradient formula, with a uniform bound on `|U| + ‖∇U‖`. -/
theorem eb_potential_c1 (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ContDiff ℝ 1 (potential g ρ) ∧
      (∀ x, gradient (potential g ρ) x = ∫ y, gradient (green g) (x - y.val) ∂mu g ρ) ∧
      ∀ x, |potential g ρ x| + ‖gradient (potential g ρ) x‖ ≤ B := by
  obtain ⟨U₀, hU₀, hU⟩ := FlowProofs.fe_potential_sup g hg C hC
  obtain ⟨Bf, hBf, hF⟩ := pb_force_bound g hg C hC
  refine ⟨U₀ + Bf, add_pos hU₀ hBf, fun ρ hρ => ?_⟩
  have hgrad := fun x => eb_gradient_eq g hg C hC ρ hρ x
  have hFc : Continuous (fun w : Pos => ∫ y, gradient (green g) (w - y.val) ∂mu g ρ) :=
    eb_force_continuous g hg C hC ρ hρ
  refine ⟨?_, hgrad, fun x => ?_⟩
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (eb_hasFDerivAt g hg C hC ρ hρ x).differentiableAt, ?_⟩
    have hfd : fderiv ℝ (potential g ρ) = fun x =>
        InnerProductSpace.toDual ℝ Pos (∫ y, gradient (green g) (x - y.val) ∂mu g ρ) :=
      funext fun x => (eb_hasFDerivAt g hg C hC ρ hρ x).fderiv
    rw [hfd]
    exact (InnerProductSpace.toDual ℝ Pos).continuous.comp hFc
  · rw [hgrad x]
    exact add_le_add (hU ρ hρ x) (hF ρ hρ x)

/-- The frozen statement `potential_bounds`, proved. -/
theorem potential_bounds_proof (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ →
      ContDiff ℝ 1 (potential g ρ) ∧ (∀ x,
        Integrable (fun y => gradient (green g) (x-y.val)) (mu g ρ) ∧
        gradient (potential g ρ) x = ∫ y, gradient (green g) (x-y.val) ∂mu g ρ) ∧ ∀ x,
        |potential g ρ x| + ‖gradient (potential g ρ) x‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := eb_potential_c1 g hg C hC
  refine ⟨B, hB, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ρ hρ
  exact ⟨h1, fun x => ⟨eb_int_grad g hg C hC ρ hρ x, h2 x⟩, h3⟩

end ThermalChaos.EquilibriumProofs
