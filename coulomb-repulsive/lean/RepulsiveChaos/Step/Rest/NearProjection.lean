module
public import RepulsiveChaos.Step.Rest.InternalRows
public import RepulsiveChaos.Likelihood.Outer.NearForce

@[expose] public section
namespace RepulsiveChaos.StepRest
open CoulombCutoff MeasureTheory Set Filter Classical Metric

/-- Every bounded smooth radial truncation of the actual core at R has
L¹ norm O(R), uniformly in the soft-core scale. -/
theorem near_kernel_L1 (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ R : ℝ) (hε : 0 < ε)
    (hσ : 0 < σ) (hσ' : σ < 1) (hR : 0 < R) :
    Integrable (radialForce χ (coreForce ε σ) R) volume ∧
      (∫ x,‖radialForce χ (coreForce ε σ) R x‖) ≤ 12*Real.pi*R := by
  let K := radialForce χ (coreForce ε σ) R
  let A := Metric.ball (0:Pos) (3*R)
  have hc : Continuous K := (hχ.smooth.continuous.comp (continuous_norm.div_const R)).smul
    (coreForce_bound_proof hε hσ hσ').1
  have hzero (x : Pos) (hx : x ∉ A) : K x=0 := by
    have hx' : 3*R ≤ ‖x‖ := by simpa [A,Metric.mem_ball,dist_zero_right,not_lt] using hx
    unfold K radialForce
    rw [hχ.outer _ ((le_div_iff₀ hR).mpr (by linarith)),zero_smul]
  have hEq : K=A.indicator K := by
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · rw [hzero x hx,Set.indicator_of_notMem hx]
  have hdom (x : Pos) : ‖K x‖ ≤ ‖coulombKernel 1 x‖ := by
    unfold K radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_mul_of_nonneg_right (hχ.range _).2 (norm_nonneg _)).trans
      (by simpa using outer_core_le_coulomb hε hσ hσ' x)
  have hA : IntegrableOn (coulombKernel 1) A := integrableOn_coulombKernel_ball 1 (by positivity)
  have hKI : IntegrableOn K A := hA.norm.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hdom)
  refine ⟨?_,?_⟩
  · rw [show radialForce χ (coreForce ε σ) R=K from rfl,hEq]
    exact (integrable_indicator_iff measurableSet_ball).2 hKI
  · change (∫ x,‖K x‖) ≤ _
    have hEq' : (fun x => ‖K x‖) = A.indicator (fun x => ‖K x‖) := by
      funext x; by_cases hx : x ∈ A
      · simp [hx]
      · rw [hzero x hx,norm_zero,Set.indicator_of_notMem hx]
    rw [hEq',integral_indicator measurableSet_ball]
    exact (integral_mono hKI.norm hA.norm hdom).trans_eq (by rw [integral_norm_coulombKernel_ball 1 (by positivity)]; norm_num; ring)

/-- Move the spatial convolution onto the density at a translated point. -/
theorem forceMean_shifted {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (K : Pos → Pos) (hKm : Measurable K) (M : ℝ) (hM : ∀ x,‖K x‖ ≤ M) (x : Pos) :
    forceMean K f t x = ∫ y,spatialDensity f t (x-y) • K y := by
  have hint : Integrable (fun z : Phase => f t z • K (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((phase_probability_integrable hf ht).norm.mul_const M)
      ((((dens_contDiff hf ht).continuous).aestronglyMeasurable).smul
        ((hKm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  unfold forceMean
  rw [mark_integral_eq_vec hf ht,Measure.volume_eq_prod,integral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  have he : (fun y : Pos => ∫ v : Pos, f t (y,v) • K (x-y)) =
      fun y => spatialDensity f t y • K (x-y) := by
    funext y
    exact integral_smul_const (fun v => f t (y,v)) (K (x-y))
  rw [he]
  have hs := integral_sub_left_eq_self (μ:=volume) (fun y : Pos => spatialDensity f t (x-y) • K y) x
  simpa only [sub_sub_cancel] using hs

/-- Uniform O(R) sup norm and spatial Lipschitz norm of the near-force
projection. The derivative is moved to the density by translation. -/
theorem near_projection_bounds (T pad C c : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ t ∈ paddedWindow T pad, ∀ ε σ R : ℝ, 0 < ε → 0 < σ → σ < 1 → 0 < R →
        let K := radialForce χ (coreForce ε σ) R
        (∀ x, ‖forceMean K f t x‖ ≤ M*R) ∧
        (∀ x y,‖forceMean K f t x-forceMean K f t y‖ ≤ M*R*‖x-y‖) := by
  let M₀ := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  have hM₀ : 0 ≤ M₀ := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨12*Real.pi*M₀,by positivity,?_⟩
  intro f hf t ht ε σ R hε hσ hσ' hR
  dsimp
  let K := radialForce χ (coreForce ε σ) R
  have hc : Continuous K := (hχ.smooth.continuous.comp (continuous_norm.div_const R)).smul (coreForce_bound_proof hε hσ hσ').1
  have hb (x : Pos) : ‖K x‖ ≤ ε^(-2:ℝ) := by
    unfold K radialForce
    rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
    exact (mul_le_mul_of_nonneg_right (hχ.range _).2 (norm_nonneg _)).trans
      (by simpa using (coreForce_bound_proof hε hσ hσ').2 x)
  obtain ⟨hKI,hKbound⟩ := near_kernel_L1 χ hχ ε σ R hε hσ hσ' hR
  change Integrable K volume at hKI
  change (∫ y,‖K y‖) ≤ _ at hKbound
  let ρ := spatialDensity f t
  have hρm := rho_measurable hf ht
  have hsh (x : Pos) : forceMean K f t x = ∫ y,ρ (x-y) • K y :=
    forceMean_shifted hf ht K hc.measurable _ hb x
  have hI (x : Pos) : Integrable (fun y => ρ (x-y) • K y) := by
    refine Integrable.mono' (hKI.norm.const_mul M₀)
      ((hρm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul hc.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (rho_bound' hf ht _) (norm_nonneg _)
  constructor
  · intro x
    rw [hsh]
    calc
      _ ≤ ∫ y,‖ρ (x-y) • K y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y,M₀*‖K y‖ := integral_mono (hI x).norm (hKI.norm.const_mul _) fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (rho_bound' hf ht _) (norm_nonneg _)
      _ = _ * (∫ y,‖K y‖) := integral_const_mul _ _
      _ ≤ M₀*(12*Real.pi*R) := mul_le_mul_of_nonneg_left hKbound hM₀
      _ = _ := by ring
  · intro x y
    rw [hsh x,hsh y,← integral_sub (hI x) (hI y)]
    calc
      _ ≤ ∫ z,‖ρ (x-z) • K z-ρ (y-z) • K z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z,(M₀*‖x-y‖)*‖K z‖ := integral_mono ((hI x).sub (hI y)).norm (hKI.norm.const_mul _) fun z => by
        rw [← sub_smul,norm_smul]
        have hp := rho_lip' hf ht (x-z) (y-z)
        rw [show x-z-(y-z)=x-y by abel] at hp
        exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = (M₀*‖x-y‖)*(∫ z,‖K z‖) := integral_const_mul _ _
      _ ≤ (M₀*‖x-y‖)*(12*Real.pi*R) := mul_le_mul_of_nonneg_left hKbound (by positivity)
      _ = _ := by ring

end RepulsiveChaos.StepRest
