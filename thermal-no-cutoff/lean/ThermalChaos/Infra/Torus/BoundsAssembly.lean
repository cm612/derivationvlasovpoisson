module
public import ThermalChaos.Infra.Torus.Bounds

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set Filter InnerProductSpace
open scoped Topology ENNReal

theorem gc_green_diagonal (g : Geometry) {z : Pos} (hz : z ∈ singularSet g) : green g z = 0 := by
  cases g with
  | torus => exact gb_torusGreen_spec.diagonal z hz
  | trap ω =>
    change z ∈ ({0} : Set Pos) at hz
    have hzero : z = 0 := hz
    simp [green,invRadius,hzero]

private theorem gc_mu_prob (g : Geometry) (M : ℝ) (ρ : Position g → ℝ) (hρ : probabilityDensity g M ρ) :
    IsProbabilityMeasure (mu g ρ) := by
  refine ⟨?_⟩
  unfold mu
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ.2.2.1 (hρ.2.1.mono (fun _ h => h.1)),hρ.2.2.2]
  simp

private theorem gc_rows_of_pointwise (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C)
    (hm : Measurable (green g)) (hB : ∀ z ∉ singularSet g, |green g z| ≤ C*(1+(distance g z 0)⁻¹))
    (M : ℝ) (hM : 0 < M) :
      ∃ B : ℝ, 0 < B ∧ ∀ ρ, probabilityDensity g M ρ →
        ∀ x : Position g, Integrable (fun y => green g (x.val-y.val)) (mu g ρ) ∧
          Integrable (fun y => (green g (x.val-y.val))^2) (mu g ρ) ∧
          (∫ y, |green g (x.val-y.val)| ∂mu g ρ) ≤ B ∧
          (∫ y, (green g (x.val-y.val))^2 ∂mu g ρ) ≤ B := by
  obtain ⟨B1,hB1,h1⟩ := gc_row_power g hg 1 (Or.inl rfl) M hM
  obtain ⟨B2,hB2,h2⟩ := gc_row_power g hg 2 (Or.inr rfl) M hM
  refine ⟨C*(1+B1)+2*C^2*(1+B2)+1,by positivity,?_⟩
  intro ρ hρ x
  letI : IsProbabilityMeasure (mu g ρ) := gc_mu_prob g M ρ hρ
  let F (y : Position g) := green g (x.val-y.val)
  let P (y : Position g) := (distance g (x.val-y.val) 0)⁻¹
  have hP0 (y : Position g) : 0 ≤ P y := by unfold P; cases g <;> unfold distance <;> positivity
  have hFm : Measurable F := hm.comp (measurable_const.sub measurable_subtypeVal)
  obtain ⟨ip1,ip1B⟩ := h1 ρ hρ x
  obtain ⟨ip2,ip2B⟩ := h2 ρ hρ x
  have hP1 : Integrable P (mu g ρ) := by simpa only [P,Real.rpow_neg_one] using ip1
  have hP1B : (∫ y,P y ∂mu g ρ) ≤ B1 := by simpa only [P,Real.rpow_neg_one] using ip1B
  have hP2 : Integrable (fun y => P y^2) (mu g ρ) := by
    convert ip2 using 1
    funext y
    exact gc_rpow_inv_two _ (by cases g <;> unfold distance <;> positivity)
  have hP2B : (∫ y,P y^2 ∂mu g ρ) ≤ B2 := by
    convert ip2B using 2
    funext y
    exact gc_rpow_inv_two _ (by cases g <;> unfold distance <;> positivity)
  have hFbd (y : Position g) : |F y| ≤ C*(1+P y) := by
    by_cases hy : x.val-y.val ∈ singularSet g
    · simp only [F,gc_green_diagonal g hy,abs_zero]
      exact mul_nonneg hC.le (by linarith [hP0 y])
    · exact hB _ hy
  have hFbd2 (y : Position g) : F y^2 ≤ 2*C^2*(1+P y^2) := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hFbd y) 2
    rw [sq_abs,mul_pow] at hh
    refine hh.trans ?_
    have hh2 : (1+P y)^2 ≤ 2*(1+P y^2) := by nlinarith [sq_nonneg (P y-1)]
    exact (mul_le_mul_of_nonneg_left hh2 (sq_nonneg C)).trans_eq (by ring)
  have hD1 : Integrable (fun y => C*(1+P y)) (mu g ρ) :=
    ((integrable_const (1:ℝ)).add hP1).const_mul C
  have hD2 : Integrable (fun y => 2*C^2*(1+P y^2)) (mu g ρ) :=
    ((integrable_const (1:ℝ)).add hP2).const_mul _
  have hFI : Integrable F (mu g ρ) := hD1.mono' hFm.aestronglyMeasurable
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hFbd y)
  have hFI2 : Integrable (fun y => F y^2) (mu g ρ) := hD2.mono' (hFm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hFbd2 y)
  have hb1 : ∫ y,|F y| ∂mu g ρ ≤ C*(1+B1) := by
    have h := integral_mono hFI.abs hD1 hFbd
    rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) hP1,integral_const] at h
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP1B) hC.le)
  have hb2 : ∫ y,F y^2 ∂mu g ρ ≤ 2*C^2*(1+B2) := by
    have h := integral_mono hFI2 hD2 hFbd2
    rw [integral_const_mul,integral_add (integrable_const (1:ℝ)) hP2,integral_const] at h
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hP2B) (by positivity))
  exact ⟨hFI,hFI2,hb1.trans (by linarith [show 0 ≤ 2*C^2*(1+B2) by positivity]),
    hb2.trans (by linarith [show 0 ≤ C*(1+B1) by positivity])⟩

/-- Root green_bounds as a helper, without importing any frozen statement file. -/
theorem green_bounds_proof (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧
      Measurable (green g) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (green g) (singularSet g)ᶜ ∧
      (∀ x, green g (-x) = green g x) ∧
      (∀ x ∉ singularSet g,
        -C ≤ green g x ∧ |green g x| ≤ C*(1+(distance g x 0)⁻¹) ∧
        ‖gradient (green g) x‖ ≤ C*(1+(distance g x 0)^(-2 : ℝ)) ∧
        ‖fderiv ℝ (gradient (green g)) x‖ ≤ C*(1+(distance g x 0)^(-3 : ℝ))) ∧
      (∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧ ∀ ρ, probabilityDensity g M ρ →
        ∀ x : Position g, Integrable (fun y => green g (x.val-y.val)) (mu g ρ) ∧
          Integrable (fun y => (green g (x.val-y.val))^2) (mu g ρ) ∧
          (∫ y, |green g (x.val-y.val)| ∂mu g ρ) ≤ B ∧
          (∫ y, (green g (x.val-y.val))^2 ∂mu g ρ) ≤ B) := by
  cases g with
  | torus =>
    obtain ⟨C,hC,hB⟩ := gc_torus_bounds
    refine ⟨C,hC,gb_torusGreen_spec.measurable,gb_torusGreen_spec.smooth,gb_torusGreen_facts.2,hB,?_⟩
    exact fun M hM => gc_rows_of_pointwise .torus hg C hC gb_torusGreen_spec.measurable (fun z hz => (hB z hz).2.1) M hM
  | trap ω =>
    have hm : Measurable invRadius := continuous_norm.measurable.inv
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) invRadius ({0} : Set Pos)ᶜ := by
      intro x hx
      exact ((contDiffAt_id.norm ℝ (show x ≠ 0 from hx)).inv (norm_ne_zero_iff.mpr (show x ≠ 0 from hx))).contDiffWithinAt
    have hB (x : Pos) (hx : x ∉ singularSet (.trap ω)) :
        -(4:ℝ) ≤ invRadius x ∧ |invRadius x| ≤ 4*(1+(distance (.trap ω) x 0)⁻¹) ∧
        ‖gradient invRadius x‖ ≤ 4*(1+(distance (.trap ω) x 0)^(-2:ℝ)) ∧
        ‖fderiv ℝ (gradient invRadius) x‖ ≤ 4*(1+(distance (.trap ω) x 0)^(-3:ℝ)) := by
      have hn : x ≠ 0 := hx
      have hR0 : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      have hGi : ‖gradient invRadius x‖ = ‖x‖⁻¹^2 := by
        rw [gc_invRadius_gradient hn,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
        field_simp
      simp only [distance,sub_zero,invRadius,abs_of_nonneg hR0,← gc_rpow_inv_two _ (norm_nonneg x),← gc_rpow_inv_three _ (norm_nonneg x)]
      refine ⟨by linarith,by linarith,?_ ,?_⟩
      · change ‖gradient invRadius x‖ ≤ _
        rw [hGi]
        nlinarith [sq_nonneg (‖x‖⁻¹)]
      · exact (gc_trap_bounds x hn).2.trans (by linarith)
    refine ⟨4,by norm_num,hm,hsm,fun x => by simp [green,invRadius],hB,?_⟩
    exact fun M hM => gc_rows_of_pointwise (.trap ω) hg 4 (by norm_num) hm (fun z hz => (hB z hz).2.1) M hM


end ThermalChaos.GreenProofs
