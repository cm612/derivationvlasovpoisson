module
public import RieszChaos.ProofsB.InfoData.VariantForceRow

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal ContDiff

/-- Uniform actual Vlasov field, from the first force row with the pure
reference. No uniform-in-N Lipschitz or score assumption is used. -/
theorem w1_variant_field_uniform {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hχ : VariantTailCutoff χ)
    (hα : ∀ N≥2,1<α N ∧ α N≤2) (hρ : ∀ N≥2,0≤ρ N) :
    ∃ C : ℝ,0≤C ∧ ∀ (N : ℕ) (t : ℝ),2≤N → t∈fixedTimeInterval T → ∀ y : Pos,
      ‖variantRieszField (α N) (ρ N) χ (variantDatumProfile x N) t y‖≤C := by
  obtain ⟨C,hC,hrow⟩ := w1_variant_force_row hx hχ hα hρ
  refine ⟨C,hC,?_⟩
  intro N t hN ht y
  let f := variantDatumProfile x N
  let K := fun a : Pos=>ENNReal.ofReal ‖variantKernel (α N) (ρ N) χ (y-a)‖
  have hK : Measurable K := ENNReal.measurable_ofReal.comp
    ((w1_variant_kernel_norm_measurable _ _ _ hχ (hα N hN).1 (hρ N hN)).comp
      (continuous_const.sub continuous_id).measurable)
  have hf : Measurable (f t) := (hx.contDiff_time N hN t ht).continuous.measurable
  have hn (a : Pos) : 0≤spatialDensity f t a := integral_nonneg fun v=>(hx.positive N hN t ht (a,v)).le
  have hm (a : Pos) : ∫⁻ v : Pos,ENNReal.ofReal (f t (a,v))=ENNReal.ofReal (spatialDensity f t a) :=
    (ofReal_integral_eq_lintegral_ofReal ((hx.classical N hN).spatialDensity_integrable t ht a)
      (ae_of_all _ fun v=>(hx.positive N hN t ht (a,v)).le)).symm
  have H := hrow .pure N t hN ht y
  change ∫⁻ z : Phase,K (position z) ∂oneParticleMeasure (f t)≤_ at H
  rw [w1_lintegral_position_density hf hK] at H
  simp_rw [hm] at H
  have hi := (hx.classical N hN).field_integrable t ht y
  have he (a : Pos) : ENNReal.ofReal ‖spatialDensity f t a • variantKernel (α N) (ρ N) χ (y-a)‖ =
      K a*ENNReal.ofReal (spatialDensity f t a) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn a),ENNReal.ofReal_mul (hn a)]
    unfold K
    rw [mul_comm]
  simp_rw [←he] at H
  rw [←ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _=>norm_nonneg _)] at H
  unfold variantRieszField
  exact (norm_integral_le_integral_norm _).trans
    ((ENNReal.ofReal_le_ofReal_iff hC).mp H)

/-- The first phase derivative of a finite variant datum is bounded by
one fixed multiple of W, uniformly in population and time. -/
theorem w1_variant_gradient_dom {M : ℕ} {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ} {x : VariantDatumRaw}
    (hx : IsFiniteVariantDatum M T α ρ χ x) (hM : 1≤M) :
    ∃ D : ℝ,0≤D ∧ ∀ (N : ℕ) (t : ℝ),2≤N → t∈fixedTimeInterval T → ∀ z : Phase,
      ‖fderiv ℝ (variantDatumProfile x N t) z‖≤D*fixedW z := by
  obtain ⟨C,hC,hdec⟩ := hx.rapid_decay 1 hM 8
  let D := C*Real.pi^3/6
  refine ⟨D,by positivity,?_⟩
  intro N t hN ht z
  have hd := hdec N hN t ht z
  rw [norm_iteratedFDeriv_one] at hd
  have hp : 0<(japaneseBracket z)^8 := pow_pos (japaneseBracket_pos z) _
  have h : ‖fderiv ℝ (variantDatumProfile x N t) z‖≤C/(japaneseBracket z)^8 := (le_div_iff₀ hp).2 (by simpa only [mul_comm] using hd)
  refine h.trans_eq ?_
  unfold D fixedW
  field_simp [Real.pi_ne_zero,hp.ne'] <;> ring

end RieszChaos.ProofsB
