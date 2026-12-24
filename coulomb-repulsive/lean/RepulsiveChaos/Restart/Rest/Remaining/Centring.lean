module
public import RepulsiveChaos.Restart.Rest.Remaining.Kernel
public import RepulsiveChaos.Step.Rest.NearProjection

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- The one-mark expectation of a real function is the integral against the density. -/
theorem mark_integral_real {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (h : Phase → ℝ) :
    ∫ z, h z ∂(markLaw f t) = ∫ z, f t z * h z := by
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (dens_contDiff hf ht).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) h]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le, smul_eq_mul]

/-- The radial near kernel is bounded by `ε⁻²`-type constant `ε^(-2)`. -/
theorem radial_norm_le (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ R : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (y : Pos) : ‖radialForce χ (coreForce ε σ) R y‖ ≤ ε^(-2:ℝ) := by
  unfold radialForce
  rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
  exact (mul_le_mul_of_nonneg_right (hχ.range _).2 (norm_nonneg _)).trans
    (by simpa using (coreForce_bound_proof hε hσ hσ').2 y)

theorem radial_continuous (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ R : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) :
    Continuous (radialForce χ (coreForce ε σ) R) :=
  (hχ.smooth.continuous.comp (continuous_norm.div_const R)).smul (coreForce_bound_proof hε hσ hσ').1

/-- The absolute near kernel, integrated against a one-mark law, is integrable (uniformly bounded). -/
theorem near_abs_integrable (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (ε σ R : ℝ)
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (x : Pos) :
    Integrable (fun a : Phase => ‖radialForce χ (coreForce ε σ) R (x - a.1)‖) (markLaw f t) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hKc := radial_continuous χ hχ ε σ R hε hσ hσ'
  refine Integrable.of_bound ((hKc.comp (continuous_const.sub continuous_fst)).norm.aestronglyMeasurable)
    (ε^(-2:ℝ)) (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact radial_norm_le χ hχ ε σ R hε hσ hσ' _

/-- Absolute marginal of the near kernel: `∫ ‖K(x - a.1)‖ dμ(a) ≤ M₀ · 12πR`, uniformly in `x`. -/
theorem near_abs_marginal (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (ε σ R : ℝ)
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hR : 0 < R) (x : Pos) :
    ∫ a, ‖radialForce χ (coreForce ε σ) R (x - a.1)‖ ∂(markLaw f t) ≤
      (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * (12*Real.pi*R) := by
  obtain ⟨hKI, hKbound⟩ := StepRest.near_kernel_L1 χ hχ ε σ R hε hσ hσ' hR
  have hKc := radial_continuous χ hχ ε σ R hε hσ hσ'
  have hM0 : 0 ≤ |C| * ∫ v : Pos, Real.exp (-(c * ‖v‖)) :=
    mul_nonneg (abs_nonneg _) (integral_nonneg fun v => (Real.exp_pos _).le)
  rw [mark_integral_real hf ht]
  have hint : Integrable (fun z : Phase => f t z * ‖radialForce χ (coreForce ε σ) R (x - z.1)‖) := by
    refine Integrable.mono' ((phase_probability_integrable hf ht).norm.mul_const (ε^(-2:ℝ)))
      ((((dens_contDiff hf ht).continuous).mul ((hKc.comp (continuous_const.sub continuous_fst)).norm)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    have hK := radial_norm_le χ hχ ε σ R hε hσ hσ' (x - z.1)
    calc ‖f t z * ‖radialForce χ (coreForce ε σ) R (x - z.1)‖‖
        = f t z * ‖radialForce χ (coreForce ε σ) R (x - z.1)‖ := by
          rw [norm_mul, Real.norm_of_nonneg (hf.positive t ht z).le, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ‖f t z‖ * ε^(-2:ℝ) := by
          rw [Real.norm_of_nonneg (hf.positive t ht z).le]
          exact mul_le_mul_of_nonneg_left hK (hf.positive t ht z).le
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hrho : ∀ y : Pos, 0 ≤ CoulombCutoff.spatialDensity f t y := fun y =>
    integral_nonneg fun v => (hf.positive t ht (y, v)).le
  have hstep1 : ∫ y, (∫ v : Pos, f t (y, v) * ‖radialForce χ (coreForce ε σ) R (x - y)‖) =
      ∫ y, CoulombCutoff.spatialDensity f t y * ‖radialForce χ (coreForce ε σ) R (x - y)‖ := by
    congr 1
    funext y
    show ∫ v : Pos, f t (y, v) * ‖radialForce χ (coreForce ε σ) R (x - y)‖ = _
    rw [integral_mul_const]
    rfl
  rw [hstep1]
  have hgi : Integrable (fun y : Pos => (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖radialForce χ (coreForce ε σ) R (x - y)‖) :=
    ((hKI.norm).comp_sub_left x).const_mul _
  calc ∫ y, CoulombCutoff.spatialDensity f t y * ‖radialForce χ (coreForce ε σ) R (x - y)‖
      ≤ ∫ y, (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖radialForce χ (coreForce ε σ) R (x - y)‖ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => mul_nonneg (hrho y) (norm_nonneg _)) hgi
          (Filter.Eventually.of_forall fun y => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact rho_bound' hf ht y)
    _ = (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ y, ‖radialForce χ (coreForce ε σ) R (x - y)‖ :=
        integral_const_mul _ _
    _ = (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ∫ y, ‖radialForce χ (coreForce ε σ) R y‖ := by
        rw [integral_sub_left_eq_self (fun y => ‖radialForce χ (coreForce ε σ) R y‖) volume x]
    _ ≤ (|C| * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * (12*Real.pi*R) := mul_le_mul_of_nonneg_left hKbound hM0

/-- (IP3-3) Centring means of the pair score: with `μ = markLaw f t`, `t ∈ [0,T]` (so `t` is in the padded window), `K = nearForce`, `|score z - score z'| ≤ 2 Cs` (`field_score_derivatives`, `j = 0`):
`|∫ pairScore f K t z a dμ(a)| ≤ C R` for every `z`, and `|∫∫ pairScore| ≤ C R`, `R = radiusR δ N`.
Route: `|pairScore| ≤ 2 Cs ‖K(z.1 - a.1)‖ ≤ 2 Cs ‖z.1 - a.1‖⁻² 1[‖z.1-a.1‖ ≤ 2R]` (IP3-2); `∫ g(a.1) dμ(a) ≤ ‖ρ‖_∞ ∫ g` where `ρ` is the position marginal of `f t` (`repulsive_density_bounds`) and `∫_{‖y‖ ≤ 2R} ‖y‖⁻² dy = 8πR` (polar coordinates, or the dyadic bound `∫_{‖y‖≤r} ‖y‖⁻² ≤ C r`; library: `integral_rpow_...`/ball volume `ball_real_volume`);
the double mean follows from the single one (`|∫∫| ≤ sup_z |∫ U z a|`).  [~60 lines]
Edge: the integrand is not integrable in general only if `K` were singular: here it is bounded by `core⁻²`, so integrable. -/
theorem centring_means_bound (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      (∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤ C*radiusR δ N) ∧
      |∫ a, ∫ b, pairScore f (nearForce χ δ σ N) t a b ∂markLaw f t ∂markLaw f t| ≤ C*radiusR δ N := by
  have hM0 : 0 ≤ (abs Cdata) * ∫ v : Pos, Real.exp (-(cdata * ‖v‖)) :=
    mul_nonneg (abs_nonneg _) (integral_nonneg fun v => (Real.exp_pos _).le)
  refine ⟨2*(abs Cdata)*(((abs Cdata) * ∫ v : Pos, Real.exp (-(cdata * ‖v‖)))*(12*Real.pi)) + 1, ?_, 2, ?_⟩
  · have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (abs_nonneg Cdata))
      (mul_nonneg hM0 (by positivity : (0:ℝ) ≤ 12*Real.pi))
    linarith
  intro f hf N hN hN2 t ht
  have hN1 : 1 ≤ N := by omega
  have hε : 0 < coreRadius δ N := coreRadius_pos hN1
  have hR : 0 < radiusR δ N := radiusR_pos hN1
  have hσ1 : σ < 1 := by linarith
  have hcC : (abs Cdata) = Cdata := abs_of_pos hf.C_pos
  have hut : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.T_pos, hf.pad_pos]⟩
  have hsc : ∀ z : Phase, ‖score f t z‖ ≤ Cdata := by
    intro z
    have h := hf.field_score_derivatives t hut z 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at h
    linarith [norm_nonneg (E f t z.1)]
  have hdiff : ∀ z a : Phase, ‖score f t z - score f t a‖ ≤ 2*Cdata := fun z a => by
    linarith [norm_sub_le (score f t z) (score f t a), hsc z, hsc a]
  have hpair : ∀ z a : Phase, ‖pairScore f (nearForce χ δ σ N) t z a‖ ≤
      2*Cdata*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N) (z.1 - a.1)‖ := by
    intro z a
    rw [Real.norm_eq_abs]
    unfold pairScore
    calc |inner ℝ (score f t z - score f t a) (nearForce χ δ σ N (z.1 - a.1))|
        ≤ ‖score f t z - score f t a‖ * ‖nearForce χ δ σ N (z.1 - a.1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (2*Cdata) * ‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N) (z.1 - a.1)‖ :=
          mul_le_mul (hdiff z a) (le_refl _) (norm_nonneg _) (by linarith [hf.C_pos])
  have hfirst : ∀ z : Phase, |∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t| ≤
      (2*(abs Cdata)*(((abs Cdata) * ∫ v : Pos, Real.exp (-(cdata * ‖v‖)))*(12*Real.pi)) + 1) * radiusR δ N := by
    intro z
    have hint := near_abs_integrable χ hχ hf hut (coreRadius δ N) σ (radiusR δ N) hε hσ hσ1 z.1
    have h1 : ‖∫ a, pairScore f (nearForce χ δ σ N) t z a ∂markLaw f t‖ ≤
        ∫ a, 2*Cdata*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N) (z.1 - a.1)‖ ∂markLaw f t :=
      norm_integral_le_of_norm_le (hint.const_mul (2*Cdata)) (ae_of_all _ fun a => hpair z a)
    have h2 := near_abs_marginal χ hχ hf hut (coreRadius δ N) σ (radiusR δ N) hε hσ hσ1 hR z.1
    rw [integral_const_mul, Real.norm_eq_abs] at h1
    have h3 : 2*Cdata * ∫ a, ‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N) (z.1 - a.1)‖ ∂markLaw f t ≤
        2*Cdata*(((abs Cdata) * ∫ v : Pos, Real.exp (-(cdata * ‖v‖)))*(12*Real.pi*radiusR δ N)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith [hf.C_pos])
    rw [hcC] at h3 ⊢
    have e : (2*Cdata*((Cdata * ∫ v : Pos, Real.exp (-(cdata * ‖v‖)))*(12*Real.pi))+1) * radiusR δ N
        = 2*Cdata*((Cdata * ∫ v : Pos, Real.exp (-(cdata * ‖v‖)))*(12*Real.pi*radiusR δ N)) + radiusR δ N := by ring
    rw [e]
    linarith
  refine ⟨hfirst, ?_⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t hut).1
  exact abs_integral_le_of_bound (g := fun a => ∫ b, pairScore f (nearForce χ δ σ N) t a b ∂markLaw f t)
    (markLaw f t) (fun a => hfirst a)

end RepulsiveChaos.RestartRest
