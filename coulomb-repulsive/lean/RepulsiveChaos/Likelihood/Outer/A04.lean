module

public import RepulsiveChaos.Likelihood.Average
public import CoulombCutoff.Infra.Potential.RegularisationKernel
public import CoulombCutoff.Short.S4Average.Pairs

/-! A04: fixed-time outermost likelihood estimate, with uniform leading constant. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- The physical outer kernel vanishes on the averaging ball and is no larger
than the Coulomb kernel elsewhere. -/
theorem outer_kernel_bounds {δ σ : ℝ} {N : ℕ} {χ : ℝ → ℝ}
    (hχ : RadialCutoff χ) (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) :
    let τ := avgTau δ N
    let K := outerForce χ δ σ N
    Continuous K ∧ (∀ x, K (-x) = -K x) ∧
      (∀ x, ‖K x‖ ≤ ‖CoulombCutoff.coulombKernel 1 x‖) ∧
      (∀ x, ‖K x‖ ≤ τ⁻¹^2) ∧
      (∀ x, ‖K x‖^2 ≤ 16*(τ+‖x‖)^(-(4:ℝ))) := by
  dsimp only
  let τ := avgTau δ N
  let ε := coreRadius δ N
  let K := outerForce χ δ σ N
  have ht : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have he : 0 < ε := coreRadius_pos hN δ
  have hKe : ∀ x, K x = (1-χ (‖x‖/τ)) • coreForce ε σ x := by
    intro x
    unfold K outerForce radialForce τ ε
    rw [sub_smul,one_smul]
  have hcn : ∀ x, ‖K x‖ ≤ ‖CoulombCutoff.coulombKernel 1 x‖ := by
    intro x
    rw [hKe,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hχ.range _).2)]
    have hc := core_norm_le_coul he hσ hσ' x
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hχ.range (‖x‖/τ)).1])).trans hc
  have hzero (x : Pos) (hx : ‖x‖ ≤ τ) : K x = 0 := by
    rw [hKe,hχ.inner _ ((div_le_iff₀ ht).mpr (by simpa using hx)),sub_self,zero_smul]
  have hnorm (x : Pos) : ‖CoulombCutoff.coulombKernel 1 x‖ = ‖x‖⁻¹^2 := by
    rw [CoulombCutoff.norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two,inv_pow]
  change Continuous K ∧ (∀ x, K (-x) = -K x) ∧
    (∀ x, ‖K x‖ ≤ ‖CoulombCutoff.coulombKernel 1 x‖) ∧
    (∀ x, ‖K x‖ ≤ τ⁻¹^2) ∧ (∀ x, ‖K x‖^2 ≤ 16*(τ+‖x‖)^(-(4:ℝ)))
  refine ⟨?_,?_,hcn,?_,?_⟩
  · exact (by
      unfold K outerForce radialForce
      exact (coreForce_bound he hσ hσ').1.sub
        ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (coreForce_bound he hσ hσ').1))
  · intro x
    rw [hKe,hKe,norm_neg,coreForce_odd,smul_neg]
  · intro x
    by_cases hx : ‖x‖ ≤ τ
    · rw [hzero x hx,norm_zero]; positivity
    · refine (hcn x).trans ?_
      rw [hnorm]
      gcongr
      exact (lt_of_not_ge hx).le
  · intro x
    by_cases hx : ‖x‖ ≤ τ
    · rw [hzero x hx,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]; positivity
    · have hx0 : 0 < ‖x‖ := ht.trans (lt_of_not_ge hx)
      have hτx : τ + ‖x‖ ≤ 2*‖x‖ := by linarith
      have hk := hcn x
      rw [hnorm] at hk
      have h1 : ‖K x‖^2 ≤ (‖x‖⁻¹^2)^2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
      refine h1.trans ?_
      rw [Real.rpow_neg (by positivity),show (4:ℝ) = (4:ℕ) by norm_num,
        Real.rpow_natCast,← pow_mul,← inv_pow]
      norm_num
      have hpow : (τ+‖x‖)^4 ≤ 16*‖x‖^4 := by
        calc _ ≤ (2*‖x‖)^4 := pow_le_pow_left₀ (by positivity) hτx 4
          _ = _ := by ring
      rw [← one_div,← div_eq_mul_inv]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hpow)


/-- Integrating a bounded function of position under the mark law equals
integration against the spatial marginal. -/
theorem outer_mark_spatial {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (g : Pos → ℝ) (hg : Measurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    (∫ z, g z.1 ∂markLaw f t) = ∫ y, CoulombCutoff.spatialDensity f t y * g y := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hi : Integrable (fun z : Phase => g z.1) (markLaw f t) :=
    Integrable.of_bound (hg.comp measurable_fst).aestronglyMeasurable M
      (Eventually.of_forall fun z => hM z.1)
  have hi' := (mark_integrable_iff hf ht _).mp hi
  rw [mark_integral_eq hf ht]
  rw [Measure.volume_eq_prod] at hi' ⊢
  rw [integral_prod _ hi']
  congr 1
  funext y
  unfold CoulombCutoff.spatialDensity
  change (∫ v : Pos, f t (y,v) * g y) = (∫ v : Pos, f t (y,v)) * g y
  rw [integral_mul_const]

/-- Uniform first/second absolute moment estimates for the exterior force,
by the Coulomb near/far split and a rescaled integrable fourth-power majorant. -/
theorem outer_force_rows {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {δ σ : ℝ} {N : ℕ} {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) :
    let τ := avgTau δ N
    let K := outerForce χ δ σ N
    let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
    let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
    ∀ x, (∫ z, ‖K (x-z.1)‖ ∂markLaw f t) ≤ 4*Real.pi*M+1 ∧
      (∫ z, ‖K (x-z.1)‖^2 ∂markLaw f t) ≤ 16*M*J/τ := by
  dsimp only
  let τ := avgTau δ N
  let K := outerForce χ δ σ N
  let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let ρ := CoulombCutoff.spatialDensity f t
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hK := outer_kernel_bounds (δ:=δ) hχ hN hσ hσ'
  have hm : ∀ y, ‖ρ y‖ ≤ M := rho_bound' hf ht
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hρ0 (y : Pos) : 0 ≤ ρ y := integral_nonneg (fun v => (hf.positive t ht (y,v)).le)
  have hρi : Integrable ρ := rho_integrable hf ht
  have hρmass : (∫ y, ρ y) = 1 := by
    unfold ρ CoulombCutoff.spatialDensity
    rw [← integral_prod _ (hf.probability t ht).1]
    exact (hf.probability t ht).2
  intro x
  have hKc : Continuous K := hK.1
  have hKbound : ∀ y, ‖K y‖ ≤ τ⁻¹^2 := hK.2.2.2.1
  have hKi (g : Pos → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ y, ‖g y‖ ≤ B) :
      Integrable (fun y => ρ y * g y) := by
    refine (hρi.norm.mul_const B).mono' ((rho_measurable hf ht).mul hg).aestronglyMeasurable ?_
    exact Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)
  refine ⟨?_,?_⟩
  · rw [outer_mark_spatial hf ht (fun y => ‖K (x-y)‖)
      (hKc.measurable.comp (measurable_const.sub measurable_id)).norm
      (M := τ⁻¹^2) (fun y => by simpa using hKbound (x-y))]
    have hi := hKi (fun y => ‖K (x-y)‖)
      (hKc.measurable.comp (measurable_const.sub measurable_id)).norm (τ⁻¹^2)
      (fun y => by simpa using hKbound (x-y))
    let g : Pos → ℝ := fun y => ‖CoulombCutoff.coulombKernel 1 (x-y)‖ * (Metric.ball x 1).indicator 1 y
    have hg := CoulombCutoff.aux_near_int 1 (show (0:ℝ) < 1 by norm_num) x
    have hpt (y : Pos) : ρ y * ‖K (x-y)‖ ≤ M*g y + ρ y := by
      have h1 := CoulombCutoff.aux_pointwise 1 (ρ:=ρ)
        (fun y => by simpa [Real.norm_eq_abs] using hm y) (r:=1) one_pos x y
      rw [norm_smul,Real.norm_of_nonneg (hρ0 y)] at h1
      have h2 := mul_le_mul_of_nonneg_left (hK.2.2.1 (x-y)) (hρ0 y)
      exact h2.trans (by simpa [g,abs_of_nonneg (hρ0 y)] using h1)
    calc _ ≤ ∫ y, M*g y + ρ y := integral_mono hi ((hg.const_mul M).add hρi) hpt
      _ = _ := by rw [integral_add (hg.const_mul M) hρi,integral_const_mul,hρmass,
                       CoulombCutoff.aux_near_integral 1 one_pos x]
                  simp; ring
  · have hb2 (y : Pos) : ‖(‖K (x-y)‖^2 : ℝ)‖ ≤ (τ⁻¹^2)^2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKbound _) 2
    rw [outer_mark_spatial hf ht (fun y => ‖K (x-y)‖^2)
      ((hKc.measurable.comp (measurable_const.sub measurable_id)).norm.pow_const 2) hb2]
    have hi := hKi (fun y => ‖K (x-y)‖^2)
      ((hKc.measurable.comp (measurable_const.sub measurable_id)).norm.pow_const 2) ((τ⁻¹^2)^2) hb2
    let w : Pos → ℝ := fun y => (τ+‖y‖)^(-(4:ℝ))
    have hw : Integrable w := by
      simpa only [w,sub_zero] using CoulombCutoff.integrable_add_norm_rpow (α:=0) (δ:=τ) (by norm_num) hτ
    have hws : Integrable (fun y => w (x-y)) := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hw
    have hpt (y : Pos) : ρ y * ‖K (x-y)‖^2 ≤ (16*M)*w (x-y) := by
      calc _ ≤ ρ y * (16*w (x-y)) :=
          mul_le_mul_of_nonneg_left (hK.2.2.2.2 _) (hρ0 y)
        _ ≤ M * (16*w (x-y)) := mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_of_nonneg (hρ0 y)] using hm y) (by dsimp [w]; positivity)
        _ = _ := by ring
    calc _ ≤ ∫ y, (16*M)*w (x-y) := integral_mono hi (hws.const_mul _) hpt
      _ = _ := by
        rw [integral_const_mul,integral_sub_left_eq_self]
        have h := CoulombCutoff.integral_add_norm_rpow (α:=0) (δ:=τ) hτ
        simp only [sub_zero,zero_sub,Real.rpow_neg_one] at h
        rw [show (∫ y, w y) = τ⁻¹*J from h]
        ring

/-- Centering preserves the exterior force's absolute row and square row
bounds, with fixed constants depending only on the data. -/
theorem outer_centred_rows {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {δ σ : ℝ} {N : ℕ} {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) (hτ1 : avgTau δ N ≤ 1) :
    let τ := avgTau δ N
    let K := outerForce χ δ σ N
    let H := centredScore f K t
    let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
    let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
    let A := 4*Real.pi*M+1
    let D := 8*C^2*(16*M*J + A^2)
    (∀ z, ∫ z', |H z z'| ∂markLaw f t ≤ 4*C*A) ∧
    (∀ z, ∫ z', H z z'^2 ∂markLaw f t ≤ D/τ) ∧
    (∀ z z', |H z z'| ≤ 4*C*τ⁻¹^2) := by
  dsimp only
  have hC : 0 < C := hf.C_pos
  let τ := avgTau δ N
  let K := outerForce χ δ σ N
  let H := centredScore f K t
  let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let A := 4*Real.pi*M+1
  let D := 8*C^2*(16*M*J + A^2)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hM : 0 ≤ M := by dsimp [M]; exact mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hA : 0 < A := by dsimp [A]; positivity
  have hK := outer_kernel_bounds (δ:=δ) hχ hN hσ hσ'
  have hrows := outer_force_rows hf ht (δ:=δ) hχ hN hσ hσ'
  have hKm : Measurable K := hK.1.measurable
  have hKsup : ∀ x, ‖K x‖ ≤ τ⁻¹^2 := hK.2.2.2.1
  have hKodd : ∀ x, K (-x) = -K x := hK.2.1
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hHf := centredScore_facts hf K hKm hKodd ⟨τ⁻¹^2,by positivity,hKsup⟩ t ht
  have hscore (z : Phase) : ‖score f t z‖ ≤ C := by
    have h := hf.field_score_derivatives t ht z 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero] at h
    linarith [norm_nonneg (E f t z.1)]
  have hmean (x : Pos) : ‖forceMean K f t x‖ ≤ A := by
    unfold forceMean
    exact (norm_integral_le_integral_norm _).trans (hrows x).1
  have hpair (z z' : Phase) : |pairScore f K t z z'| ≤ 2*C*‖K (z.1-z'.1)‖ := by
    unfold pairScore
    refine (abs_real_inner_le_norm _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hscore z,hscore z'])
  have hpr (z z' : Phase) :
      |H z z'| ≤ 2*C*‖K (z.1-z'.1)‖ + 2*C*A := by
    have he := centred_eq hf ht K hKm hKodd _ hKsup z z'
    have hs (y : Phase) : |inner ℝ (score f t y) (forceMean K f t y.1)| ≤ C*A :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hscore y) (hmean y.1) (norm_nonneg _) hf.C_pos.le)
    change |centredScore f K t z z'| ≤ _
    rw [he]
    calc _ ≤ |pairScore f K t z z' - inner ℝ (score f t z) (forceMean K f t z.1)| +
        |inner ℝ (score f t z') (forceMean K f t z'.1)| := abs_sub _ _
      _ ≤ |pairScore f K t z z'| + |inner ℝ (score f t z) (forceMean K f t z.1)| +
        |inner ℝ (score f t z') (forceMean K f t z'.1)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by linarith [hpair z z',hs z,hs z']
  have hsup (z z' : Phase) : |H z z'| ≤ 4*C*τ⁻¹^2 := by
    have he := centred_eq hf ht K hKm hKodd _ hKsup z z'
    have hs (y : Phase) : |inner ℝ (score f t y) (forceMean K f t y.1)| ≤ C*τ⁻¹^2 :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hscore y)
        (forceMean_norm_le hf ht K _ hKsup _) (norm_nonneg _) hf.C_pos.le)
    change |centredScore f K t z z'| ≤ _
    rw [he]
    calc _ ≤ |pairScore f K t z z' - inner ℝ (score f t z) (forceMean K f t z.1)| +
        |inner ℝ (score f t z') (forceMean K f t z'.1)| := abs_sub _ _
      _ ≤ |pairScore f K t z z'| + |inner ℝ (score f t z) (forceMean K f t z.1)| +
        |inner ℝ (score f t z') (forceMean K f t z'.1)| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ _ := by
        have hh := (hpair z z').trans (mul_le_mul_of_nonneg_left (hKsup _) (by positivity : 0 ≤ 2*C))
        linarith [hs z,hs z']
  have hKmrow (z : Phase) : Measurable (fun z' : Phase => ‖K (z.1-z'.1)‖) :=
    (hKm.comp (measurable_const.sub measurable_fst)).norm
  have hKi (z : Phase) : Integrable (fun z' : Phase => ‖K (z.1-z'.1)‖) (markLaw f t) :=
    Integrable.of_bound (hKmrow z).aestronglyMeasurable (τ⁻¹^2)
      (Eventually.of_forall fun z' => by simpa using hKsup (z.1-z'.1))
  have hKi2 (z : Phase) : Integrable (fun z' : Phase => ‖K (z.1-z'.1)‖^2) (markLaw f t) :=
    Integrable.of_bound ((hKmrow z).pow_const 2).aestronglyMeasurable ((τ⁻¹^2)^2)
      (Eventually.of_forall fun z' => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hKsup _) 2)
  have hHi2 (z : Phase) : Integrable (fun z' : Phase => H z z'^2) (markLaw f t) :=
    Integrable.of_bound ((hHf.1.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      ((4*C*τ⁻¹^2)^2) (Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsup _ _) 2)
  refine ⟨?_,?_,hsup⟩
  · intro z
    calc _ ≤ ∫ z', 2*C*‖K (z.1-z'.1)‖ + 2*C*A ∂markLaw f t :=
        integral_mono ((hHf.2.2.2.2.1 z).1.abs) (((hKi z).const_mul _).add (integrable_const _)) (hpr z)
      _ = 2*C*(∫ z', ‖K (z.1-z'.1)‖ ∂markLaw f t)+2*C*A := by
        rw [integral_add ((hKi z).const_mul _) (integrable_const _),integral_const_mul,integral_const]; simp
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left (hrows z.1).1 (by positivity : 0 ≤ 2*C)]
  · intro z
    have hsq (z' : Phase) : H z z'^2 ≤ 8*C^2*‖K (z.1-z'.1)‖^2 + 8*C^2*A^2 := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hpr z z') 2
      rw [sq_abs] at hp
      refine hp.trans ?_
      nlinarith [sq_nonneg (2*C*(‖K (z.1-z'.1)‖-A))]
    calc _ ≤ ∫ z', 8*C^2*‖K (z.1-z'.1)‖^2 + 8*C^2*A^2 ∂markLaw f t :=
        integral_mono (hHi2 z) (((hKi2 z).const_mul _).add (integrable_const _)) hsq
      _ = 8*C^2*(∫ z', ‖K (z.1-z'.1)‖^2 ∂markLaw f t)+8*C^2*A^2 := by
        rw [integral_add ((hKi2 z).const_mul _) (integrable_const _),integral_const_mul,integral_const]; simp
      _ ≤ 8*C^2*(16*M*J/τ)+8*C^2*A^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (hrows z.1).2 (by positivity)) le_rfl
      _ ≤ D/τ := by
        dsimp [D]
        apply (le_div_iff₀ hτ).mpr
        have ht' : τ ≤ 1 := hτ1
        have hh : 8*C^2*A^2*τ ≤ 8*C^2*A^2 := mul_le_of_le_one_right (by positivity) ht'
        field_simp
        nlinarith

set_option maxHeartbeats 1000000 in
/-- A04: outer forcing test with constant independent of confidence a
(N₀ may depend on a). This quantifier order is required in the stop argument. -/
theorem outermost_test_proof (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T,
        productLaw f t N {Z | C*a*likelihoodScale δ N <
          |scoreSum f (outerForce χ δ σ N) t Z|} ≤
          ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
  by_cases hC : 0 < Cdata
  swap
  · exact ⟨1,by norm_num,fun a ha => ⟨0,fun f hf => False.elim (hC hf.C_pos)⟩⟩
  let M := |Cdata| * (∫ v : Pos, Real.exp (-(cdata*‖v‖)))
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let A := 4*Real.pi*M+1
  let D := 8*Cdata^2*(16*M*J+A^2)
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨Cg,hCg,hglz⟩ := CoulombCutoff.glz_tail
  let W := 2*Real.sqrt D + 4*Cdata*A + 4*Cdata
  have hW : 0 < W := by dsimp [W]; positivity
  let C := 2*Cg*W*Real.exp 1
  have hC0 : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC0,?_⟩
  intro a ha
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge ((2*a)^2)
  refine ⟨N₀,?_⟩
  intro f hf N hN hN' t ht
  have hN1 : 1 ≤ N := by omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hσ1 : σ < 1 := by linarith
  let p := likelihoodScale δ N
  let τ := avgTau δ N
  let q := 2*a*p
  let K := outerForce χ δ σ N
  let H := centredScore f K t
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hp1 : 1 ≤ p := Real.one_le_rpow hn1 (by linarith)
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hq2 : 2 ≤ q := by dsimp [q]; nlinarith
  have hq : 0 < q := by linarith
  have hpτ : 1 ≤ p*τ := by
    dsimp [p,τ,likelihoodScale,avgTau]
    rw [← Real.rpow_add hn]
    exact Real.one_le_rpow hn1 (by linarith)
  have hqτ : 1 ≤ q*τ := by
    dsimp [q]
    rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hpτ (show 0 ≤ 2*a by linarith)]
  have haN : 2*a ≤ Real.sqrt N := by
    have hh : (2*a)^2 ≤ (N:ℝ) := hN₀.trans (by exact_mod_cast hN)
    nlinarith [Real.sq_sqrt hn.le,Real.sqrt_nonneg (N:ℝ)]
  have hqNt : q ≤ (N:ℝ)*τ^2 := by
    calc q ≤ Real.sqrt N * p := mul_le_mul_of_nonneg_right haN hp.le
      _ ≤ _ := by
        have he : (N:ℝ)*τ^2 = (N:ℝ)^(1+(-1/6+δ/6)*2:ℝ) := by
          dsimp [τ,avgTau]
          rw [← Real.rpow_natCast ((N:ℝ)^(-1/6+δ/6:ℝ)) 2,← Real.rpow_mul hn.le]
          calc _ = (N:ℝ)^(1:ℝ)*(N:ℝ)^((-1/6+δ/6)*2:ℝ) := by
                 simp only [Real.rpow_one,Nat.cast_ofNat]
            _ = _ := by rw [← Real.rpow_add hn]
        rw [he,Real.sqrt_eq_rpow]
        dsimp [p,likelihoodScale]
        rw [← Real.rpow_add hn]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  have hqNt1 : q ≤ (N:ℝ)*τ := hqNt.trans
    (mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hτ1 hτ.le]) hn.le)
  have hK := outer_kernel_bounds (δ:=δ) hχ hN1 hσ hσ1
  have hrows := outer_centred_rows hf (stop_padded hf ht) (δ:=δ) hχ hN1 hσ hσ1 hτ1
  have hH := centredScore_facts hf K hK.1.measurable hK.2.1
    ⟨τ⁻¹^2,by positivity,hK.2.2.2.1⟩ t (stop_padded hf ht)
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t (stop_padded hf ht)).1
  have hR : 0 ≤ D/τ := by positivity
  have hS : 0 ≤ 4*Cdata*τ⁻¹^2 := by positivity
  have hA' : ∀ z, ∫ z', |H z z'| ∂markLaw f t ≤ 4*Cdata*A := hrows.1
  have hA'' : ∀ z', ∫ z, |H z z'| ∂markLaw f t ≤ 4*Cdata*A := by
    intro z
    have he : (∫ w, |H w z| ∂markLaw f t) = (∫ w, |H z w| ∂markLaw f t) := by
      congr 1
      funext w
      rw [show H w z = H z w from hH.2.2.2.1 w z]
    rw [he]
    exact hA' z
  have hnorms := CoulombCutoff.glz_norms_of_bounds (markLaw f t) H hH.1
    (show 0 ≤ 4*Cdata*A by positivity) hA' hA'' hrows.2.1 hrows.2.2
  have hsqrt1 : Real.sqrt q * Real.sqrt (D/τ) ≤ q*Real.sqrt D := by
    rw [← Real.sqrt_mul hq.le]
    calc _ ≤ Real.sqrt (q^2*D) := by
          apply Real.sqrt_le_sqrt
          rw [← mul_div_assoc]
          apply (div_le_iff₀ hτ).mpr
          nlinarith only [mul_le_mul_of_nonneg_left hqτ (show 0 ≤ q*D by positivity)]
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq.le]
  have hsqrt2 : Real.sqrt q * Real.sqrt (D/τ) ≤ Real.sqrt N*Real.sqrt D := by
    rw [← Real.sqrt_mul hq.le,← Real.sqrt_mul hn.le,← mul_div_assoc]
    apply Real.sqrt_le_sqrt
    apply (div_le_iff₀ hτ).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hqNt1 hD]
  have hqpow : q^(3/2:ℝ) = q*Real.sqrt q := by
    rw [Real.sqrt_eq_rpow,mul_comm,← Real.rpow_add_one hq.ne']
    congr 1
    ring
  have hthird : q^(3/2:ℝ)/Real.sqrt N * Real.sqrt (D/τ) ≤ q*Real.sqrt D := by
    rw [hqpow]
    calc _ = q*(Real.sqrt q*Real.sqrt (D/τ))/Real.sqrt N := by ring
      _ ≤ q*Real.sqrt D := (div_le_iff₀ (Real.sqrt_pos.2 hn)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hsqrt2 hq.le])
  have hfourth : q^2/(N:ℝ)*(4*Cdata*τ⁻¹^2) ≤ q*(4*Cdata) := by
    rw [inv_pow]
    have he : q^2/(N:ℝ)*(4*Cdata*(τ^2)⁻¹) = (q^2*(4*Cdata))/((N:ℝ)*τ^2) := by
      field_simp
    rw [he]
    exact (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hqNt (show 0 ≤ q*(4*Cdata) by positivity)])
  have hWb : Real.sqrt q*Real.sqrt (D/τ) + q*(4*Cdata*A) +
      q^(3/2:ℝ)/Real.sqrt N*Real.sqrt (D/τ) + q^2/N*(4*Cdata*τ⁻¹^2) ≤ q*W := by
    dsimp [W]
    linarith only [hsqrt1,hthird,hfourth]
  have hu : 0 < C*a*p := by positivity
  have htail := hglz (markLaw f t) H hH.1 hH.2.2.2.1
    (fun z => (hH.2.2.2.2.1 z).2)
    (Real.sqrt_nonneg _) (show 0 ≤ 4*Cdata*A by positivity) (Real.sqrt_nonneg _) hS
    hnorms.1 hnorms.2.1 hnorms.2.2.1 hnorms.2.2.2 N hN1 q hq2 (C*a*p) hu
  have hscore (Z : Config N) :
      scoreSum f K t Z = (N:ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j) := by
    unfold scoreSum pairSum charge H
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Finset.univ.filter (fun j : Fin N => i < j) = Finset.Ioi i by ext j; simp]
  have hrat : Cg*(Real.sqrt q*Real.sqrt (D/τ) + q*(4*Cdata*A) +
      q^(3/2:ℝ)/Real.sqrt N*Real.sqrt (D/τ) + q^2/N*(4*Cdata*τ⁻¹^2))/(C*a*p)
        ≤ Real.exp (-1) := by
    apply (div_le_iff₀ hu).mpr
    have hh := mul_le_mul_of_nonneg_left hWb hCg.le
    have he : Real.exp (-1)*(C*a*p) = Cg*(q*W) := by
      dsimp [C,q]
      rw [Real.exp_neg]
      field_simp
    rw [he]
    exact hh
  have hrat0 : 0 ≤ Cg*(Real.sqrt q*Real.sqrt (D/τ) + q*(4*Cdata*A) +
      q^(3/2:ℝ)/Real.sqrt N*Real.sqrt (D/τ) + q^2/N*(4*Cdata*τ⁻¹^2))/(C*a*p) := by positivity
  calc _ ≤ (productLaw f t N) {Z | C*a*p ≤ |scoreSum f K t Z|} :=
      measure_mono (fun Z hz => (show C*a*p ≤ |scoreSum f K t Z| from le_of_lt (show C*a*p < |scoreSum f K t Z| from hz)))
    _ ≤ _ := by
      have he : productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t) := rfl
      rw [he]
      simp_rw [hscore]
      refine htail.trans (ENNReal.ofReal_le_ofReal ?_)
      calc _ ≤ (Real.exp (-1))^q := Real.rpow_le_rpow hrat0 hrat hq.le
        _ = Real.exp (-q) := by rw [← Real.exp_mul]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [q]; nlinarith)


end RepulsiveChaos
