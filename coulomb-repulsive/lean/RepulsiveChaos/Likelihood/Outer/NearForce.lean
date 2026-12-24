module
public import RepulsiveChaos.Likelihood.Outer.ChainProof

/-! A06: absolute force-row majorants, with the core kept in the near-pair
count and the true Coulomb bound beyond it. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped ENNReal

/-- The physical softened core has no larger norm than the uncut force. -/
theorem outer_core_le_coulomb {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (x : Pos) : ‖coreForce ε σ x‖ ≤ ‖coulombKernel 1 x‖ := by
  by_cases hx : x=0
  · simp [hx,coreForce]
  by_cases hr : ε ≤ ‖x‖
  · simp [coreForce,hx,hr]
  have hxn := norm_pos_iff.mpr hx
  have h := (coreForce_bound hε hσ hσ').2 x
  rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two]
  rw [Real.rpow_neg hε.le,Real.rpow_two] at h
  exact h.trans (by simpa [one_div] using one_div_le_one_div_of_le (show 0 < ‖x‖^2 by positivity) (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hr) 2))

/-- Absolute row bound for the unscaled core, uniform over all centres. -/
theorem outer_core_abs_row {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (x : Pos) :
    (∫ z, ‖coreForce ε σ (x-z.1)‖ ∂markLaw f t) ≤
      4*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))+1 := by
  let M := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  let ρ := spatialDensity f t
  have hm : ∀ y, ‖ρ y‖ ≤ M := rho_bound' hf ht
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hρ0 (y : Pos) : 0 ≤ ρ y := integral_nonneg (fun v => (hf.positive t ht (y,v)).le)
  have hρi : Integrable ρ := rho_integrable hf ht
  have hρmass : (∫ y, ρ y) = 1 := by
    unfold ρ spatialDensity
    rw [← integral_prod _ (hf.probability t ht).1]
    exact (hf.probability t ht).2
  have hK := coreForce_bound hε hσ hσ'
  have hc : Measurable (fun y : Pos => ‖coreForce ε σ (x-y)‖) :=
    (hK.1.measurable.comp (measurable_const.sub measurable_id)).norm
  rw [outer_mark_spatial hf ht _ hc (M:=ε^(-2:ℝ)) (fun y => by simpa using hK.2 (x-y))]
  let g : Pos → ℝ := fun y => ‖coulombKernel 1 (x-y)‖ * (Metric.ball x 1).indicator 1 y
  have hg := aux_near_int 1 (show (0:ℝ)<1 by norm_num) x
  have hpt (y : Pos) : ρ y*‖coreForce ε σ (x-y)‖ ≤ M*g y+ρ y := by
    have h1 := aux_pointwise 1 (ρ:=ρ) (fun y => by simpa [Real.norm_eq_abs] using hm y) (r:=1) one_pos x y
    rw [norm_smul,Real.norm_of_nonneg (hρ0 y)] at h1
    exact (mul_le_mul_of_nonneg_left (outer_core_le_coulomb hε hσ hσ' (x-y)) (hρ0 y)).trans
      (by simpa [g,abs_of_nonneg (hρ0 y)] using h1)
  calc
    _ ≤ ∫ y, M*g y+ρ y := integral_mono_of_nonneg
      (ae_of_all _ fun y => mul_nonneg (hρ0 y) (norm_nonneg _))
      ((hg.const_mul M).add hρi) (ae_of_all _ hpt)
    _ = _ := by rw [integral_add (hg.const_mul M) hρi,integral_const_mul,hρmass,
      aux_near_integral 1 one_pos x]; simp; ring

/-- Truncation to close positions gains a power of the radius in the first
absolute force row. Use the enclosing open ball of twice the radius so
that no boundary assertion about the measure is needed. -/
theorem outer_core_near_row {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ y : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hy : 0 < y) (x : Pos) :
    (∫ z, if ‖x-z.1‖ ≤ y then ‖coreForce ε σ (x-z.1)‖ else 0 ∂markLaw f t) ≤
      8*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))*y := by
  let M := |C| *(∫ v : Pos, Real.exp (-(c*‖v‖)))
  let ρ := spatialDensity f t
  have hm : ∀ z, ‖ρ z‖ ≤ M := rho_bound' hf ht
  have hρ0 (z : Pos) : 0 ≤ ρ z := integral_nonneg (fun v => (hf.positive t ht (z,v)).le)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hK := coreForce_bound hε hσ hσ'
  let g : Pos → ℝ := fun z => if ‖x-z‖ ≤ y then ‖coreForce ε σ (x-z)‖ else 0
  have hg : Measurable g := Measurable.ite
    (measurableSet_le (measurable_const.sub measurable_id).norm measurable_const)
    (hK.1.measurable.comp (measurable_const.sub measurable_id)).norm measurable_const
  have hgb (z : Pos) : ‖g z‖ ≤ ε^(-2:ℝ) := by
    unfold g
    split
    · simpa using hK.2 (x-z)
    · rw [norm_zero]; positivity
  change (∫ z, g z.1 ∂markLaw f t) ≤ _
  rw [outer_mark_spatial hf ht g hg hgb]
  let w : Pos → ℝ := fun z => ‖coulombKernel 1 (x-z)‖ * (Metric.ball x (2*y)).indicator 1 z
  have hw := aux_near_int 1 (show 0 < 2*y by positivity) x
  have hpt (z : Pos) : ρ z*g z ≤ M*w z := by
    by_cases hz : ‖x-z‖ ≤ y
    · have hzB : z ∈ Metric.ball x (2*y) := by
        rw [Metric.mem_ball,dist_comm,dist_eq_norm]; linarith
      simp only [g,if_pos hz,w,indicator_of_mem hzB,Pi.one_apply,mul_one]
      exact (mul_le_mul_of_nonneg_left (outer_core_le_coulomb hε hσ hσ' (x-z)) (hρ0 z)).trans
        (mul_le_mul_of_nonneg_right (by simpa [Real.norm_of_nonneg (hρ0 z)] using hm z) (norm_nonneg _))
    · simp only [g,if_neg hz,mul_zero]
      exact mul_nonneg hM (mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
  have hg0 (z : Pos) : 0 ≤ g z := by unfold g; split <;> positivity
  calc
    _ ≤ ∫ z, M*w z := integral_mono_of_nonneg
      (ae_of_all _ fun z => mul_nonneg (hρ0 z) (hg0 z)) (hw.const_mul M) (ae_of_all _ hpt)
    _ = _ := by
      rw [integral_const_mul,aux_near_integral 1 (show 0 < 2*y by positivity) x]
      simp; ring

/-- A symmetric envelope for both force-row orientations. -/
noncomputable def outerForceEnvelope (δ σ C : ℝ) (N : ℕ) (z z' : Phase) : ℝ :=
  charge N*‖coreForce (coreRadius δ N) σ (z.1-z'.1)‖+2*charge N*C

theorem outer_forceEnvelope_symm (δ σ C : ℝ) (N : ℕ) (z z' : Phase) :
    outerForceEnvelope δ σ C N z z' = outerForceEnvelope δ σ C N z' z := by
  unfold outerForceEnvelope
  rw [← neg_sub z.1 z'.1,coreForce_odd,norm_neg]

theorem outer_forceRow_le_envelope {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {N : ℕ} (hN : 2 ≤ N) (δ σ : ℝ) (Z : Config N) (i j : Fin N) :
    ‖forceRow δ σ f t Z i j‖ ≤ outerForceEnvelope δ σ C N (Z i) (Z j) := by
  have hn : (0:ℝ)<N := by positivity
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hq : 0 ≤ charge N := inv_nonneg.mpr hn.le
  have hN1 : 0 ≤ (N:ℝ)-1 := by linarith
  have hE : ‖E f t (Z i).1‖ ≤ C := by
    have h := hf.field_score_derivatives t ht (Z i) 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at h
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  unfold forceRow outerForceEnvelope
  by_cases he : i=j
  · rw [if_pos he,norm_zero]; positivity [hf.C_pos]
  rw [if_neg he]
  have hinv : ((N:ℝ)-1)⁻¹ ≤ 2*charge N := by
    rw [charge,← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by linarith : 0 < (N:ℝ)-1) hn).2
    linarith
  calc
    _ ≤ ‖charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1)‖ +
        ‖((N:ℝ)-1)⁻¹ • E f t (Z i).1‖ := norm_sub_le _ _
    _ ≤ charge N*‖coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1)‖ + (2*charge N)*C := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hq,Real.norm_of_nonneg (inv_nonneg.mpr hN1)]
      exact add_le_add le_rfl (mul_le_mul hinv hE (norm_nonneg _) (by positivity))


theorem outer_forceEnvelope_caps (δ σ C : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < 1) (hC : 0 ≤ C) :
    let H := outerForceEnvelope δ σ C N
    Measurable (Function.uncurry H) ∧
    (∀ z z', H z z' ∈ Icc 0 ((1+2*C)*coreM δ N)) ∧
    (∀ z z', avgTau δ N < ‖z.1-z'.1‖ →
      H z z' ≤ (1+2*C)*charge N/(avgTau δ N)^2) := by
  let ε := coreRadius δ N
  let τ := avgTau δ N
  let q := charge N
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := zero_lt_one.trans_le hn1
  have hε : 0 < ε := Real.rpow_pos_of_pos hn _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hn _
  have hετ : ε ≤ τ := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hε1 := hετ.trans hτ1
  have hq : 0 ≤ q := inv_nonneg.mpr hn.le
  have hK := coreForce_bound hε hσ hσ'
  dsimp only
  have hc : Continuous (fun p : Phase × Phase => outerForceEnvelope δ σ C N p.1 p.2) := by
    unfold outerForceEnvelope
    exact (continuous_const.mul (hK.1.comp
      ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))).norm).add continuous_const
  refine ⟨hc.measurable,?_,?_⟩
  · intro z z'
    change 0 ≤ q*‖coreForce ε σ (z.1-z'.1)‖+2*q*C ∧
      q*‖coreForce ε σ (z.1-z'.1)‖+2*q*C ≤ (1+2*C)*(q/ε^2)
    have hεb : 1 ≤ 1/ε^2 := (le_div_iff₀ (by positivity)).2 (by nlinarith [hε1])
    have hk := hK.2 (z.1-z'.1)
    rw [Real.rpow_neg hε.le,Real.rpow_two,← one_div] at hk
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ q*(1/ε^2)+2*q*C*(1/ε^2) := add_le_add
        (mul_le_mul_of_nonneg_left hk hq) (le_mul_of_one_le_right (by positivity) hεb)
      _ = _ := by ring
  · intro z z' hz
    have hτb : 1 ≤ 1/τ^2 := (le_div_iff₀ (by positivity)).2 (by nlinarith [hτ1])
    have hd : 0 < ‖z.1-z'.1‖ := hτ.trans hz
    have hk := outer_core_le_coulomb hε hσ hσ' (z.1-z'.1)
    rw [norm_coulombKernel_eq,abs_one,one_mul,Real.rpow_neg (norm_nonneg _),Real.rpow_two,← one_div] at hk
    have hb : ‖coreForce ε σ (z.1-z'.1)‖ ≤ 1/τ^2 := hk.trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ hτ.le hz.le 2))
    change q*‖coreForce ε σ (z.1-z'.1)‖+2*q*C ≤ _
    calc
      _ ≤ q*(1/τ^2)+2*q*C*(1/τ^2) := add_le_add
        (mul_le_mul_of_nonneg_left hb hq) (le_mul_of_one_le_right (by positivity) hτb)
      _ = _ := by ring

theorem outer_forceEnvelope_row {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (δ σ : ℝ) {N : ℕ} (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1)
    (z : Phase) :
    (∫ a, outerForceEnvelope δ σ C N z a ∂markLaw f t) ≤
      charge N*(4*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))+1+2*C) := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  have hε := coreRadius_pos hN δ
  have hK := coreForce_bound hε hσ hσ'
  have hi : Integrable (fun a : Phase => ‖coreForce (coreRadius δ N) σ (z.1-a.1)‖) (markLaw f t) :=
    Integrable.of_bound (hK.1.measurable.comp (measurable_const.sub measurable_fst)).norm.aestronglyMeasurable _
      (ae_of_all _ fun a => by simpa using hK.2 (z.1-a.1))
  have hq : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
  unfold outerForceEnvelope
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have hh := mul_le_mul_of_nonneg_left (outer_core_abs_row hf ht hε hσ hσ' z.1) hq
  linarith

/-- Near-envelope row, uniformly in the centre and all 0<y≤1. -/
theorem outer_forceEnvelope_near_row {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (δ σ : ℝ) {N : ℕ} (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1)
    {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (z : Phase) :
    (∫ a, if ‖z.1-a.1‖ ≤ y then outerForceEnvelope δ σ C N z a else 0 ∂markLaw f t) ≤
      charge N*(8*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))+
        2*C*C*volume.real (Metric.ball (0:Pos) 1)*(∫ v : Pos, Real.exp (-c*‖v‖)))*y := by
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t ht).1
  let q := charge N
  let ε := coreRadius δ N
  have hq : 0 ≤ q := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hε := coreRadius_pos hN δ
  have hK := coreForce_bound hε hσ hσ'
  let U : Phase → ℝ := fun a => if ‖z.1-a.1‖ ≤ y then ‖coreForce ε σ (z.1-a.1)‖ else 0
  let W : Phase → ℝ := fun a => shellInd z.1 y a.1
  have hUm : Measurable U := Measurable.ite
    (measurableSet_le (measurable_const.sub measurable_fst).norm measurable_const)
    (hK.1.measurable.comp (measurable_const.sub measurable_fst)).norm measurable_const
  have hUi : Integrable U (markLaw f t) := by
    refine Integrable.of_bound hUm.aestronglyMeasurable (ε^(-2:ℝ)) (ae_of_all _ fun a => ?_)
    unfold U; split
    · simpa using hK.2 (z.1-a.1)
    · rw [norm_zero]; positivity
  have hWi : Integrable W (markLaw f t) := Integrable.of_bound
    ((shellInd_measurable _ _).comp measurable_fst).aestronglyMeasurable 1
    (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (shellInd_nonneg _ _ _)]; exact shellInd_le_one _ _ _)
  have he (a : Phase) : (if ‖z.1-a.1‖ ≤ y then outerForceEnvelope δ σ C N z a else 0) =
      q*U a + (2*q*C)*W a := by
    have hm : a.1 ∈ Metric.closedBall z.1 y ↔ ‖z.1-a.1‖ ≤ y := by
      rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
    by_cases h : ‖z.1-a.1‖ ≤ y
    · simp [h, U, W,shellInd,indicator_of_mem (hm.mpr h),outerForceEnvelope,q,ε]
    · simp [h, U, W,shellInd,indicator_of_notMem (fun ha => h (hm.mp ha))]
  simp_rw [he]
  rw [integral_add (hUi.const_mul _) (hWi.const_mul _),integral_const_mul,integral_const_mul]
  have hU := outer_core_near_row hf ht hε hσ hσ' hy z.1
  have hW := shell_density_ball_bound hf ht z.1 hy.le
  rw [← tp_markLaw_integral_eq hf ht (fun w : Phase => shellInd z.1 y w.1)] at hW
  have hW' : (∫ a, W a ∂markLaw f t) ≤
      C*(y^3*volume.real (Metric.ball (0:Pos) 1)*∫ v : Pos, Real.exp (-c*‖v‖)) := hW
  have hW'' : (∫ a, W a ∂markLaw f t) ≤
      C*(y*volume.real (Metric.ball (0:Pos) 1)*∫ v : Pos, Real.exp (-c*‖v‖)) := by
    refine hW'.trans ?_
    have hy3 : y^3 ≤ y := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy1)]
    gcongr
    exact hf.C_pos.le
  have hUb : (∫ a, U a ∂markLaw f t) ≤
      8*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))*y := hU
  calc
    _ ≤ q*(8*Real.pi*(|C| *(∫ v : Pos, Real.exp (-(c*‖v‖))))*y)+
        (2*q*C)*(C*(y*volume.real (Metric.ball (0:Pos) 1)*∫ v : Pos, Real.exp (-c*‖v‖))) :=
      add_le_add (mul_le_mul_of_nonneg_left hUb hq)
        (mul_le_mul_of_nonneg_left hW'' (by positivity [hf.C_pos]))
    _ = _ := by ring

end RepulsiveChaos
