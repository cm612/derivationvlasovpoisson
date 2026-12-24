module
public import RepulsiveChaos.Restart.Rest.Coefficient.ContactGeometry

@[expose] public section
namespace RepulsiveChaos.RestartRest
open CoulombCutoff MeasureTheory Set Filter Classical
open scoped ENNReal

/-- The symmetric contact kernel with one linear speed weight on each
endpoint. Its row mean is uniformly O(D³), even for unbounded velocities. -/
noncomputable def contactWeight (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (z z' : Phase) : ℝ :=
  if contactPair φ a b d z z' then ((1+‖z.2‖)*(1+‖z'.2‖))⁻¹ else 0

theorem contactWeight_symm (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (z z' : Phase) :
    contactWeight φ a b d z z'=contactWeight φ a b d z' z := by
  unfold contactWeight
  rw [contactPair_symm φ a b d z z',mul_comm]

theorem contactWeight_range (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (z z' : Phase) :
    0≤contactWeight φ a b d z z' ∧ contactWeight φ a b d z z'≤1 := by
  have h : 1≤(1+‖z.2‖)*(1+‖z'.2‖) := by nlinarith [norm_nonneg z.2,norm_nonneg z'.2,mul_nonneg (norm_nonneg z.2) (norm_nonneg z'.2)]
  unfold contactWeight
  split_ifs
  · exact ⟨by positivity,inv_le_one_of_one_le₀ h⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem contactWeight_measurable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b d : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) :
    Measurable (Function.uncurry (contactWeight φ a b d)) := by
  exact Measurable.ite (contactPair_open hf hφ a b d ha hb).measurableSet
    (((measurable_const.add (measurable_snd.comp measurable_fst).norm).mul
      (measurable_const.add (measurable_snd.comp measurable_snd).norm)).inv) measurable_const

set_option maxHeartbeats 600000 in
/-- Uniform first moment of the weighted encounter indicator. For each
velocity fibre the two endpoint speed weights cancel the linear length
cost of the tube, leaving only the exponential velocity density. -/
theorem contactWeight_mean {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b D c₀ : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hD : b-a≤D)
    (hD0 : 0<D) (hD1 : D≤1) (hc₀ : 0<c₀) (z : Phase) :
    (∫ z',contactWeight φ a b (c₀*D) z z' ∂markLaw f b)≤
      Cd*((c₀+2*Cd+1)*D)^3*ballVol*(∫ v : Pos,Real.exp (-cd*‖v‖)) := by
  let d := c₀*D
  let r := (c₀+2*Cd+1)*D
  let U := contactWeight φ a b d z
  let V := fun v : Pos => (1+‖z.2‖)*(1+‖v‖)
  let A := fun v : Pos => {x : Pos | contactPair φ a b d z (x,v)}
  have hr : 0<r := by unfold r;have := hf.C_pos;positivity
  have hV (v : Pos) : 0<V v := by unfold V;positivity
  have hAm (v : Pos) : MeasurableSet (A v) := by
    have hcont : Continuous (fun x : Pos => (z,(x,v))) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    exact ((contactPair_open hf hφ a b d ha hb).preimage hcont).measurableSet
  have hpair : Measurable (fun w : Phase => (z,w)) := measurable_const.prodMk measurable_id
  have hUm : Measurable U := Measurable.comp (g := Function.uncurry (contactWeight φ a b d))
    (f := fun w : Phase => (z,w)) (contactWeight_measurable hf hφ a b d ha hb) hpair
  have hb' := stop_padded hf ⟨ha.1.trans hb.1,hb.2⟩
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b hb').1
  have hInt : Integrable U (markLaw f b) :=
    Integrable.mono' (integrable_const (1:ℝ)) hUm.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (contactWeight_range φ a b d z w).1];exact (contactWeight_range φ a b d z w).2)
  have hm : Measurable (fun w : Phase => ENNReal.ofReal (f b w)) := (density_continuous hf hb').measurable.ennreal_ofReal
  have hUnn : ∀ w,0≤U w := fun w => (contactWeight_range φ a b d z w).1
  have hIeq := ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hUnn)
  have hpoint (v : Pos) (x : Pos) :
      ENNReal.ofReal (f b (x,v))*ENNReal.ofReal (U (x,v)) ≤
      (A v).indicator (fun _ => ENNReal.ofReal (Cd*Real.exp (-cd*‖v‖)/(V v))) x := by
    by_cases hx : x∈A v
    · rw [Set.indicator_of_mem hx]
      have hu : U (x,v) = (V v)⁻¹ := by
        unfold U contactWeight V
        exact if_pos hx
      rw [hu,← ENNReal.ofReal_mul (hf.positive b hb' (x,v)).le]
      apply ENNReal.ofReal_le_ofReal
      have h := dens_val_bound hf hb' (x,v)
      have hexp : Real.exp (-cd*(‖x‖+‖v‖))≤Real.exp (-cd*‖v‖) :=
        Real.exp_le_exp.mpr (by nlinarith [hf.c_pos,norm_nonneg x])
      have h' := h.trans (mul_le_mul_of_nonneg_left hexp hf.C_pos.le)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr (hV v).le)
    · have hu : U (x,v)=0 := by unfold U contactWeight;exact if_neg hx
      rw [hu,ENNReal.ofReal_zero,mul_zero,Set.indicator_of_notMem hx]
  have hfibre (v : Pos) : (∫⁻ x : Pos,ENNReal.ofReal (f b (x,v))*ENNReal.ofReal (U (x,v)))≤
      ENNReal.ofReal (Cd*r^3*ballVol)*ENNReal.ofReal (Real.exp (-cd*‖v‖)) := by
    refine (lintegral_mono (hpoint v)).trans ?_
    rw [lintegral_indicator (hAm v),lintegral_const,Measure.restrict_apply_univ]
    have hv := contact_spatial_fibre hf hφ a b D c₀ ha hb hD hD0 hD1 hc₀ z v
    refine le_trans (b:=ENNReal.ofReal (Cd*Real.exp (-cd*‖v‖)/V v)*ENNReal.ofReal (r^3*ballVol*V v)) ?_ ?_
    · gcongr
    · refine le_of_eq ?_
      rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg hf.C_pos.le (Real.exp_pos _).le) (hV v).le),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hf.C_pos.le (pow_nonneg hr.le 3)) ballVol_nonneg)]
      congr 1
      field_simp [(hV v).ne'] <;> ring
  have htot : ENNReal.ofReal (∫ w,U w ∂markLaw f b) ≤
      ENNReal.ofReal (Cd*r^3*ballVol*(∫ v : Pos,Real.exp (-cd*‖v‖))) := by
    rw [hIeq,markLaw,CoulombCutoff.initialMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hm hUm.ennreal_ofReal,
      show (volume : Measure Phase) = (volume : Measure Pos).prod volume by rfl,
      lintegral_prod_symm' _ (hm.mul hUm.ennreal_ofReal)]
    refine (lintegral_mono hfibre).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (by simpa only [neg_mul] using
        (CoulombCutoff.integrable_exp_neg_const_mul_norm hf.c_pos : Integrable (fun v : Pos=>Real.exp (-(cd*‖v‖))) volume))
        (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hf.C_pos.le (pow_nonneg hr.le _)) ballVol_nonneg)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg hf.C_pos.le (pow_nonneg hr.le _)) ballVol_nonneg) (integral_nonneg fun _ => (Real.exp_pos _).le))).1 htot

end RepulsiveChaos.RestartRest
