module
public import ChaosF.Gen.KernelBasic
public import ChaosF.Section4.Proofs.SpeedTail

/-! # GCL part (7): exponential speed tail for `DensData` (and `BaseData`) densities (copy of `speed_tail_proof`).

The moment bound of `RepulsiveChaos.StepRest.speed_tail_moment` uses only the density clauses of `RepulsiveData`
(positivity, decay `density_derivatives` of order 0, smoothness, probability); the copies below take `DensData`, so that
`gcl_speed_tail` holds for `BaseData`, with the same constants. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Filter Classical RepulsiveChaos RepulsiveChaos.StepRest
open scoped ENNReal

lemma gcl_density_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    0 < f t z ∧ f t z ≤ Cd * Real.exp (-cd * (‖z.1‖ + ‖z.2‖)) := by
  refine ⟨hf.positive t ht z, ?_⟩
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
  exact h

/-- The density is continuous in the phase variable. -/
lemma gcl_density_continuous {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h1 : ContinuousOn (fun z : Phase => f t z) univ := by
    have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ univ) :=
      hf.smooth4.continuousOn
    have hmap : ContinuousOn (fun z : Phase => (t, z)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact (hc.comp hmap (fun z _ => ⟨ht, mem_univ z⟩))
  exact continuousOn_univ.mp h1


/-- Pointwise bound on `exp ψ · f` for weights of linear growth in the velocity. -/
lemma gcl_weight_density_bound {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) (z : Phase) :
    Real.exp (ψ z) * f t z ≤
      Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) := by
  obtain ⟨_, hbd⟩ := gcl_density_bound hf ht z
  have hexp : Real.exp (ψ z) ≤ Real.exp L₀ * Real.exp (cd / 2 * ‖z.2‖) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hψ z)
  have hfpos := (gcl_density_bound hf ht z).1
  calc Real.exp (ψ z) * f t z
      ≤ (Real.exp L₀ * Real.exp (cd / 2 * ‖z.2‖)) * (Cd * Real.exp (-cd * (‖z.1‖ + ‖z.2‖))) :=
        mul_le_mul hexp hbd hfpos.le (by positivity)
    _ = Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) := by
        have key : Real.exp (-cd * (‖z.1‖ + ‖z.2‖)) * Real.exp (cd / 2 * ‖z.2‖) =
            Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← key]; ring

/-- Integrability of `exp ψ · f` for weights with linear growth in the velocity. -/
lemma gcl_weight_integrable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) :
    Integrable (fun z => Real.exp (ψ z) * f t z) := by
  have hcd : 0 < cd := hf.c_pos
  have hbd : Integrable (fun z : Phase => Cd * Real.exp L₀ *
      (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((expNorm_integrable hcd).mul_prod (expNorm_integrable (half_pos hcd))).const_mul _
  refine Integrable.mono' hbd ?_ ?_
  · have hc := gcl_density_continuous hf ht
    exact ((Real.measurable_exp.comp hψm).mul hc.measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have h0 : 0 ≤ Real.exp (ψ z) * f t z := mul_nonneg (Real.exp_pos _).le (hf.positive t ht z).le
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact gcl_weight_density_bound hf ht hψ z

/-- Moment bound: `∫ e^ψ f ≤ K` with `K` depending only on the data and `L₀`. -/
lemma gcl_weight_moment {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {L₀ : ℝ} {ψ : Phase → ℝ} (hψm : Measurable ψ) (hψ : ∀ z, ψ z ≤ L₀ + cd / 2 * ‖z.2‖) :
    ∫ z, Real.exp (ψ z) * f t z ≤
      Cd * Real.exp L₀ * ((∫ x : Pos, Real.exp (-cd * ‖x‖)) *
        ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) := by
  have hcd : 0 < cd := hf.c_pos
  have hint := gcl_weight_integrable hf ht hψm hψ
  have hbd_int : Integrable (fun z : Phase => Cd * Real.exp L₀ *
      (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((expNorm_integrable hcd).mul_prod (expNorm_integrable (half_pos hcd))).const_mul _
  calc ∫ z, Real.exp (ψ z) * f t z
      ≤ ∫ z, Cd * Real.exp L₀ * (Real.exp (-cd * ‖z.1‖) * Real.exp (-(cd / 2) * ‖z.2‖)) :=
        integral_mono hint hbd_int (fun z => gcl_weight_density_bound hf ht hψ z)
    _ = Cd * Real.exp L₀ * ((∫ x : Pos, Real.exp (-cd * ‖x‖)) *
          ∫ v : Pos, Real.exp (-(cd / 2) * ‖v‖)) := by
        rw [integral_const_mul]
        congr 1
        rw [Measure.volume_eq_prod]
        exact integral_prod_mul (fun x : Pos => Real.exp (-cd * ‖x‖))
          (fun v : Pos => Real.exp (-(cd / 2) * ‖v‖))



theorem gcl_stop_padded {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) : Icc 0 T ⊆ paddedWindow T pad :=
  fun _ ht => ⟨(neg_lt_zero.mpr hf.pad_pos).trans_le ht.1,
    ht.2.trans_lt (lt_add_of_pos_right T hf.pad_pos)⟩

lemma gcl_oneLaw_finite {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : IsFiniteMeasure (oneLaw f t) :=
  isFiniteMeasure_withDensity_ofReal (hf.probability t ht).1.2

theorem gcl_speed_moment {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad Cd cd f) (t : ℝ) (ht : t∈Icc 0 T) (R : ℝ) :
    let K := Cd*((∫ x : Pos, Real.exp (-cd*‖x‖))*
        ∫ v : Pos, Real.exp (-(cd/2)*‖v‖))
    let w := fun z : Phase => Real.exp (cd/4*(if R<‖z.2‖ then ‖z.2‖ else 0))
    Integrable w (oneLaw f t) ∧
      (∫ z, w z ∂oneLaw f t) ≤ 1+K*Real.exp (-(cd/4)*R) := by
  intro K w
  let ψ := fun z : Phase => cd/4*(if R<‖z.2‖ then ‖z.2‖ else 0)
  let ψ' := fun z : Phase => cd/2*‖z.2‖
  have hcd := hf.c_pos
  have htP := gcl_stop_padded hf ht
  have hm := (gcl_density_continuous hf htP).measurable
  have hnn := fun z => (hf.positive t htP z).le
  have hψm : Measurable ψ := measurable_const.mul
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd.norm) measurable_snd.norm measurable_const)
  have hψm' : Measurable ψ' := measurable_const.mul measurable_snd.norm
  have hψ (z : Phase) : ψ z≤0+cd/2*‖z.2‖ := by
    unfold ψ; split_ifs <;> nlinarith [norm_nonneg z.2]
  have hψ' (z : Phase) : ψ' z≤0+cd/2*‖z.2‖ := by simp [ψ']
  have hw : Integrable w (oneLaw f t) := oneLaw_integrable hm hnn (by simpa only [mul_comm] using gcl_weight_integrable hf htP hψm hψ)
  have hw' : Integrable (fun z => Real.exp (ψ' z)) (oneLaw f t) :=
    oneLaw_integrable hm hnn (by simpa only [mul_comm] using gcl_weight_integrable hf htP hψm' hψ')
  haveI := gcl_oneLaw_finite hf htP
  have hpt (z : Phase) : w z≤1+Real.exp (-(cd/4)*R)*Real.exp (ψ' z) := by
    unfold w
    split_ifs with h
    · rw [← Real.exp_add]
      have hh : Real.exp (cd/4*‖z.2‖)≤Real.exp (-(cd/4)*R+ψ' z) := by
        apply Real.exp_le_exp.mpr
        unfold ψ'
        nlinarith
      linarith
    · simp [Real.exp_zero,(Real.exp_pos _).le,mul_nonneg]
  refine ⟨hw,?_⟩
  have hM := gcl_weight_moment hf htP hψm' hψ'
  have hM' : (∫ z,Real.exp (ψ' z) ∂oneLaw f t)≤K := by
    rw [oneLaw_integral hm hnn]
    simpa [K,mul_comm] using hM
  have hμ : (∫ _z : Phase, (1:ℝ) ∂oneLaw f t)=1 := by
    have hprob : IsProbabilityMeasure (oneLaw f t) := gen_markLaw_prob hf htP
    letI := hprob
    simp
  calc
    _ ≤ ∫ z, 1+Real.exp (-(cd/4)*R)*Real.exp (ψ' z) ∂oneLaw f t :=
      integral_mono hw ((integrable_const _).add (hw'.const_mul _)) hpt
    _ = 1+Real.exp (-(cd/4)*R)*(∫ z,Real.exp (ψ' z) ∂oneLaw f t) := by
      rw [integral_add (integrable_const _) (hw'.const_mul _),integral_const_mul,hμ]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM' (Real.exp_pos (-(cd/4)*R)).le]



set_option backward.isDefEq.respectTransparency false in
theorem gcl_speed_tail (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        ∑ i  ∈  Finset.univ.filter (fun i => logScale N ^ 2  <  ‖(Z i).2‖), (1 + ‖(Z i).2‖)  ≤  C * likelihoodScale N := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1,one_pos,1,fun f hf => (hCf hf.C_pos).elim⟩
  by_cases hcf : 0 < cf
  swap
  · exact ⟨1,one_pos,1,fun f hf => (hcf hf.c_pos).elim⟩
  let K := Cf*((∫ x : Pos, Real.exp (-cf*‖x‖))*∫ v : Pos, Real.exp (-(cf/2)*‖v‖))
  have hK : 0 ≤ K := by unfold K; exact mul_nonneg hCf.le (mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le))
  let C := 4/cf*(a+K+1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (Real.exp (max 1 (4/cf)))
  refine ⟨2*C,by positivity,max 2 N₀,?_⟩
  intro f hf N hN hN2 t ht
  let p := likelihoodScale N
  let L := logScale N
  let R := L^2
  have hn0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : 1 ≤ p := Real.one_le_rpow hn1 (by unfold eta; norm_num)
  have hL : max 1 (4/cf) ≤ L := by
    have hn : (N₀:ℝ) ≤ N := by exact_mod_cast (show N₀ ≤ N by omega)
    have hh := hN₀.trans (hn.trans (show (N:ℝ) ≤ 2*N by linarith))
    unfold L logScale RepulsiveChaos.logScale
    exact (Real.le_log_iff_exp_le (by positivity)).mpr hh
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hR1 : 1 ≤ R := by unfold R; nlinarith
  have htail : Real.exp (-(cf/4)*R) ≤ (2*(N:ℝ))⁻¹ := by
    have hh := (div_le_iff₀ hcf).mp ((le_max_right _ _).trans hL)
    have hle : -(cf/4)*R ≤  -L := by
      unfold R
      nlinarith [mul_nonneg (show 0 ≤ cf*L-4 by linarith) (show 0 ≤ L by linarith)]
    exact (Real.exp_le_exp.mpr hle).trans_eq (by unfold L logScale RepulsiveChaos.logScale; rw [Real.exp_neg,Real.exp_log (by positivity)])
  let w := fun z : Phase => Real.exp (cf/4*(if R < ‖z.2‖ then ‖z.2‖ else 0))
  let W := fun Z : Config N => ∏ i : Fin N,w (Z i)
  have hmoment := gcl_speed_moment hf.toDensData t ht R
  have hw : Integrable w (RepulsiveChaos.oneLaw f t) := hmoment.1
  have hI : (∫ z,w z ∂RepulsiveChaos.oneLaw f t) ≤ 1+K*Real.exp (-(cf/4)*R) := hmoment.2
  haveI := gcl_oneLaw_finite hf.toDensData (gcl_stop_padded hf.toDensData ht)
  haveI : IsFiniteMeasure (productLaw f t N) := by
    change IsFiniteMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.oneLaw f t)
    infer_instance
  have hInt : Integrable W (productLaw f t N) := by
    change Integrable W (Measure.pi fun _ : Fin N => RepulsiveChaos.oneLaw f t)
    exact Integrable.fintype_prod (fun _ => hw)
  have hW (Z : Config N) : W Z = Real.exp (cf/4*RepulsiveChaos.StepRest.speedTail R Z) := by
    unfold W w RepulsiveChaos.StepRest.speedTail
    rw [Finset.mul_sum,Real.exp_sum]
  have hWI : (∫ Z,W Z ∂productLaw f t N) ≤ Real.exp K := by
    change (∫ Z,W Z ∂Measure.pi (fun _ : Fin N => RepulsiveChaos.oneLaw f t)) ≤ _
    unfold W
    rw [integral_fintype_prod_eq_prod (fun _ z => w z),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hI N).trans ?_
    have h0 : 0 ≤ K*Real.exp (-(cf/4)*R) := by positivity
    have hpow : (1+K*Real.exp (-(cf/4)*R))^N ≤ (Real.exp (K*Real.exp (-(cf/4)*R)))^N :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (K*Real.exp (-(cf/4)*R))) N
    refine hpow.trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (N:ℝ)*Real.exp (-(cf/4)*R) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left htail hn0.le).trans ?_
      field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hK]
  let θ := cf/4*(C*p)
  let G : Set (Config N) := {Z | RepulsiveChaos.StepRest.speedTail R Z ≤ C*p}
  have hsub : Gᶜ⊆{Z | Real.exp θ ≤ W Z} := by
    intro Z hZ
    change ¬RepulsiveChaos.StepRest.speedTail R Z ≤ C*p at hZ
    rw [mem_setOf_eq,hW]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hZ)) (by positivity)
  have hθ : θ=(a+K+1)*p := by unfold θ C; field_simp
  have hprob : productLaw f t N Gᶜ  ≤  ENNReal.ofReal (Real.exp (-a*p)) := by
    calc
      _  ≤  productLaw f t N {Z | Real.exp θ ≤ W Z} := measure_mono hsub
      _  ≤  ENNReal.ofReal (Real.exp (-θ)*∫ Z,W Z ∂productLaw f t N) :=
        RepulsiveChaos.markov_exp_event _ _ (fun Z => by rw [hW]; positivity) hInt θ
      _  ≤  _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left hWI (Real.exp_pos _).le).trans ?_
        rw [←Real.exp_add,hθ]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hK (sub_nonneg.mpr hp)]
  refine ⟨G,⟨measurableSet_le (RepulsiveChaos.StepRest.speedTail_measurable R) measurable_const,by simpa [p] using hprob⟩,?_⟩
  intro Z hZ
  change RepulsiveChaos.StepRest.speedTail R Z ≤ C*p at hZ
  change (∑ i  ∈  Finset.univ.filter (fun i => R < ‖(Z i).2‖), (1+‖(Z i).2‖)) ≤ _
  calc
    _  ≤  ∑ i  ∈  Finset.univ.filter (fun i => R < ‖(Z i).2‖), (2*‖(Z i).2‖) := by
      apply Finset.sum_le_sum
      intro i hi
      linarith [(Finset.mem_filter.mp hi).2]
    _ = 2*RepulsiveChaos.StepRest.speedTail R Z := by
      rw [←Finset.mul_sum,Finset.sum_filter]
      rfl
    _  ≤  _ := by linarith
end ChaosF.Proofs
