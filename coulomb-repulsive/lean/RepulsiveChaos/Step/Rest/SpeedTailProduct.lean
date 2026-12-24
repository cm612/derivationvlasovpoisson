module
public import RepulsiveChaos.Step.Rest.LargeComponents
public import RepulsiveChaos.Step.Shapes.Union

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Sum of the velocities exceeding the logarithmic threshold, rather
than merely counting those velocities. -/
noncomputable def speedTail {N : ℕ} (R : ℝ) (Z : Config N) : ℝ :=
  ∑ i : Fin N, if R<‖(Z i).2‖ then ‖(Z i).2‖ else 0

theorem speedTail_measurable {N : ℕ} (R : ℝ) :
    Measurable (speedTail (N:=N) R) :=
  Finset.measurable_sum _ fun i _ =>
    let hm := (measurable_snd.comp (measurable_pi_apply i)).norm
    Measurable.ite (measurableSet_lt measurable_const hm) hm measurable_const

/-- The truncated exponential factor costs only O(1/N) per mark. -/
theorem speed_tail_moment {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) (t : ℝ) (ht : t∈Icc 0 T) (R : ℝ) :
    let K := Cd*((∫ x : Pos, Real.exp (-cd*‖x‖))*
        ∫ v : Pos, Real.exp (-(cd/2)*‖v‖))
    let w := fun z : Phase => Real.exp (cd/4*(if R<‖z.2‖ then ‖z.2‖ else 0))
    Integrable w (oneLaw f t) ∧
      (∫ z, w z ∂oneLaw f t) ≤ 1+K*Real.exp (-(cd/4)*R) := by
  intro K w
  let ψ := fun z : Phase => cd/4*(if R<‖z.2‖ then ‖z.2‖ else 0)
  let ψ' := fun z : Phase => cd/2*‖z.2‖
  have hcd := hf.c_pos
  have htP := stop_padded hf ht
  have hm := (density_continuous hf htP).measurable
  have hnn := fun z => (hf.positive t htP z).le
  have hψm : Measurable ψ := measurable_const.mul
    (Measurable.ite (measurableSet_lt measurable_const measurable_snd.norm) measurable_snd.norm measurable_const)
  have hψm' : Measurable ψ' := measurable_const.mul measurable_snd.norm
  have hψ (z : Phase) : ψ z≤0+cd/2*‖z.2‖ := by
    unfold ψ; split_ifs <;> nlinarith [norm_nonneg z.2]
  have hψ' (z : Phase) : ψ' z≤0+cd/2*‖z.2‖ := by simp [ψ']
  have hw : Integrable w (oneLaw f t) := oneLaw_integrable hm hnn (by simpa only [mul_comm] using weight_integrable hf htP hψm hψ)
  have hw' : Integrable (fun z => Real.exp (ψ' z)) (oneLaw f t) :=
    oneLaw_integrable hm hnn (by simpa only [mul_comm] using weight_integrable hf htP hψm' hψ')
  haveI := oneLaw_finite hf htP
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
  have hM := weight_moment hf htP hψm' hψ'
  have hM' : (∫ z,Real.exp (ψ' z) ∂oneLaw f t)≤K := by
    rw [oneLaw_integral hm hnn]
    simpa [K,mul_comm] using hM
  have hμ : (∫ _z : Phase, (1:ℝ) ∂oneLaw f t)=1 := by
    have hprob := (markLaw_facts hf t htP).1
    change IsProbabilityMeasure (oneLaw f t) at hprob
    letI := hprob
    simp
  calc
    _ ≤ ∫ z, 1+Real.exp (-(cd/4)*R)*Real.exp (ψ' z) ∂oneLaw f t :=
      integral_mono hw ((integrable_const _).add (hw'.const_mul _)) hpt
    _ = 1+Real.exp (-(cd/4)*R)*(∫ z,Real.exp (ψ' z) ∂oneLaw f t) := by
      rw [integral_add (integrable_const _) (hw'.const_mul _),integral_const_mul,hμ]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hM' (Real.exp_pos (-(cd/4)*R)).le]

/-- Product speed-tail test at a deterministic reference time. -/
theorem speed_tail_product (δ T pad Cd cd conf : ℝ) (hδ : 0<δ) (hδ' : δ≤1/100)
    (hCd : 0<Cd) (hcd : 0<cd) (hconf : 0<conf) :
    ∃ C₃ C : ℝ, 1≤C₃ ∧ 0<C ∧ ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f →
      ∀ N : ℕ, 2≤N → ∀ t∈Icc 0 T,
      productLaw f t N {Z | C*likelihoodScale δ N < speedTail (C₃*logScale N) Z} ≤
        ENNReal.ofReal (Real.exp (-conf*likelihoodScale δ N)) := by
  let K := Cd*((∫ x : Pos, Real.exp (-cd*‖x‖))*
        ∫ v : Pos, Real.exp (-(cd/2)*‖v‖))
  have hK : 0≤K := by
    unfold K
    exact mul_nonneg hCd.le (mul_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
      (integral_nonneg fun _ => (Real.exp_pos _).le))
  let C₃ := max 1 (8/cd)
  let C := 4/cd*(conf+K+1)
  refine ⟨C₃,C,le_max_left _ _,by dsimp [C]; positivity,?_⟩
  intro f hf N hN t ht
  let p := likelihoodScale δ N
  let R := C₃*logScale N
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤p := Real.one_le_rpow hN1 (by linarith)
  have hL : 0≤logScale N := by unfold logScale; exact Real.log_nonneg (by linarith)
  have hCe : 8/cd≤C₃ := le_max_right _ _
  have htail : Real.exp (-(cd/4)*R) ≤ (2*(N:ℝ))⁻¹ := by
    have he : -(cd/4)*R≤ -Real.log (2*(N:ℝ)) := by
      have hh : 8≤C₃*cd := (div_le_iff₀ hcd).mp hCe
      unfold R logScale at *
      nlinarith [mul_nonneg (show 0≤C₃*cd-8 by linarith) hL]
    exact (Real.exp_le_exp.mpr he).trans_eq (by rw [Real.exp_neg,Real.exp_log (by positivity)])
  let w := fun z : Phase => Real.exp (cd/4*(if R<‖z.2‖ then ‖z.2‖ else 0))
  let P := fun Z : Config N => ∏ i : Fin N, w (Z i)
  have hmoment := speed_tail_moment hf t ht R
  have hw : Integrable w (oneLaw f t) := hmoment.1
  have hI : (∫ z,w z ∂oneLaw f t)≤1+K*Real.exp (-(cd/4)*R) := hmoment.2
  haveI := oneLaw_finite hf (stop_padded hf ht)
  haveI : IsFiniteMeasure (productLaw f t N) := by
    change IsFiniteMeasure (Measure.pi fun _ : Fin N => oneLaw f t)
    infer_instance
  have hInt : Integrable P (productLaw f t N) := by
    change Integrable P (Measure.pi fun _ : Fin N => oneLaw f t)
    exact Integrable.fintype_prod (fun _ => hw)
  have hP (Z : Config N) : P Z=Real.exp (cd/4*speedTail R Z) := by
    unfold P w speedTail
    rw [Finset.mul_sum,Real.exp_sum]
  have hPI : (∫ Z,P Z ∂productLaw f t N)≤Real.exp K := by
    change (∫ Z,P Z ∂Measure.pi (fun _ : Fin N => oneLaw f t))≤_
    unfold P
    rw [integral_fintype_prod_eq_prod (fun _ z => w z),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    refine (pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hI N).trans ?_
    have h0 : 0≤K*Real.exp (-(cd/4)*R) := by positivity
    have hpow : (1+K*Real.exp (-(cd/4)*R))^N≤(Real.exp (K*Real.exp (-(cd/4)*R)))^N :=
      pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (K*Real.exp (-(cd/4)*R))) N
    refine hpow.trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (N:ℝ)*Real.exp (-(cd/4)*R)≤1 := by
      refine (mul_le_mul_of_nonneg_left htail hNp.le).trans ?_
      field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hle hK]
  let θ := cd/4*(C*p)
  have hsub : {Z : Config N | C*p<speedTail R Z} ⊆ {Z | Real.exp θ≤P Z} := by
    intro Z hZ
    rw [mem_setOf_eq,hP]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (le_of_lt hZ) (by positivity)
  have hθ : θ=(conf+K+1)*p := by unfold θ C; field_simp
  calc
    _ ≤ productLaw f t N {Z | Real.exp θ≤P Z} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-θ)*∫ Z,P Z ∂productLaw f t N) :=
      markov_exp_event _ _ (fun Z => by rw [hP]; positivity) hInt θ
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left hPI (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,hθ]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hK (sub_nonneg.mpr hp)]

end RepulsiveChaos.StepRest
