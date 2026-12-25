module
public import ChaosF.Level0.Proofs.RowSum
public import ChaosF.Section4.Proofs.SpeedTail

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ProbabilityTheory Classical
open scoped ENNReal

/-- Exponential spatial moment from the density decay (with no
velocity/position exchange of the PDE). -/
theorem light_position_moment (T pad Cf cf : ℝ) (hCf : 0 < Cf) (hcf : 0 < cf) :
    ∃ K : ℝ,0 ≤ K ∧ ∀ f : ℝ→Phase→ℝ,ChaosData T pad Cf cf f→∀ t∈Icc 0 T,
      Integrable (fun z : Phase=>Real.exp (cf/2*‖z.1‖)) (RepulsiveChaos.markLaw f t) ∧
      (∫ z,Real.exp (cf/2*‖z.1‖) ∂(RepulsiveChaos.markLaw f t)) ≤ K := by
  let K := Cf*((∫ x : Pos,Real.exp (-(cf/2)*‖x‖))*∫ v : Pos,Real.exp (-cf*‖v‖))
  have hK : 0 ≤ K := mul_nonneg hCf.le (mul_nonneg (integral_nonneg fun _=>Real.exp_nonneg _) (integral_nonneg fun _=>Real.exp_nonneg _))
  refine ⟨K,hK,?_⟩
  intro f hf t ht
  have htW := RepulsiveChaos.stop_padded hf.toRepulsive ht
  have hcont := (RepulsiveChaos.density_continuous hf.toRepulsive htW).measurable
  have hnn := fun z=>(hf.positive t htW z).le
  have hbd : Integrable (fun z : Phase=>Cf*(Real.exp (-(cf/2)*‖z.1‖)*Real.exp (-cf*‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact ((RepulsiveChaos.expNorm_integrable (half_pos hcf)).mul_prod (RepulsiveChaos.expNorm_integrable hcf)).const_mul _
  have hpt (z : Phase) : Real.exp (cf/2*‖z.1‖)*f t z ≤ Cf*(Real.exp (-(cf/2)*‖z.1‖)*Real.exp (-cf*‖z.2‖)) := by
    have he := hf.density_derivatives t htW z 0 (by omega)
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hnn z)] at he
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,←Real.exp_add,←Real.exp_add]
    congr 2; ring
  have hInt : Integrable (fun z=>Real.exp (cf/2*‖z.1‖)*f t z) := Integrable.mono' hbd
    ((Real.measurable_exp.comp (measurable_const.mul measurable_fst.norm)).mul hcont).aestronglyMeasurable
    (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hnn z))]; exact hpt z)
  refine ⟨RepulsiveChaos.oneLaw_integrable hcont hnn (by simpa only [mul_comm] using hInt),?_⟩
  change ∫ z,Real.exp (cf/2*‖z.1‖) ∂RepulsiveChaos.oneLaw f t ≤ K
  rw [RepulsiveChaos.oneLaw_integral hcont hnn]
  simp_rw [mul_comm (f t _)]
  calc
    _ ≤ ∫ z : Phase,Cf*(Real.exp (-(cf/2)*‖z.1‖)*Real.exp (-cf*‖z.2‖)) := integral_mono hInt hbd hpt
    _ = _ := by
      rw [integral_const_mul]
      unfold K
      congr 1
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (fun x : Pos=>Real.exp (-(cf/2)*‖x‖)) (fun v : Pos=>Real.exp (-cf*‖v‖))

/-- A product-law count of terminal marks outside the logarithmic
position box. -/
theorem light_position_event (T pad Cf cf a : ℝ) (hCf : 0 < Cf) (hcf : 0 < cf) (ha : 0 < a) :
    ∃ C : ℝ,0 < C ∧ ∃ N₀ : ℕ,∀ f : ℝ→Phase→ℝ,ChaosData T pad Cf cf f→∀ N ≥ N₀,2 ≤ N→∀ t∈Icc 0 T,
      ∃ G : Set (Config N),SampleGood a 1 (productLaw f t N) G ∧ ∀ w∈G,
        ((univ.filter (fun i=>logScale N^2 < ‖(w i).1‖)).card:ℝ) ≤ C*likelihoodScale N := by
  obtain ⟨K,hK,hMom⟩ := light_position_moment T pad Cf cf hCf hcf
  let C := a+Real.exp 2*(K+1)+1
  have hC : 0 < C := by positivity
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (Real.exp (max 1 (2/cf)))
  refine ⟨C,hC,N₀,?_⟩
  intro f hf N hN h2 t ht
  let L := logScale N
  let p := likelihoodScale N
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp : 1 ≤ p := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hL : max 1 (2/cf) ≤ L := by
    have hn' : (N₀:ℝ) ≤ N := by exact_mod_cast hN
    unfold L logScale RepulsiveChaos.logScale
    exact (Real.le_log_iff_exp_le (by positivity)).2 (hN₀.trans (hn'.trans (by linarith)))
  let μ := RepulsiveChaos.markLaw f t
  haveI : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hf.toRepulsive t (RepulsiveChaos.stop_padded hf.toRepulsive ht)).1
  let V := fun z : Phase=>if L^2 < ‖z.1‖ then (1:ℝ) else 0
  have hVm : Measurable V := measurable_const.piecewise (measurableSet_lt measurable_const measurable_fst.norm) measurable_const
  have hVb (z : Phase) : 0 ≤ V z ∧ V z ≤ 1 := by unfold V; split <;> norm_num
  have hMean : (∫ z,V z ∂μ) ≤ K*Real.exp (-(cf/2)*L^2) := by
    obtain ⟨hI,hMoment⟩ := hMom f hf t ht
    have hdom (z : Phase) : V z ≤ Real.exp (-(cf/2)*L^2)*Real.exp (cf/2*‖z.1‖) := by
      unfold V
      rw [←Real.exp_add]
      split
      · rw [←Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      · positivity
    calc
      _ ≤ ∫ z,Real.exp (-(cf/2)*L^2)*Real.exp (cf/2*‖z.1‖) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun z=>(hVb z).1) (hI.const_mul _) (ae_of_all _ hdom)
      _ ≤ _ := by rw [integral_const_mul,mul_comm K]; exact mul_le_mul_of_nonneg_left hMoment (Real.exp_pos _).le
  have hprob : (N:ℝ)*∫ z,V z ∂μ ≤ K := by
    have he : cf/2*L^2 ≥ L := by
      have h1 := (div_le_iff₀ hcf).1 ((le_max_right _ _).trans hL)
      nlinarith [mul_nonneg (show 0 ≤ cf*L-2 by linarith) (show 0 ≤ L by linarith [(le_max_left _ _).trans hL])]
    have he' : Real.exp (-(cf/2)*L^2) ≤ (2*(N:ℝ))⁻¹ := (Real.exp_le_exp.mpr (show -(cf/2)*L^2 ≤ -L by linarith)).trans_eq
      (by unfold L logScale RepulsiveChaos.logScale; rw [Real.exp_neg,Real.exp_log (by positivity)])
    calc
      _ ≤ (N:ℝ)*(K*(2*(N:ℝ))⁻¹) := mul_le_mul_of_nonneg_left (hMean.trans (mul_le_mul_of_nonneg_left he' hK)) hn.le
      _ ≤ K := by field_simp; linarith
  let P := Measure.pi fun _ : Fin N=>μ
  let X := fun i (w : Config N)=>V (w i)
  have hX : ∀ i,Measurable (X i) := fun i=>hVm.comp (measurable_pi_apply i)
  have hXi : iIndepFun X P := iIndepFun_pi (fun _=>hVm.aemeasurable)
  have hExp : ∑ i,∫ w,X i w ∂P ≤ K := by
    have he (i : Fin N) : ∫ w,X i w ∂P=∫ z,V z ∂μ := by
      change (∫ w,V (w i) ∂(Measure.pi fun _ : Fin N=>μ))=_
      rw [←MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable (hVm.aestronglyMeasurable),Measure.pi_map_eval]
      simp
    simp_rw [he]
    simpa using hprob
  have ht' : Real.exp 1*K ≤ C*p := by
    have he := Real.exp_le_exp.mpr (show (1:ℝ) ≤ 2 by norm_num)
    unfold C
    nlinarith [mul_le_mul_of_nonneg_right he hK,mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ a+Real.exp 2*(K+1)+1 by positivity)]
  let G := {w : Config N | ∑ i,X i w < C*p}
  have hGm : MeasurableSet G := measurableSet_lt (Finset.measurable_sum _ fun i _=>hX i) measurable_const
  have hGp := row_sum_tail_proof P X hX (fun i w=>hVb _) hXi hExp ht'
  have hratio : Real.exp 1*K/(C*p) ≤ Real.exp (-1) := by
    rw [div_le_iff₀ (by positivity : 0 < C*p),Real.exp_neg]
    have he : Real.exp 2*K ≤ C*p := by
      unfold C
      nlinarith [mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ a+Real.exp 2*(K+1)+1 by positivity)]
    have hE : Real.exp 2=(Real.exp 1)^2 := by rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]; ring
    rw [hE] at he
    rw [inv_mul_eq_div,le_div_iff₀ (Real.exp_pos 1)]
    nlinarith only [he]
  have hG : SampleGood a 1 (productLaw f t N) G := by
    refine ⟨hGm,?_⟩
    change P Gᶜ ≤ _
    rw [one_mul]
    have hG' : Gᶜ={w : Config N | C*p ≤ ∑ i,X i w} := by ext w; simp [G,not_lt]
    rw [hG']
    refine hGp.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ (Real.exp (-1))^(C*p) := Real.rpow_le_rpow (by positivity) hratio (by positivity)
      _ = Real.exp (-(C*p)) := by rw [←Real.exp_mul]; congr 1; ring
      _ ≤ Real.exp (-a*p) := Real.exp_le_exp.mpr (by unfold C; nlinarith [mul_nonneg (show 0 ≤ Real.exp 2*(K+1) by positivity) (show 0 ≤ p by linarith)])
  refine ⟨G,hG,?_⟩
  intro w hw
  have hCard : ((univ.filter fun i=>L^2 < ‖(w i).1‖).card:ℝ)=∑ i,X i w := by
    unfold X V
    rw [←sum_filter]
    simp
  exact hCard.trans_le hw.le

end ChaosF.Proofs
