module

public import RieszChaos.ProofsB.Cut.SymMidMomentsL2
public import RieszChaos.ProofsB.M3.MarkHyp
public import RieszChaos.ProofsB.Mid.MidRetainedTActual
public import RieszChaos.ProofsB.Mid.MidScalarDerivativeCenter

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 CoulombCutoff Set Filter MeasureTheory
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem cut_sym_primitive_grad_bound {p E : Phase → Phase → ℝ} {A : ℝ}
    (H : mthree_primitive_jets p E A) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i j, |p i j| ≤ B) ∧
      ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2‖ ≤ B := by
  obtain ⟨_,⟨B,hB,Hb⟩,Hd⟩ := H
  refine ⟨B,hB,fun i j => (Hb i j).1,?_⟩
  intro i j
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ (Pos × Pos) := Prod.continuousSMul
  let A : Pos →L[ℝ] Pos × Pos := ContinuousLinearMap.inl ℝ Pos Pos
  have hA : ‖A‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
    simp [A, Prod.norm_def]
  have hL : HasFDerivAt (fun v : Pos => (v,j.2)) A i.2 :=
    (hasFDerivAt_id i.2).prodMk (hasFDerivAt_const j.2 i.2)
  let P (q : Pos × Pos) := p (i.1,q.1) (j.1,q.2)
  have hD : DifferentiableAt ℝ P (i.2,j.2) := (Hd i.1 j.1).1.differentiable (by norm_num) _
  have hF : fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2 = (fderiv ℝ P (i.2,j.2)).comp A := by
    have HH := (hD.hasFDerivAt.comp i.2 hL).fderiv
    change fderiv ℝ (fun v : Pos => p (i.1,v) (j.1,j.2)) i.2 = _ at HH
    exact HH
  have hb := (Hd i.1 j.1).2 i.2 j.2 0 (by omega)
  rw [zero_add, norm_iteratedFDeriv_one, pow_zero,one_mul] at hb
  rw [hF]
  calc
    _ ≤ ‖fderiv ℝ P (i.2,j.2)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ P (i.2,j.2)‖ := mul_le_of_le_one_right (norm_nonneg _) hA
    _ ≤ B := hb.trans (Hb i j).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 530000 in
private theorem cut_sym_primitive_grad_center (μ : Measure Phase) [IsFiniteMeasure μ]
    (p : Phase → Phase → ℝ) {B : ℝ}
    (hp : ∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j))
    (hPm : Measurable (Function.uncurry p))
    (hgM : Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => p (q.1.1,v) q.2) q.1.2))
    (hpb : ∀ i j, |p i j| ≤ B)
    (hgb : ∀ i j : Phase, ‖fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2‖ ≤ B)
    (hcent : ∀ i, (∫ j,p i j ∂μ) = 0) (i : Phase) :
    (∫ j,fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2 ∂μ) = 0 := by
  exact mid_scalar_derivative_center (fun v j => p (i.1,v) j)
    (fun v => hPm.comp (measurable_const.prodMk measurable_id))
    (fun v j => by rw [Real.norm_eq_abs]; exact hpb (i.1,v) j)
    (fun v j => hp i.1 j v)
    (fun v => hgM.comp ((measurable_const (a := (i.1,v))).prodMk measurable_id))
    (fun v j => hgb (i.1,v) j) (fun v => hcent (i.1,v)) i.2



set_option maxHeartbeats 760000 in
theorem cut_sym_W_fixed {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C C₂ : ℝ,0≤C ∧ 0≤C₂ ∧
    ∀ s∈Icc 0 T,∀ c B ν : ℝ,0<c→c≤B→B≤1→0<ν→ν≤1→∀ N : ℕ,1≤N→
    ∀ p : Phase→Phase→ℝ,∀ Ep : Phase→Phase→ℝ,∀ L : ℝ,
    mthree_primitive_jets p Ep L → IsSeparatelyCentred (vlasovMeasure f s) p →
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let R := centredKernel α f χ B c ν Φ s s
    let μ := vlasovMeasure f s
    Measurable (Function.uncurry g) →
    ∀ P G : ℝ,0≤P→0≤G→(∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)→
      rowNorm μ p≤ENNReal.ofReal P →
    ∫ Z : Config N,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (Z i) (Z j) (R (Z i) (Z k))))^2
      ∂(Measure.pi fun _ : Fin N=>μ)≤240*(C*(shellJ B c+1 : ℕ)*P+G*C₂*c^(-(1:ℝ)/2+d)/Real.sqrt (N:ℝ))^2 := by
  obtain ⟨C,hC,HC⟩ := mid_retained_transfer hα hα2 hd hdα hb hframe hχ
  obtain ⟨C₂,hC₂,H₂⟩ := mid_retained_second_row hα.1 hd hdhalf (by linarith) hb hframe hχ
  obtain ⟨M,hM,HM⟩ := mid_retained_first_row hα hb hframe hχ
  obtain ⟨K,hK,HK⟩ := mid_centered_derivative_uniform hα.1 hb hframe hχ
  refine ⟨C,Real.sqrt C₂,hC,Real.sqrt_nonneg _,?_⟩
  intro s hs c B ν hc hcB hB1 hν hν1 N hN p Ep L hjet hcp g R μ hgmeas P G hP hG hg hp
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let _ : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨P0,hP0,hpb,hgb⟩ := cut_sym_primitive_grad_bound hjet
  have hpm := hjet.1
  have hpd (x : Pos) (j : Phase) : Differentiable ℝ (fun v : Pos=>p (x,v) j) :=
    ((hjet.2.2 x j.1).1.comp (contDiff_id.prodMk (contDiff_const (c:=j.2)))).differentiable (by norm_num)
  have hp2 := cut_sym_P_row_L2_real μ p hpm hP0 hP hpb hp
  obtain ⟨hRm,hRb,hRc,_⟩ := HM s hs c B ν hc hcB hν
  have hRdm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>R (q.1.1,v) q.2) q.1.2) := by
    have H := mid_actual_centered_time_derivative_measurable hα.1 hb hframe hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
    have HH := H.comp (measurable_const.prodMk measurable_id : Measurable (fun q : Phase×Phase=>((0:ℝ),q)))
    change Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>centredKernel α f χ B c ν Φ (s+clamp01 1 0) s (q.1.1,v) q.2) q.1.2) at HH
    simpa [clamp01] using HH
  have hRd (x : Pos) (k : Phase) : Differentiable ℝ (fun v : Pos=>R (x,v) k) := by
    intro v
    have H := (mid_actual_centered_derivative hα.1 hb hframe hχ hs (u:=0) le_rfl zero_le_one hc hcB hν x v k).differentiableAt
    simpa only [add_zero] using H
  let Q := 2*c^(-α)+K*(c^(-(1+α))+ν⁻¹*c^(-α))
  have hQ : 0≤Q := by unfold Q; positivity
  have hRdb (i k : Phase) : ‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖≤Q := by
    have H := HK s hs 0 le_rfl zero_le_one c B ν hc hcB hν i.1 i.2 k
    simp only [add_zero] at H
    exact H.trans (le_add_of_nonneg_left (by positivity))
  have hProj := mid_vector_i_projection_of_rows hb hframe hs' p R hpd hRd hpm hRm hgmeas hRdm hP0 hQ
    hP (by positivity : 0≤C*(shellJ B c+1:ℕ))
    hpb
    (fun i k=>(hRb i k).trans (le_add_of_nonneg_right (by positivity)))
    hgb hRdb hp2 (HC s hs c B ν hc hcB hB1 hν hν1)
  have hR2 (i : Phase) : ∫ k,‖R i k‖^2 ∂μ≤(Real.sqrt C₂*c^(-(1:ℝ)/2+d))^2 := by
    have hR (k : Phase) : R i k=midAnnulusRaw α χ c B ν i k-midAnnulusMean α χ c B ν f s i := by
      unfold R centredKernel
      rw [mid_N2_raw_eq,mid_N2_mean_eq hα.1 hb hframe hs' hs' hχ hc hcB hν,hframe.characteristics.identity s hs',hframe.characteristics.identity s hs']
    simp_rw [hR]
    refine (H₂ s hs' c B ν hc (hcB.trans hB1) hcB hν i).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt hC₂,←Real.rpow_natCast,←Real.rpow_mul hc.le]
    congr 1
    ring
  have hgc (i : Phase) (a : Pos) : ∫ j,g i j a ∂μ=0 := by
    have H := cut_sym_primitive_grad_center μ p hpd hpm hgmeas hpb hgb hcp.1 i
    -- exact commutation with evaluation, using bounded measurable g
    have hgi : Integrable (g i) μ := (integrable_const _).mono' (hgmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hgb i))
    have hh := (ContinuousLinearMap.apply ℝ ℝ a).integral_comp_comm hgi
    change (∫ j,g i j a ∂μ)=(∫ j,g i j ∂μ) a at hh
    change (∫ j,g i j ∂μ)=0 at H
    rw [hh,H]
    rfl
  have H := mid_T_norm_of_rows hN g R hgmeas hRm hP0 (by positivity : 0≤2*c^(-α)) hG
    (by positivity : 0≤Real.sqrt C₂*c^(-(1:ℝ)/2+d)) (by positivity : 0≤C*(shellJ B c+1:ℕ)*P)
    hgb hRb hgc hRc hg hR2 hProj
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
