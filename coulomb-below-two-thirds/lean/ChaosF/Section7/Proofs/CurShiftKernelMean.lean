module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurShiftLocalKernels
public import ChaosF.Section7.Proofs.CurShiftKernelTransport

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Scalar kernels for the four ordered-triple tests. The dummy third
label in the constant displacement term is normalized by N-2. -/
noncomputable def curShiftKernel (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (r : ℝ) (kind : Fin 4) (x y : Phase×Pos) : ℝ :=
  if kind=0 then charge N/r^2/((N:ℝ)-2)
  else if kind=1 then charge N/r^2*L.I.Bker F.E false (rCur L) x.1 y.1
  else if kind=2 then charge N/r^2*curNearMark F L χ (curPhysicalMark N x) (curPhysicalMark N y)
  else if 1≤gz 2 N*curMultRow F N L.I.a (curPhysicalMark N x) (curPhysicalMark N y) then charge N/r else 0

set_option maxHeartbeats 800000 in
/-- Exact conditional mean bounds for all four kernels, using the
subcritical inverse-cube mass and the sharp geometric multiplier
witness probability. -/
theorem cur_shift_kernel_mean {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hI : L.InnerL)
    (hN : 3≤N) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N)
    (hrCur : 0<rCur L) (hr1 : rCur L≤1) (hεr : F.E.ε N≤rCur L/16) (hRr : scRf N≤rCur L/16)
    (hpad : scTau N≤pad/2) (hsmall : Cf*scTau N^2≤1/16)
    (hRτ : scRf N≤scTau N) (hGτ : 64*scRf N*GG N≤scTau N)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N L.I.a z)) (hD : ∀ z,0<F.hatDens N L.I.a z)
    (Dh : ℝ) (hDh : 0≤Dh) (hμ : F.hatLaw N L.I.a≤ENNReal.ofReal Dh • markLaw F.E.f L.I.a)
    (r : ℝ) (hr : 0<r) (kind : Fin 4) :
    let Mc := |Cf| * (∫ v : Pos,Real.exp (-(cf*‖v‖)))*(4*Real.pi/3+16*Real.pi)+1
    let Mn := (max 0 (Bs 0)+4)*RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)
    let Mm := (Real.logb 2 (scTau N/scRf N)+2)*(216*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*512^4)
    let M := if kind=0 then charge N/r^2/((N:ℝ)-2)
      else if kind=1 then charge N/r^2*(Dh*Mc*charge N*(rCur L)^(-(1/4:ℝ)))
      else if kind=2 then charge N/r^2*(charge N*L.I.h*Mn*rCur L)
      else charge N/r*(Mm*(scTau N*scRf N^2*GG N^4))
    let K := curShiftKernel F L χ r kind
    Measurable (Function.uncurry K) ∧ (∀ x y,0≤K x y) ∧ 0≤M ∧
      ∀ z,∫⁻ z',ENNReal.ofReal (K z z') ∂curJointMarkLaw F N L.I.a≤ENNReal.ofReal M := by
  classical
  intro Mc Mn Mm M K
  let s := L.I.a
  let μ := curJointMarkLaw F N s
  letI := hhat
  letI := cur_joint_mark_prob s P hP Bs T pad Cf cf hF hhat hprob
  have hha := cur_joint_mark_hat s P hP Bs T pad Cf cf hF hhat hprob
  have hphys : μ.map (curPhysicalMark N)=markLaw F.E.f s := cur_joint_mark_shift s P hP Bs T pad Cf cf hF hD hhat
  have hP' : F.P.Ok := by rw [hF.prof]; exact hP
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn' : 0<(N:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2<N by omega))
  have hq : 0≤charge N := by unfold charge; positivity
  have hh : 0<L.I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hGG : 0<GG N := by unfold GG gg gz charge; positivity
  have hwin : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,hL.order,hF.env.data.pad_pos]⟩
  haveI : IsProbabilityMeasure (markLaw F.E.f s) := (dns_markLaw_facts hF.env.data.toDensData s hwin).1
  have hMc : 0≤Mc := by unfold Mc; positivity [integral_nonneg (μ:=volume) (fun v : Pos=>(Real.exp_pos (-(cf*‖v‖))).le)]
  have hMn : 0≤Mn := by unfold Mn; positivity [RepulsiveChaos.rhoBound_nonneg (cd:=cf) hF.env.data.C_pos.le,show 0≤RepulsiveChaos.ballVol by exact measureReal_nonneg]
  have hMm : 0≤Mm := by
    have H : 0≤Real.logb 2 (scTau N/scRf N) := (Real.logb_nonneg (by norm_num) ((one_le_div hR).mpr hRτ))
    unfold Mm
    positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
  fin_cases kind
  · have he : K=fun _ _=>charge N/r^2/((N:ℝ)-2) := rfl
    have hm : M=charge N/r^2/((N:ℝ)-2) := rfl
    rw [he,hm]
    refine ⟨measurable_const,fun _ _=>by positivity,by positivity,?_⟩
    intro z; simp
  · obtain ⟨hKm,_,hKb,hKm'⟩ := cur_shift_cube_average L P Bs T pad Cf cf Λ hF hL hh (rCur L) hrCur hr1 _ Dh hDh hμ
    have he : K=fun x y=>charge N/r^2*L.I.Bker F.E false (rCur L) x.1 y.1 := by unfold K curShiftKernel; norm_num [s]
    have hm : M=charge N/r^2*(Dh*Mc*charge N*(rCur L)^(-(1/4:ℝ))) := by unfold M; norm_num
    rw [he,hm]
    have hq' : 0≤charge N/r^2 := by positivity
    have hM' : 0≤Dh*Mc*charge N*(rCur L)^(-(1/4:ℝ)) := by positivity
    exact cur_shift_transport_kernel μ (F.hatLaw N s) Prod.fst measurable_fst hha
      (L.I.Bker F.E false (rCur L)) hKm (charge N/rCur L^3) _ _ hM' hq' hKb hKm'
  · obtain ⟨hKm,_,hKb,hKm'⟩ := cur_near_imp_average L P Bs T pad Cf cf Λ hF hL hI χ hχ hε hrCur hεr hRr
      (markLaw F.E.f s) 1 zero_le_one (by rw [ENNReal.ofReal_one,one_smul])
    have he : K=fun x y=>charge N/r^2*curNearMark F L χ (curPhysicalMark N x) (curPhysicalMark N y) := by unfold K curShiftKernel; norm_num [s]
    have hm : M=charge N/r^2*(charge N*L.I.h*Mn*rCur L) := by unfold M; norm_num
    rw [he,hm]
    have hq' : 0≤charge N/r^2 := by positivity
    have hM' : 0≤charge N*L.I.h*Mn*rCur L := by positivity
    refine cur_shift_transport_kernel μ (markLaw F.E.f s) (curPhysicalMark N) (cur_physical_mark_meas N) hphys
      (curNearMark F L χ) hKm _ _ _ hM' hq' hKb ?_
    intro z
    refine (hKm' z).trans_eq ?_
    unfold Mn
    ring
  · have he : K=fun x y=>if 1≤gz 2 N*curMultRow F N s (curPhysicalMark N x) (curPhysicalMark N y) then charge N/r else 0 := by unfold K curShiftKernel; norm_num [s]
    have hm : M=charge N/r*(Mm*(scTau N*scRf N^2*GG N^4)) := by unfold M; norm_num
    rw [he,hm]
    let A := {p : Phase×Phase | 1≤gz 2 N*curMultRow F N s p.1 p.2}
    have hAm : MeasurableSet A := measurableSet_le measurable_const (measurable_const.mul (cur_mult_row_meas s P Bs T pad Cf cf hF hP'))
    have hq' : 0≤charge N/r := by positivity
    refine cur_shift_transport_indicator μ (markLaw F.E.f s) (curPhysicalMark N) (cur_physical_mark_meas N) hphys
      (fun z y=>1≤gz 2 N*curMultRow F N s z y) hAm _ _ hq' (by positivity) ?_
    intro z
    have H := cur_mult_row_bad_mass s P Bs T pad Cf cf hF hP' hpad hsmall hRτ hGτ (markLaw F.E.f s) 1 zero_le_one
      (by rw [ENNReal.ofReal_one,one_smul]) z
    refine H.trans_eq ?_
    congr 1
    unfold Mm
    ring

end ChaosF.Proofs
