module
public import ChaosF.Section7.Proofs.CurShiftMassDef
public import ChaosF.Section7.Proofs.CurShiftConfidenceScale
public import ChaosF.Section7.Proofs.CurScaledExponents
public import ChaosF.Section7.Proofs.CurShiftCostScales
public import ChaosF.Section7.Proofs.PthCompareCard

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
set_option backward.isDefEq.respectTransparency false

noncomputable def curShiftBudgetBase {N : ℕ} (L : Restart N) (kind : Fin 4) : ℝ :=
  if kind=0 then (N:ℝ)*L.I.h
  else if kind=1 then (N:ℝ)*L.I.h*(rCur L)^(-(1/4:ℝ))
  else if kind=2 then (N:ℝ)*L.I.h^2*rCur L
  else (N:ℝ)*L.I.h*scRho N*(ff N*GG N^4)

theorem cur_mult_logb_le {N : ℕ} (hN : 2≤N) : Real.logb 2 (scTau N/scRf N)+2≤4*logScale N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn' : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hlogN : 0≤Real.log (N:ℝ) := Real.log_nonneg hn'
  have hlog : Real.log (N:ℝ)≤logScale N := Real.log_le_log hn (by linarith)
  have hlog2 : 1/2≤Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he : Real.logb 2 (scTau N/scRf N)=401725*eta*Real.log (N:ℝ)/Real.log 2 := by
    unfold Real.logb scTau scRf powScale
    rw [Real.log_div (Real.rpow_pos_of_pos hn _).ne' (Real.rpow_pos_of_pos hn _).ne',
      Real.log_rpow hn,Real.log_rpow hn]
    push_cast
    ring
  have h1 : 1≤logScale N := st_logScale_one hN
  have H : Real.logb 2 (scTau N/scRf N)≤2*logScale N := by
    rw [he,div_le_iff₀ (by linarith : 0<Real.log 2)]
    calc
      _ ≤ 1*Real.log (N:ℝ) := mul_le_mul_of_nonneg_right (by norm_num [eta]) hlogN
      _ ≤ logScale N := by simpa using hlog
      _ ≤ 2*logScale N*Real.log 2 := by nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- The current fine conditional mass h z² cancels the fine
inverse-square price, and the four expectation terms reduce to
the manuscript scales (with the admissible r^{-1/4} cube loss). -/
theorem cur_shift_mean_scales (Bs : ℕ→ℝ) (Cf cf D Dh : ℝ) (hCf : 0<Cf) (hD : 0≤D) (hDh : 0≤Dh) :
    ∃ C : ℝ,0<C ∧ ∀ {N : ℕ},3≤N→∀ L : Restart N,
      0<L.I.h→L.I.h≤1→scRf N≤L.I.h→0<rCur L→
      ∀ (r : ℝ), 0 < r → r ≤ scRho N → ∀ (kind : Fin 4),
        curShiftMass L Bs Cf cf D Dh (logScale N^2) r kind≤C*logScale N^3*curShiftBudgetBase L kind := by
  let Mc := |Cf| * (∫ v : Pos,Real.exp (-(cf*‖v‖)))*(4*Real.pi/3+16*Real.pi)+1
  let Mn := (max 0 (Bs 0)+4)*RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)
  let Mm := 4*(216*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*512^4)
  let C0 := D*(202*(1+4*Real.pi/3)*24^3)
  let V0 := 16*Dh*coarseMassK Cf cf*49*(8+Cf)
  have hMc : 0≤Mc := by unfold Mc; positivity [integral_nonneg (μ:=volume) (fun v : Pos=>(Real.exp_pos (-(cf*‖v‖))).le)]
  have hMn : 0≤Mn := by unfold Mn; positivity [RepulsiveChaos.rhoBound_nonneg (cd:=cf) hCf.le,show 0≤RepulsiveChaos.ballVol by exact measureReal_nonneg]
  have hMm : 0≤Mm := by unfold Mm; positivity [coarseMassK_nonneg Cf cf hCf.le]
  have hC0 : 0≤C0 := by unfold C0; positivity [Real.pi_pos]
  have hV0 : 0≤V0 := by unfold V0; positivity [coarseMassK_nonneg Cf cf hCf.le]
  let C := 1+C0*V0*(3+Dh*Mc+Mn+Mm)
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro N hN L hh hh1 hR hrCur r hr hrρ kind
  have hN₂ : 2≤N := by omega
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn3 : (3:ℝ)≤N := by exact_mod_cast hN
  have hR0 : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hρ0 : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hlog1 : 1≤logScale N := st_logScale_one hN₂
  have hlog0 : 0<logScale N := zero_lt_one.trans_le hlog1
  have hlog2 : 1≤logScale N^2 := one_le_pow₀ hlog1
  have hlog23 : logScale N^2≤logScale N^3 := by nlinarith [sq_nonneg (logScale N)]
  let V := 16*Dh*coarseMassK Cf cf*((7*scRf N)^3+L.I.h*(7*scRf N)^2*(logScale N^2+Cf*L.I.h))
  have hV : V≤V0*L.I.h*scRf N^2*logScale N^2 := by
    have H : 7*scRf N+L.I.h*(logScale N^2+Cf*L.I.h)≤L.I.h*(8+Cf)*logScale N^2 := by
      calc
        _ ≤ L.I.h*(7+logScale N^2+Cf) := by nlinarith [mul_le_mul_of_nonneg_left hh1 hCf.le,hR]
        _ ≤ _ := by
          rw [mul_assoc L.I.h (8+Cf)]
          apply mul_le_mul_of_nonneg_left _ hh.le
          nlinarith [mul_le_mul_of_nonneg_left hlog2 (show 0≤7+Cf by positivity)]
    unfold V V0
    calc
      _ = 16*Dh*coarseMassK Cf cf*(7*scRf N)^2*(7*scRf N+L.I.h*(logScale N^2+Cf*L.I.h)) := by ring
      _ ≤ 16*Dh*coarseMassK Cf cf*(7*scRf N)^2*(L.I.h*(8+Cf)*logScale N^2) := mul_le_mul_of_nonneg_left H (by positivity [coarseMassK_nonneg Cf cf hCf.le])
      _ = _ := by ring
  have hq : (N:ℝ)*charge N=1 := by unfold charge; field_simp
  have hq0 : 0≤charge N := by unfold charge; positivity
  have hbase : (N:ℝ)^3*C0*(r/scRf N)^2*V≤
      C0*V0*(N:ℝ)^3*L.I.h*r^2*logScale N^2 := by
    calc
      _ ≤ (N:ℝ)^3*C0*(r/scRf N)^2*(V0*L.I.h*scRf N^2*logScale N^2) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
      _ = _ := by field_simp <;> ring
  have hc0 : 3*C0*V0≤C := by unfold C; nlinarith [mul_nonneg (mul_nonneg hC0 hV0) (show 0≤Dh*Mc+Mn+Mm by positivity)]
  have hc1 : C0*V0*Dh*Mc≤C := by unfold C; nlinarith [mul_nonneg (mul_nonneg hC0 hV0) (show 0≤3+Mn+Mm by positivity)]
  have hc2 : C0*V0*Mn≤C := by unfold C; nlinarith [mul_nonneg (mul_nonneg hC0 hV0) (show 0≤3+Dh*Mc+Mm by positivity)]
  have hc3 : C0*V0*Mm≤C := by unfold C; nlinarith [mul_nonneg (mul_nonneg hC0 hV0) (show 0≤3+Dh*Mc+Mn by positivity)]
  have hτ0 : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hGG : 0≤GG N := by unfold GG gg gz charge; positivity
  have hff : 0≤ff N := by unfold ff; positivity
  unfold curShiftMass
  change (N:ℝ)^3* (C0*(r/scRf N)^2)*V*curShiftMean L Bs Cf cf Dh r kind≤_
  rw [←mul_assoc ((N:ℝ)^3) C0 ((r/scRf N)^2)]
  fin_cases kind <;> dsimp only
  · have he : curShiftMean L Bs Cf cf Dh r 0=charge N/r^2/((N:ℝ)-2) := rfl
    change (N:ℝ)^3*C0*(r/scRf N)^2*V*curShiftMean L Bs Cf cf Dh r 0≤C*logScale N^3*curShiftBudgetBase L 0
    rw [he]
    have hn2 : 0<(N:ℝ)-2 := by linarith
    have H := mul_le_mul_of_nonneg_right hbase (show 0≤charge N/r^2/((N:ℝ)-2) by positivity)
    have hN' : (N:ℝ)^2/((N:ℝ)-2)≤3*(N:ℝ) := by
      rw [div_le_iff₀ hn2]; nlinarith
    have he' : C0*V0*(N:ℝ)^3*L.I.h*r^2*logScale N^2*(charge N/r^2/((N:ℝ)-2))=
      C0*V0*((N:ℝ)^2/((N:ℝ)-2))*L.I.h*logScale N^2 := by unfold charge; field_simp <;> ring
    refine (H.trans_eq he').trans ?_
    unfold curShiftBudgetBase
    norm_num [curShiftBudgetBase]
    calc
      _ ≤ C0*V0*(3*(N:ℝ))*L.I.h*logScale N^2 := by gcongr
      _ = (3*C0*V0)*logScale N^2*((N:ℝ)*L.I.h) := by ring
      _ ≤ _ := by gcongr
  · have he : curShiftMean L Bs Cf cf Dh r 1=charge N/r^2*(Dh*Mc*charge N*(rCur L)^(-(1/4:ℝ))) := by unfold curShiftMean Mc; norm_num
    change (N:ℝ)^3*C0*(r/scRf N)^2*V*curShiftMean L Bs Cf cf Dh r 1≤C*logScale N^3*curShiftBudgetBase L 1
    rw [he]
    have H := mul_le_mul_of_nonneg_right hbase (show 0≤charge N/r^2*(Dh*Mc*charge N*(rCur L)^(-(1/4:ℝ))) by positivity)
    have he' : C0*V0*(N:ℝ)^3*L.I.h*r^2*logScale N^2*(charge N/r^2*(Dh*Mc*charge N*(rCur L)^(-(1/4:ℝ))))=
      (C0*V0*Dh*Mc)*logScale N^2*((N:ℝ)*L.I.h*(rCur L)^(-(1/4:ℝ))) := by unfold charge; field_simp <;> ring
    refine (H.trans_eq he').trans ?_
    unfold curShiftBudgetBase
    norm_num
    gcongr
  · have he : curShiftMean L Bs Cf cf Dh r 2=charge N/r^2*(charge N*L.I.h*Mn*rCur L) := by unfold curShiftMean Mn; norm_num
    change (N:ℝ)^3*C0*(r/scRf N)^2*V*curShiftMean L Bs Cf cf Dh r 2≤C*logScale N^3*curShiftBudgetBase L 2
    rw [he]
    have H := mul_le_mul_of_nonneg_right hbase (show 0≤charge N/r^2*(charge N*L.I.h*Mn*rCur L) by positivity)
    have he' : C0*V0*(N:ℝ)^3*L.I.h*r^2*logScale N^2*(charge N/r^2*(charge N*L.I.h*Mn*rCur L))=
      (C0*V0*Mn)*logScale N^2*((N:ℝ)*L.I.h^2*rCur L) := by unfold charge; field_simp <;> ring
    refine (H.trans_eq he').trans ?_
    unfold curShiftBudgetBase
    norm_num
    gcongr
  · let M := (Real.logb 2 (scTau N/scRf N)+2)*(216*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*512^4)
    have hM0 : 0≤M := by
      have H : 0≤Real.logb 2 (scTau N/scRf N) := Real.logb_nonneg (by norm_num) (one_le_div hR0 |>.mpr (by unfold scTau scRf powScale; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [eta])))
      unfold M
      positivity [coarseMassK_nonneg Cf cf hCf.le]
    have hM : M≤Mm*logScale N := by
      unfold M Mm
      have H := mul_le_mul_of_nonneg_right (cur_mult_logb_le hN₂) (show 0≤216*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*512^4 by positivity [coarseMassK_nonneg Cf cf hCf.le])
      exact H.trans_eq (by ring)
    have he : curShiftMean L Bs Cf cf Dh r 3=charge N/r*(M*(scTau N*scRf N^2*GG N^4)) := by unfold curShiftMean M; norm_num
    change (N:ℝ)^3*C0*(r/scRf N)^2*V*curShiftMean L Bs Cf cf Dh r 3≤C*logScale N^3*curShiftBudgetBase L 3
    rw [he]
    have H := mul_le_mul_of_nonneg_right hbase (show 0≤charge N/r*(M*(scTau N*scRf N^2*GG N^4)) by positivity [Real.rpow_nonneg hn.le])
    have he' : C0*V0*(N:ℝ)^3*L.I.h*r^2*logScale N^2*(charge N/r*(M*(scTau N*scRf N^2*GG N^4)))=
      C0*V0*M*logScale N^2*((N:ℝ)*L.I.h*r*(ff N*GG N^4)) := by unfold charge ff; field_simp <;> ring
    refine (H.trans_eq he').trans ?_
    unfold curShiftBudgetBase
    norm_num
    calc
      _ ≤ C0*V0*(Mm*logScale N)*logScale N^2*((N:ℝ)*L.I.h*scRho N*(ff N*GG N^4)) := by gcongr
      _ = (C0*V0*Mm)*logScale N^3*((N:ℝ)*L.I.h*scRho N*(ff N*GG N^4)) := by ring
      _ ≤ _ := by gcongr

end ChaosF.Proofs
