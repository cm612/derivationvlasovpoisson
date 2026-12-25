module
public import ChaosF.Section7.Proofs.CurShiftAcceleration
public import ChaosF.Section7.Proofs.CurReceiverAverage

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- An omitted source separated from the receiver at the larger
price radius contributes no near impulse. -/
theorem cur_near_imp_zero {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (hr : 0<rCur L)
    (hεr : F.E.ε N≤rCur L/16) (hRr : scRf N≤rCur L/16)
    (Z : Config N) (i k : Fin N)
    (hsep : ∀ u∈Icc L.I.a L.I.b,rCur L<‖(F.rel L.I.a Z i k u).1‖) :
    curNearImp F L χ Z i k=0 := by
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
  obtain ⟨_,hzero,_⟩ := cur_shift_near_kernel hχ hF.env.cut hF.ok.trunc hε hR hr hRr hεr
  unfold curNearImp
  rw [show (∫ u in Icc L.I.a L.I.b,
    ‖F.KR (F.rel L.I.a Z i k u).1-outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i k u).1‖)=0 by
    calc
      _ = ∫ u in Icc L.I.a L.I.b,(0:ℝ) := setIntegral_congr_fun measurableSet_Icc
        (fun u hu=>by
          have H := hzero _ (hsep u hu)
          change F.KR (F.rel L.I.a Z i k u).1-outForce χ F.E.ζ (F.E.ε N) (rCur L) (F.rel L.I.a Z i k u).1=0 at H
          rw [H,norm_zero])
      _ = 0 := integral_zero _ _,mul_zero]

set_option maxHeartbeats 650000 in
/-- Measurable, nonnegative, symmetric near impulse with conditional
absolute mean O(q h r), uniformly over the other mark. The dominating
law can be the reference law or a bounded-density perturbation. -/
theorem cur_near_imp_average {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hI : L.InnerL)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (hr : 0<rCur L)
    (hεr : F.E.ε N≤rCur L/16) (hRr : scRf N≤rCur L/16)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (D : ℝ) (hD : 0≤D)
    (hμ : μ≤ENNReal.ofReal D • markLaw F.E.f L.I.a) :
    let q := charge N
    let h := L.I.h
    let r := rCur L
    let R := scRf N
    let A := max 0 (Bs 0)+4
    let U := fun z z' : Phase=>q*∫ t in Icc L.I.a L.I.b,
      ‖F.KR ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1) -
      outForce χ F.E.ζ (F.E.ε N) r ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)‖
    Measurable (Function.uncurry U) ∧ (∀ z z', U z z'=U z' z) ∧
      (∀ z z',0≤U z z' ∧ U z z'≤q*h*A/R^2) ∧
      ∀ z,∫ z',U z z' ∂μ≤D*(q*h*A*RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)*r) := by
  intro q h r R A U
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from by have := hF.two; omega)
  have hq : 0≤q := by unfold q charge; positivity
  have hh : 0<h := by unfold h; rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  have hR : 0<R := Real.rpow_pos_of_pos hn _
  have hA : 0<A := by unfold A; positivity
  let K := fun x : Pos=>F.KR x-outForce χ F.E.ζ (F.E.ε N) r x
  obtain ⟨hcap,hzero,hpoint⟩ := cur_shift_near_kernel hχ hF.env.cut hF.ok.trunc hε hR hr hRr hεr
  let J := fun x : Pos=>R^2*‖K x‖/A
  have hJm : Measurable J := (measurable_const.mul (hF.ok.trunc.smooth.continuous.measurable.sub
    (xt_out_meas hχ hF.env.cut hε r)).norm).div_const _
  have hJb (x : Pos) : 0≤J x ∧ J x≤1 := by
    refine ⟨by unfold J; positivity,(div_le_one hA).mpr ?_⟩
    have H : ‖K x‖≤A/R^2 := (hcap x).trans (div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hR)
      (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg x]) 2))
    have H' := mul_le_mul_of_nonneg_left H (sq_nonneg R)
    rw [show R^2*(A/R^2)=A by field_simp] at H'
    exact H'
  have hJs (x : Pos) : J (-x)=J x := by
    unfold J K
    obtain ⟨g,hg⟩ := hF.ok.trunc.radial
    rw [hg (-x),hg x,norm_neg,smul_neg,xt_out_odd]
    congr 2
    rw [show -(g ‖x‖ • x)- -outForce χ F.E.ζ (F.E.ε N) r x= -(g ‖x‖ • x-outForce χ F.E.ζ (F.E.ε N) r x) by abel,norm_neg]
  let M := A*RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)*r
  have hM : 0≤M := by unfold M; exact mul_nonneg (mul_nonneg (mul_nonneg hA.le
    (RepulsiveChaos.rhoBound_nonneg hF.env.data.C_pos.le)) (mul_nonneg (by norm_num) measureReal_nonneg)) hr.le
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have hmean (t : ℝ) (ht : t∈Icc L.I.a L.I.b) (x : Pos) : ∫ z,J (x-z.1) ∂markLaw F.E.f t≤R^2*M/A := by
    have H := cur_shift_near_instant_mass hχ hF.env.cut hF.ok.trunc hε hR hr hRr hεr hF.env.data.toRepulsive (hwin t ht) x
    unfold J
    rw [integral_div,integral_const_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left H (sq_nonneg R)) hA.le
  let V := fun z z' : Phase=>(1/h)*∫ t in Icc L.I.a L.I.b,J ((F.E.φ t L.I.a z).1-(F.E.φ t L.I.a z').1)
  obtain ⟨hVm,hVs,hVb,hVr⟩ := cur_receiver_average L P Bs T pad Cf cf Λ hF hL hh μ D hD hμ J hJm hJb hJs (R^2*M/A) (by positivity) hmean
  let c := q*h*A/R^2
  have hc : 0≤c := by unfold c; positivity
  have he (z z' : Phase) : U z z'=c*V z z' := by
    unfold U V J c K
    rw [integral_div,integral_const_mul]
    field_simp
  refine ⟨?_,?_,?_,?_⟩
  · have hh : Function.uncurry U=fun p=>c*Function.uncurry V p := funext fun p=>he p.1 p.2
    rw [hh]; exact measurable_const.mul hVm
  · intro z z'; rw [he,he]
    exact congrArg (c*·) (hVs z z')
  · intro z z'; rw [he]; exact ⟨mul_nonneg hc (hVb z z').1,(mul_le_mul_of_nonneg_left (hVb z z').2 hc).trans_eq (mul_one _)⟩
  · intro z
    simp_rw [he,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hVr z) hc).trans_eq ?_
    unfold c M
    field_simp

end ChaosF.Proofs
