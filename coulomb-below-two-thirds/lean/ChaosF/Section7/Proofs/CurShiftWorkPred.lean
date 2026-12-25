module
public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section7.Proofs.CurShiftWorkCompare
public import ChaosF.Section7.Proofs.PthWorkFine
public import ChaosF.Section7.Proofs.CurCapProjection
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped RealInnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
/-- Specialize the two-curve comparison to the actual guarded predictor
and an arbitrary small C1 translation of the reference relative path.
The cutoff on the initial relative speed is included in the coefficient. -/
theorem cur_shift_work_pred {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hP : F.P.Ok) (hε : 0<F.E.ε N) (hερ : F.E.ε N≤scRho N)
    (hρR : scRho N≤scRf N) (hspace : 3*scRf N≤scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/4)
    (A : ℝ) (hA : 0≤A)
    (hk : ∀ x y : Pos,y≠0→‖y‖≤‖x‖→‖fineK F.E F.Kt N x-fineK F.E F.Kt N y‖≤
      A*‖x-y‖*pth_work_profile (F.E.ε N) ‖y‖*((max (F.E.ε N) ‖y‖)^3)⁻¹)
    (Z : Config N) (i j : Fin N) (y : ℝ→Pos)
    (hy : ∀ t∈Icc L.I.a L.I.b, HasDerivAt y (deriv y t) t)
    (hyc : ContinuousOn (deriv y) (Icc L.I.a L.I.b))
    (hY : ∀ t∈Icc L.I.a L.I.b,‖y t‖≤scRf N ∧ ‖deriv y t‖≤scBf N/8)
    (hsv : 2*Cf*scTau N≤scBf N/8)
    (d : ℝ) (hd : 0≤d)
    (hpos : ∀ t∈Icc L.I.a L.I.b,‖(F.dz L.I.a Z i j t).1-((F.rel L.I.a Z i j t).1+y t)‖≤d) :
    let J := Icc L.I.a L.I.b
    let X := fun k : Bool=>if k then (fun t=>(F.rel L.I.a Z i j t).1+y t) else (fun t=>(F.dz L.I.a Z i j t).1)
    |F.work L.I.a Z J i j-F.workAt L.I.a Z (X true) J i j|≤
      448*A*Cf*d*(∑ z∈shells F.E N,∑ k : Bool,if ∃ t∈J,‖X k t‖≤2*z then charge N/z^2 else 0) := by
  intro J X
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from by have := hF.two; omega)
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  let v := (F.rel L.I.a Z i j F.α).2
  let w := ‖v‖
  by_cases hw : scBf N<w
  swap
  · have hω : F.P.ω (w/scBf N)=0 := hP.ω.2.2.1 _ ((div_le_one hb).mpr (le_of_not_gt hw))
    have hc (t : ℝ) : F.coef L.I.a Z i j t=0 := by
      rw [F.coef_eq_vel]
      change F.P.ω (w/scBf N) • _=0
      rw [hω,zero_smul]
    simp only [Pred.work,Pred.workAt,hc,inner_zero_right,integral_zero,mul_zero,sub_self,abs_zero]
    exact mul_nonneg (by positivity [hF.env.data.C_pos]) (Finset.sum_nonneg fun z _=>Finset.sum_nonneg fun _ _=>by split <;> positivity)
  have hv : 0<‖v‖ := hb.trans hw
  have hsub (t : ℝ) (ht : t∈J) : t∈Icc L.I.a F.θ := ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hsub' (t : ℝ) (ht : t∈J) : t∈Icc F.α F.θ := ⟨hL.start.trans ht.1,(hsub t ht).2⟩
  have hwin (t : ℝ) (ht : t∈J) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have ha := hwin L.I.a ⟨le_rfl,hL.order⟩
  have hpath (i : Fin N) : ContinuousOn (F.path L.I.a Z i) J := fun t ht=>
    (hF.env.flow.deriv _ ha t (hwin t ht) _).continuousAt.continuousWithinAt
  have hscore (i : Fin N) : ContinuousOn (fun t=>F.E.s t (F.path L.I.a Z i t)) J :=
    (hF.env.vel.cont).comp (continuousOn_id.prodMk (hpath i))
      (fun t ht=>⟨hwin t ht,mem_univ _⟩)
  have hcoefc : ContinuousOn (F.coef L.I.a Z i j) J := by
    rw [F.coef_fun_eq_vel]
    exact (show ContinuousOn (fun _ : ℝ=>F.P.ω (w/scBf N)) J from continuousOn_const).smul ((hscore i).sub (hscore j))
  let V := fun k : Bool=>if k then (fun t=>(F.rel L.I.a Z i j t).2+deriv y t) else (fun t=>(F.dz L.I.a Z i j t).2)
  have hX (k : Bool) (t : ℝ) (ht : t∈J) : HasDerivWithinAt (X k) (V k t) J t := by
    cases k
    · exact ((cap_pred_deriv L.I.a Z P Bs T pad Cf cf hF i j t (hsub t ht)).sub
        (cap_pred_deriv L.I.a Z P Bs T pad Cf cf hF j i t (hsub t ht))).hasDerivWithinAt
    · have H : HasDerivAt (fun u=>(F.rel L.I.a Z i j u).1) (F.rel L.I.a Z i j t).2 t :=
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv _ ha t (hwin t ht) (Z i))).sub
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv _ ha t (hwin t ht) (Z j)))
      exact (H.add (hy t ht)).hasDerivWithinAt
  have hV (k : Bool) : ContinuousOn (V k) J := by
    cases k
    · have hpc (i j : Fin N) : ContinuousOn (fun t=>(F.pred L.I.a Z i j t).2) J := by
        have hcorr : ContinuousOn (fun t=>(F.corr L.I.a Z i j t).2) J :=
          fun t ht=>(cap_corr_deriv L.I.a Z P Bs T pad Cf cf hF i j t
            ⟨by linarith [hF.ok.start,hL.start,(hsub t ht).1,hF.env.data.pad_pos],by linarith [hF.ok.stop,(hsub t ht).2,hF.env.data.pad_pos]⟩).2.continuousAt.continuousWithinAt
        exact (hpath i).snd.add ((show ContinuousOn (fun _ : ℝ=>(F.den L.I.a Z i j)⁻¹) J from continuousOn_const).smul hcorr)
      exact (hpc i j).sub (hpc j i)
    · exact ((hpath i).sub (hpath j)).snd.add hyc
  have hrel (t : ℝ) (ht : t∈J) : ‖(F.rel L.I.a Z i j t).2-v‖≤2*Cf*scTau N :=
    cap_rel_vel_bound L.I.a Z P Bs T pad Cf cf hF i j t (hsub' t ht)
  have hvel (k : Bool) (t : ℝ) (ht : t∈J) : ‖V k t-v‖≤‖v‖/4 := by
    cases k
    · change ‖(F.dz L.I.a Z i j t).2-v‖≤_
      calc
        _ ≤ ‖(F.dz L.I.a Z i j t).2-(F.rel L.I.a Z i j t).2‖+‖(F.rel L.I.a Z i j t).2-v‖ := by
          have hh := norm_add_le ((F.dz L.I.a Z i j t).2-(F.rel L.I.a Z i j t).2) ((F.rel L.I.a Z i j t).2-v)
          rw [sub_add_sub_cancel] at hh
          exact hh
        _ ≤ 2*(scRf N/scTau N)+2*Cf*scTau N := add_le_add (cap_pred_rel_errors L.I.a Z P Bs T pad Cf cf hF i j t (hsub t ht)).2 (hrel t ht)
        _ ≤ _ := by change scBf N<w at hw; linarith
    · change ‖(F.rel L.I.a Z i j t).2+deriv y t-v‖≤_
      rw [add_sub_right_comm]
      exact (norm_add_le _ _).trans (by have hw' : scBf N<‖v‖ := hw; linarith [hrel t ht,(hY t ht).2])
  have hcoef (k : Bool) (t : ℝ) (ht : t∈J) (hvisit : ‖X k t‖≤scRho N) : ‖F.coef L.I.a Z i j t‖≤(2*Cf)*‖v‖ := by
    have hx : ‖(F.rel L.I.a Z i j t).1‖≤w := by
      cases k
      · change ‖(F.dz L.I.a Z i j t).1‖≤_ at hvisit
        have H := norm_sub_le (F.dz L.I.a Z i j t).1 ((F.dz L.I.a Z i j t).1-(F.rel L.I.a Z i j t).1)
        rw [sub_sub_cancel] at H
        linarith [(cap_pred_rel_errors L.I.a Z P Bs T pad Cf cf hF i j t (hsub t ht)).1]
      · change ‖(F.rel L.I.a Z i j t).1+y t‖≤_ at hvisit
        have H := norm_sub_le ((F.rel L.I.a Z i j t).1+y t) (y t)
        rw [add_sub_cancel_right] at H
        linarith [(hY t ht).1,show 0≤scRf N from Real.rpow_nonneg hn.le _]
    have hphase : ‖F.rel L.I.a Z i j t‖≤2*w := by
      rw [Prod.norm_def]
      have H := norm_add_le ((F.rel L.I.a Z i j t).2-v) v
      rw [sub_add_cancel] at H
      exact max_le (by linarith) (by change ‖(F.rel L.I.a Z i j t).2‖≤2*w; linarith [hrel t ht])
    have hω := hP.ω.2.1 (w/scBf N)
    rw [F.coef_eq_vel]
    rw [norm_smul,Real.norm_of_nonneg hω.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hω.2).trans ((hF.env.vel.lip (hwin t ht) _ _).trans
      ((mul_le_mul_of_nonneg_left hphase hF.env.data.C_pos.le).trans_eq (by ring)))
  have H := cur_shift_work_compare (F:=F) hF.two hF.env.beta L.I.a L.I.b hL.order (F.E.ε N) hε rfl
    (fineK F.E F.Kt N) ((pi_core_continuous hF.env.cut hε).sub hF.ok.smoothed.smooth.continuous)
    A (2*Cf) d (charge N) hA (by positivity [hF.env.data.C_pos]) hd hq hk
    (fun x hx=>cap_fine_support hF.env.cut hF.ok.smoothed hε hερ hx)
    v hv X V (F.coef L.I.a Z i j) hcoefc hX hV hvel hpos hcoef
  change |F.work L.I.a Z J i j-F.workAt L.I.a Z (X true) J i j|≤_ at H
  exact H.trans_eq (by ring)

end ChaosF.Proofs
