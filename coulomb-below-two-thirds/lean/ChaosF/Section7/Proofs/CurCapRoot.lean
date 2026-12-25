module
public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section7.Proofs.CurCapProjection
public import ChaosF.Section6.Proofs.PairCapScales
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open S6 S7 Set MeasureTheory
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 500000 in
theorem cur_cap_proof (P : Prof) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (C : ℝ) (m : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL → ∀ (Z : Config N) (i j : Fin N) (y : ℝ → Pos), ContDiff ℝ 1 y →
      (∀ t ∈ Icc L.I.a L.I.b, ‖y t‖ + L.I.h * ‖deriv y t‖ ≤ C * logScale N ^ m * dCur L) →
        |F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1 + y t) (Icc L.I.a L.I.b) i j| ≤ C' * sStar2 F.E N ∧
        ((∀ t ∈ Icc L.I.a L.I.b, 20 * scRf N < ‖(F.rel L.I.a Z i j t).1‖) → F.workAt L.I.a Z (fun t => (F.rel L.I.a Z i j t).1 + y t) (Icc L.I.a L.I.b) i j = 0) := by
  obtain ⟨Ns,hNs⟩ := cap_scales Cf
  obtain ⟨Ny,hNy⟩ := cur_shift_small C m
  let C' := 64*max 1 Cf*(2+max 0 (Bs 0))
  have hC' : 0<C' := by unfold C'; positivity
  refine ⟨C',hC',Ns+Ny,?_⟩
  intro F N L Λ hNN hF hL hI Z i j y hy hY
  obtain ⟨hε,hρ,hR,hτ,hb,hεR,hρR,hv,hspace⟩ := hNs N (by omega) F.E.β hF.env.beta
  obtain ⟨hh,hd,hs,hv'⟩ := hNy N (by omega) hF.two L hI
  have hY' (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : ‖y t‖≤scRf N ∧ ‖deriv y t‖≤scBf N/4 := by
    have h := hY t ht
    refine ⟨(le_add_of_nonneg_right (mul_nonneg hh.le (norm_nonneg _))).trans (h.trans hs),?_⟩
    apply le_of_mul_le_mul_left _ hh
    exact ((le_add_of_nonneg_left (norm_nonneg _)).trans (h.trans hv')).trans_eq (by ring)
  have hProf : F.P.Ok := by rw [hF.prof]; exact hP
  let Y := fun t=>(F.rel L.I.a Z i j t).1+y t
  have hzero (hfar : ∀ t∈Icc L.I.a L.I.b,20*scRf N<‖(F.rel L.I.a Z i j t).1‖) :
      F.workAt L.I.a Z Y (Icc L.I.a L.I.b) i j=0 := by
    unfold Pred.workAt
    have h : EqOn (fun t=>inner ℝ (fineK F.E F.Kt N (Y t)) (F.coef L.I.a Z i j t)) (fun _=>0) (Icc L.I.a L.I.b) := by
      intro t ht
      have hnorm := norm_sub_le (Y t) (y t)
      unfold Y at hnorm
      rw [add_sub_cancel_right] at hnorm
      have hr : scRho N≤‖Y t‖ := by linarith [hfar t ht,(hY' t ht).1,hR.le,hρR]
      change inner ℝ (fineK F.E F.Kt N (Y t)) (F.coef L.I.a Z i j t)=0
      rw [cap_fine_support hF.env.cut hF.ok.smoothed hε hεR hr,inner_zero_left]
    rw [setIntegral_congr_fun measurableSet_Icc h]
    simp
  refine ⟨?_,hzero⟩
  let w := ‖(F.rel L.I.a Z i j F.α).2‖
  have hss : 0≤sStar2 F.E N := div_nonneg (by unfold charge; positivity) hε.le
  by_cases hw : scBf N<w
  swap
  · have hω : F.P.ω (w/scBf N)=0 := hProf.ω.2.2.1 _ ((div_le_one hb).mpr (le_of_not_gt hw))
    have hcoef (t : ℝ) : F.coef L.I.a Z i j t=0 := by unfold Pred.coef; change F.P.ω (w/scBf N) • _=0; rw [hω,zero_smul]
    simp only [Pred.workAt,hcoef,inner_zero_right,integral_zero,mul_zero,abs_zero]
    exact mul_nonneg hC'.le hss
  have hw0 : 0<w := hb.trans hw
  have hvl : 2*Cf*scTau N≤scBf N/2 := by linarith [show 0≤scRf N/scTau N by positivity]
  obtain ⟨e,he,g',hder,hcont,hcoef⟩ := cur_cap_projection P Bs T pad Cf cf L Λ hF hL hProf Z i j y hy hY' hvl hspace hρR hw
  have ha : L.I.a∈Icc 0 F.E.T := ⟨hF.ok.start.trans hL.start,hL.order.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hb' : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hpath (i : Fin N) := pi_path_cont L.I.a Z pad Cf cf hF.env ha ha.1 hb' i
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [ha.1,ht.1,hF.env.data.pad_pos],by linarith [ht.2,hb',hF.env.data.pad_pos]⟩
  have hscore (i : Fin N) : ContinuousOn (fun t=>F.E.s t (F.path L.I.a Z i t)) (Icc L.I.a L.I.b) :=
    (hF.env.vel.cont).comp (continuousOn_id.prodMk (hpath i))
      (fun t ht=>⟨hwin t ht,mem_univ _⟩)
  have hcoefc : ContinuousOn (F.coef L.I.a Z i j) (Icc L.I.a L.I.b) := by
    rw [F.coef_fun_eq_vel]
    exact (show ContinuousOn (fun _ : ℝ=>F.P.ω (w/scBf N)) (Icc L.I.a L.I.b) from continuousOn_const).smul ((hscore i).sub (hscore j))
  have hKc : Continuous (fineK F.E F.Kt N) := (pi_core_continuous hF.env.cut hε).sub hF.ok.smoothed.smooth.continuous
  have hYc : ContinuousOn Y (Icc L.I.a L.I.b) := ((hpath i).sub (hpath j)).fst.add hy.continuous.continuousOn
  have hint : IntegrableOn (fun t=>inner ℝ (fineK F.E F.Kt N (Y t)) (F.coef L.I.a Z i j t)) (Icc L.I.a L.I.b) :=
    ((hKc.comp_continuousOn hYc).inner hcoefc).integrableOn_Icc
  have hcap := signed_incr_projection_cap hF.env.cut hF.ok.smoothed hε hεR L.I.a L.I.b (w/2) (4*Cf)
    hL.order (by positivity) (by positivity [hF.env.data.C_pos]) Y (F.coef L.I.a Z i j) e he g'
    (fun t ht=>(hder t ht).1) hcont (fun t ht=>by simpa only [show w/2/2=w/4 by ring] using (hder t ht).2)
    (fun t ht hvisit=>(hcoef t ht hvisit).trans_eq (by ring)) hint
  refine hcap.trans ?_
  unfold C'
  have hh' : Cf≤max 1 Cf := le_max_right _ _
  nlinarith only [mul_le_mul_of_nonneg_right hh' (show 0≤64*(2+max 0 (Bs 0))*sStar2 F.E N by positivity)]

end ChaosF.Proofs
