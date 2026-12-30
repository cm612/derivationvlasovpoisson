module
public import ChaosF.Section7.Proofs.VelBridge
public import ChaosF.Section7.Proofs.CurShiftWorkShellCap
public import ChaosF.Section7.Proofs.CurShiftFineEvent
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped RealInnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false

/-- Absolute work on the frozen current trajectory, with the
shell-by-shell q/z cap needed when the multiplier is removed. -/
theorem cur_frozen_shell_cap {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : F.P.Ok)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (hερ : F.E.ε N≤scRho N)
    (hρR : scRho N≤scRf N) (hspace : 3*scRf N≤scBf N)
    (hsv : 2*Cf*scTau N≤scBf N/8) (hh : 0<L.I.h)
    (B : ℝ) (hB : 2*B≤scRf N) (hBv : 2*B≤L.I.h*scBf N/8)
    (p : Config N×(Fin N→Pos)) (i j : Fin N)
    (hi : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ p.1 i j t‖+L.I.h*‖deriv (Tcur F L χ p.1 i j) t‖≤B)
    (hj : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ p.1 j i t‖+L.I.h*‖deriv (Tcur F L χ p.1 j i) t‖≤B) :
    let Z := shift p.1 p.2
    |F.workAt L.I.a Z (ycur F L χ p.1 Z i j) (Icc L.I.a L.I.b) i j|≤
      224*(2+max 0 (Bs 0))*Cf*(∑ r∈shells F.E N,
        if curShiftFine F L χ B r true p i j then charge N/r else 0) := by
  classical
  intro Z
  let Zh := p.1
  let J := Icc L.I.a L.I.b
  let y := fun t=>Tcur F L χ Zh i j t-Tcur F L χ Zh j i t
  let X := fun t=>(F.rel L.I.a Z i j t).1+y t
  have hXe : X=ycur F L χ Zh Z i j := by funext t; unfold X y ycur; abel
  let S := shells F.E N
  let v := (F.rel L.I.a Z i j F.α).2
  let w := ‖v‖
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from by have := hF.two; omega)
  have hb0 : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  by_cases hw : scBf N<w
  swap
  · have hω : F.P.ω (w/scBf N)=0 := hP.ω.2.2.1 _ ((div_le_one hb0).mpr (le_of_not_gt hw))
    have hcoef (t : ℝ) : F.coef L.I.a Z i j t=0 := by rw [F.coef_eq_vel]; change F.P.ω (w/scBf N) • _=0; rw [hω,zero_smul]
    have hfalse (r : ℝ) : ¬curShiftFine F L χ B r true p i j := fun H=>hw H.1
    simp [Pred.workAt,hcoef,hfalse]
  have hv : 0<‖v‖ := hb0.trans hw
  obtain ⟨hiD,hiC⟩ := cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh i j
  obtain ⟨hjD,hjC⟩ := cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh j i
  have hyd (t : ℝ) (ht : t∈J) : HasDerivAt y (deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t) t :=
    (hiD t ht).sub (hjD t ht)
  have hyb (t : ℝ) (ht : t∈J) : ‖y t‖≤scRf N ∧
      ‖deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t‖≤scBf N/8 := by
    have h₁ := hi t ht
    have h₂ := hj t ht
    change ‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤B at h₁
    change ‖Tcur F L χ Zh j i t‖+L.I.h*‖deriv (Tcur F L χ Zh j i) t‖≤B at h₂
    have h₃ := mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ Zh i j) t))
    have h₄ := mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ Zh j i) t))
    refine ⟨(norm_sub_le _ _).trans (by linarith),?_⟩
    apply le_of_mul_le_mul_left _ hh
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hh.le).trans (by nlinarith [h₁,h₂,hBv,norm_nonneg (Tcur F L χ Zh i j t),norm_nonneg (Tcur F L χ Zh j i t)])
  have hsub (t : ℝ) (ht : t∈J) : t∈Icc F.α F.θ := ⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hwin (t : ℝ) (ht : t∈J) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have ha := hwin L.I.a ⟨le_rfl,hL.order⟩
  have hp (i : Fin N) : ContinuousOn (F.path L.I.a Z i) J :=
    fun t ht=>(hF.env.flow.deriv _ ha t (hwin t ht) _).continuousAt.continuousWithinAt
  have hscore (i : Fin N) : ContinuousOn (fun t=>F.E.s t (F.path L.I.a Z i t)) J :=
    (hF.env.vel.cont).comp (continuousOn_id.prodMk (hp i))
      (fun t ht=>⟨hwin t ht,mem_univ _⟩)
  have hcoefc : ContinuousOn (F.coef L.I.a Z i j) J := by
    rw [F.coef_fun_eq_vel]
    exact (show ContinuousOn (fun _ : ℝ=>F.P.ω (w/scBf N)) J from continuousOn_const).smul ((hscore i).sub (hscore j))
  let V := fun t=>(F.rel L.I.a Z i j t).2+(deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t)
  have hX (t : ℝ) (ht : t∈J) : HasDerivWithinAt X (V t) J t := by
    have H : HasDerivAt (fun u=>(F.rel L.I.a Z i j u).1) (F.rel L.I.a Z i j t).2 t :=
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv _ ha t (hwin t ht) _)).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv _ ha t (hwin t ht) _))
    exact (H.add (hyd t ht)).hasDerivWithinAt
  have hV : ContinuousOn V J := ((hp i).sub (hp j)).snd.add (hiC.sub hjC)
  have hrel (t : ℝ) (ht : t∈J) : ‖(F.rel L.I.a Z i j t).2-v‖≤2*Cf*scTau N :=
    cap_rel_vel_bound L.I.a Z P Bs T pad Cf cf hF i j t (hsub t ht)
  have hvel (t : ℝ) (ht : t∈J) : ‖V t-v‖≤‖v‖/4 := by
    unfold V
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by have hw' : scBf N<‖v‖ := hw; linarith [hrel t ht,(hyb t ht).2])
  have hcoef (t : ℝ) (ht : t∈J) (hvisit : ‖X t‖≤scRho N) : ‖F.coef L.I.a Z i j t‖≤(2*Cf)*‖v‖ := by
    have hx : ‖(F.rel L.I.a Z i j t).1‖≤w := by
      have H := norm_sub_le ((F.rel L.I.a Z i j t).1+y t) (y t)
      rw [add_sub_cancel_right] at H
      change ‖(F.rel L.I.a Z i j t).1+y t‖≤_ at hvisit
      linarith [(hyb t ht).1,show 0≤scRf N from Real.rpow_nonneg hn.le _]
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
  let A := 2+max 0 (Bs 0)
  have H := cur_shift_work_shell_cap (F:=F) hF.two hF.env.beta L.I.a L.I.b hL.order (F.E.ε N) hε rfl
    (fineK F.E F.Kt N) ((pi_core_continuous hF.env.cut hε).sub hF.ok.smoothed.smooth.continuous)
    A (2*Cf) (charge N) (by positivity) (by positivity [hF.env.data.C_pos]) hq
    (cap_fine_bound hF.env.cut hF.ok.smoothed hε hερ) (fun x hx=>cap_fine_support hF.env.cut hF.ok.smoothed hε hερ hx)
    v hv X V (F.coef L.I.a Z i j) hcoefc hX hV hvel hcoef
  rw [hXe] at H
  change |F.workAt L.I.a Z (ycur F L χ Zh Z i j) J i j|≤_ at H
  have he (r : ℝ) : curShiftFine F L χ B r true p i j↔∃ t∈J,‖ycur F L χ Zh Z i j t‖≤2*r := by
    unfold curShiftFine
    change (scBf N<w ∧ (∀ t∈J,_) ∧ (∀ t∈J,_) ∧ _)↔_
    exact ⟨fun h=>h.2.2.2,fun h=>⟨hw,hi,hj,h⟩⟩
  simp_rw [he]
  exact H.trans_eq (by unfold A; ring)

end ChaosF.Proofs
