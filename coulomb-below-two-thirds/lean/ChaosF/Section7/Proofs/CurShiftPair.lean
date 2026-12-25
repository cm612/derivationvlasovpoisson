module
public import ChaosF.Section7.Proofs.CurShiftWorkPred
public import ChaosF.Section7.Proofs.CurShiftPosition
public import ChaosF.Section7.Proofs.CurShiftFrozenDeriv

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped RealInnerProductSpace Classical NNReal
set_option backward.isDefEq.respectTransparency false

/-- Sum of the fine weights on the two actual arrays, restricted to
fast visits. The predictor and frozen positions are kept separate. -/
noncomputable def curShiftW (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (Zh Z : Config N) (i j : Fin N) : ℝ :=
  if scBf N<‖(F.rel L.I.a Z i j F.α).2‖ then
    ∑ z∈shells F.E N,
      ((if ∃ t∈Icc L.I.a L.I.b,‖(F.dz L.I.a Z i j t).1‖≤2*z then charge N/z^2 else 0)+
      (if ∃ t∈Icc L.I.a L.I.b,‖ycur F L χ Zh Z i j t‖≤2*z then charge N/z^2 else 0))
  else 0

/-- Displacement error for one receiver, with the near impulse from
the actual shifted launch and inverse-cube average from the hats. -/
noncomputable def curShiftD (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ)
    (Lip Cf : ℝ) (Zh Z : Config N) (i j : Fin N) : ℝ :=
  L.I.h^2*scRf N*(2*Cf+256*(64+4*Lip)*∑ k∈(Finset.univ.erase i).erase j,L.I.Bker F.E false (rCur L) (Zh i) (Zh k))+
    L.I.h*∑ k∈(Finset.univ.erase i).erase j,curNearImp F L χ Z i k

set_option maxHeartbeats 650000 in
theorem cur_shift_pair {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hI : L.InnerL)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Lip : ℝ≥0) (hLip : LipschitzWith Lip χ)
    (hP : F.P.Ok) (hε : 0<F.E.ε N) (hr : 0<rCur L) (hεr : F.E.ε N≤rCur L/16)
    (hRr : 32*scRf N≤rCur L) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hερ : F.E.ε N≤scRho N) (hρR : scRho N≤scRf N) (hspace : 3*scRf N≤scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/4) (hsv : 2*Cf*scTau N≤scBf N/8)
    (A : ℝ) (hA : 0≤A)
    (hk : ∀ x y : Pos,y≠0→‖y‖≤‖x‖→‖fineK F.E F.Kt N x-fineK F.E F.Kt N y‖≤
      A*‖x-y‖*pth_work_profile (F.E.ε N) ‖y‖*((max (F.E.ε N) ‖y‖)^3)⁻¹)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (i j : Fin N)
    (hdeni : F.den L.I.a (shift Zh ξ) i j=1) (hdenj : F.den L.I.a (shift Zh ξ) j i=1)
    (hY : ∀ t∈Icc L.I.a L.I.b,
      ‖Tcur F L χ Zh i j t-Tcur F L χ Zh j i t‖≤scRf N ∧
      ‖deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t‖≤scBf N/8) :
    let Z := shift Zh ξ
    let J := Icc L.I.a L.I.b
    |F.work L.I.a Z J i j-F.workAt L.I.a Z (ycur F L χ Zh Z i j) J i j|≤
      448*A*Cf*(curShiftD F L χ Lip Cf Zh Z i j+curShiftD F L χ Lip Cf Zh Z j i)*curShiftW F L χ Zh Z i j := by
  intro Z J
  let y := fun t=>Tcur F L χ Zh i j t-Tcur F L χ Zh j i t
  obtain ⟨hi,hic⟩ := cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh i j
  obtain ⟨hj,hjc⟩ := cur_shift_frozen_deriv L P χ hχ Bs T pad Cf cf Λ hF hL Zh j i
  have hy (t : ℝ) (ht : t∈J) : HasDerivAt y (deriv y t) t := by
    have H : HasDerivAt y (deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t) t := (hi t ht).sub (hj t ht)
    rw [H.deriv]; exact H
  have hye (t : ℝ) (ht : t∈J) : deriv y t=deriv (Tcur F L χ Zh i j) t-deriv (Tcur F L χ Zh j i) t :=
    ((hi t ht).sub (hj t ht)).deriv
  have hyc : ContinuousOn (deriv y) J := (hic.sub hjc).congr fun t ht=>hye t ht
  let D := curShiftD F L χ Lip Cf Zh Z i j+curShiftD F L χ Lip Cf Zh Z j i
  have hposi (t : ℝ) (ht : t∈J) : ‖(F.corr L.I.a Z i j t).1-Tcur F L χ Zh i j t‖≤curShiftD F L χ Lip Cf Zh Z i j :=
    cur_shift_position_error L P Bs T pad Cf cf Λ hF hL hI χ hχ Lip hLip hε hr hεr hRr hexp Zh ξ hξ i j t ht
  have hposj (t : ℝ) (ht : t∈J) : ‖(F.corr L.I.a Z j i t).1-Tcur F L χ Zh j i t‖≤curShiftD F L χ Lip Cf Zh Z j i :=
    cur_shift_position_error L P Bs T pad Cf cf Λ hF hL hI χ hχ Lip hLip hε hr hεr hRr hexp Zh ξ hξ j i t ht
  have ha : L.I.a∈J := ⟨le_rfl,hL.order⟩
  have hD : 0≤D := add_nonneg ((norm_nonneg _).trans (hposi _ ha)) ((norm_nonneg _).trans (hposj _ ha))
  have hpos (t : ℝ) (ht : t∈J) : ‖(F.dz L.I.a Z i j t).1-((F.rel L.I.a Z i j t).1+y t)‖≤D := by
    unfold Pred.dz Pred.pred Pred.rel y
    change F.den L.I.a Z i j=1 at hdeni
    change F.den L.I.a Z j i=1 at hdenj
    rw [hdeni,hdenj,inv_one,one_smul,one_smul]
    change ‖((F.path L.I.a Z i t).1+(F.corr L.I.a Z i j t).1-
      ((F.path L.I.a Z j t).1+(F.corr L.I.a Z j i t).1))-
      ((F.path L.I.a Z i t).1-(F.path L.I.a Z j t).1+
      (Tcur F L χ Zh i j t-Tcur F L χ Zh j i t))‖≤D
    have H := norm_sub_le ((F.corr L.I.a Z i j t).1-Tcur F L χ Zh i j t)
      ((F.corr L.I.a Z j i t).1-Tcur F L χ Zh j i t)
    exact (by convert H using 1 <;> abel : ‖_‖≤_).trans (add_le_add (hposi t ht) (hposj t ht))
  by_cases hw : scBf N<‖(F.rel L.I.a Z i j F.α).2‖
  · have H := cur_shift_work_pred L P Bs T pad Cf cf Λ hF hL hP hε hερ hρR hspace hs A hA hk Z i j y hy hyc
      (fun t ht=>⟨(hY t ht).1,by rw [hye t ht]; exact (hY t ht).2⟩) hsv D hD hpos
    unfold curShiftW
    rw [if_pos hw]
    have he : (fun t=>(F.rel L.I.a Z i j t).1+y t)=ycur F L χ Zh Z i j := by
      funext t; unfold ycur y; abel
    simp only [Bool.false_eq_true,if_false,if_true,Fintype.sum_bool,he] at H
    exact H.trans_eq (by congr 1; apply Finset.sum_congr rfl; intro z _; ring)
  · have hb : 0<scBf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
    have hω : F.P.ω (‖(F.rel L.I.a Z i j F.α).2‖/scBf N)=0 :=
      hP.ω.2.2.1 _ ((div_le_one hb).mpr (le_of_not_gt hw))
    have hc (t : ℝ) : F.coef L.I.a Z i j t=0 := by unfold Pred.coef; rw [hω,zero_smul]
    simp only [Pred.work,Pred.workAt,hc,inner_zero_right,integral_zero,mul_zero,sub_self,abs_zero,curShiftW,if_neg hw,mul_zero,le_refl]

end ChaosF.Proofs
