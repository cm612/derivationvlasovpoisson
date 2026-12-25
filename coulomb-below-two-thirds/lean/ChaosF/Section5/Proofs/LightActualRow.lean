module
public import ChaosF.Section5.Proofs.LightReceiveFar
public import ChaosF.Section5.Proofs.LightRowAlgebra

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- Deterministic final light-row inequality with the exact
threshold on coefA, and the actual near and far conditional means. -/
theorem light_actual_small_row {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf CM : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2≤N) (I : Step N) (ht : I.InTime E.T)
    (hh : 0<I.h) (hh1 : I.h≤1) (hpad : I.h<pad) (hε : 0<E.ε N)
    (back : Bool) (M : Phase→Phase→Phase) (hM : IsRecv CM M) (w : Config N) (i : Fin N)
    (d Bnear Bfar Cclip Cmean : ℝ) (hclip0 : 0≤Cclip) (hmean0 : 0≤Cmean) :
    let μ := RepulsiveChaos.markLaw E.f I.b
    let z := w i
    let U := lightNearClipped χ E I back M z
    let F := fun v=>M z (lightKernelImpulse (outForce χ E.ζ (E.ε N) (4*I.h)) E I back z v)
    let m := M z (lightMeanImpulse E I back z)
    let A := coefA I E back M w i
    (∀ j : Fin N,logScale N^2<‖(w j).2‖→lightNearRaw χ E I back z (w j)=0)→
    (∀ v,‖F v-m‖≤tStar N)→
    (((univ.erase i).filter (fun j=>tStar N<‖A j‖)).card:ℝ)≤d→
    ‖∑ j∈univ.erase i,(U (w j)-∫ v,U v ∂μ)‖≤Bnear→
    ‖∑ j∈univ.erase i,(F (w j)-∫ v,F v ∂μ)‖≤Bfar→
    (N:ℝ)*‖(∫ v,M z (lightNearRaw χ E I back z v) ∂μ)-(∫ v,U v ∂μ)‖≤Cclip→
    ‖(∫ v,lightKernelImpulse (E.K N) E I back z v ∂μ)-lightMeanImpulse E I back z‖≤Cmean→
    ‖∑ j∈(univ.erase i).filter (fun j=>‖A j‖≤tStar N),A j‖≤
      Bnear+Bfar+Cclip+(N:ℝ)*max 1 CM*Cmean+3*tStar N*d := by
  intro μ z U F m A hfast hFcap hdeg hnear hfar hclip hmean
  let L := lightRecvMap hM z
  let R := fun v=>M z (lightNearRaw χ E I back z v)
  let uMean := ∫ v,U v ∂μ
  let fMean := ∫ v,F v ∂μ
  have ht0 := (coef_large_scales N hN).1
  have hc : 0≤max 1 CM := le_max_of_le_left zero_le_one
  have hUcap (v : Phase) : ‖U v‖≤2*tStar N := by
    unfold U lightNearClipped
    split_ifs
    · exact ((light_clip_facts _ (by positivity : 0<2*tStar N)).2 _).1
    · simp; positivity
  have hA (j : Fin N) (hj : j∈univ.erase i) : A j=R (w j)+(F (w j)-m) := by
    have hne := (mem_erase.mp hj).1
    unfold A coefA
    rw [if_neg hne,light_pair_split hχ hE I ht hε back z (w j)]
    change L _=L _+(L _-L _)
    rw [map_add,map_sub]
  have hsmall (j : Fin N) (hj : j∈univ.erase i) (ha : ‖A j‖≤tStar N) :
      A j=U (w j)+(F (w j)-m) := by
    have hr : ‖R (w j)‖≤2*tStar N := by
      have he : R (w j)=A j-(F (w j)-m) := by rw [hA j hj]; abel
      rw [he]
      exact (norm_sub_le _ _).trans (by linarith [ha,hFcap (w j)])
    have he : U (w j)=R (w j) := by
      by_cases hs : ‖(w j).2‖≤logScale N^2
      · simp [U,R,lightNearClipped,lightClip,hs,show ‖M z (lightNearRaw χ E I back z (w j))‖≤2*tStar N from hr]
      · have hz := hfast j (not_le.mp hs)
        unfold U R
        rw [hz]
        change lightNearClipped χ E I back M z (w j)=L 0
        rw [map_zero]
        simp [lightNearClipped,hs]
    rw [he]
    exact hA j hj
  have he := light_row_small_algebra (univ.erase i) A (fun j=>U (w j)) (fun j=>F (w j)) m uMean fMean
    (tStar N) d ht0.le (fun j _=>hUcap _) (fun j _=>hFcap _) hsmall hdeg
  have hsplit := light_received_mean_split hχ hE hN I ht hh hh1 hpad hε back M hM z
  have hsum : (∫ v,R v ∂μ)+fMean=L (∫ v,lightKernelImpulse (E.K N) E I back z v ∂μ) := hsplit
  have hdiff : uMean+fMean-m=(uMean-∫ v,R v ∂μ)+
      L ((∫ v,lightKernelImpulse (E.K N) E I back z v ∂μ)-lightMeanImpulse E I back z) := by
    rw [map_sub,←hsum]
    change _= _+(_-m)
    abel
  have hnorm : ‖uMean+fMean-m‖≤‖(∫ v,R v ∂μ)-uMean‖+max 1 CM*Cmean := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_sub_rev uMean]
    exact add_le_add le_rfl ((hM.bound _ _).trans
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hmean hc)))
  have hcard : ((univ.erase i).card:ℝ)≤N := by
    exact_mod_cast ((card_erase_le).trans_eq (card_univ.trans (Fintype.card_fin N)))
  have hN' : 0≤(N:ℝ) := by positivity
  have hbudget : ((univ.erase i).card:ℝ)*‖uMean+fMean-m‖≤Cclip+(N:ℝ)*max 1 CM*Cmean := by
    calc
      _ ≤ (N:ℝ)*‖uMean+fMean-m‖ := mul_le_mul_of_nonneg_right hcard (norm_nonneg _)
      _ ≤ (N:ℝ)*(‖(∫ v,R v ∂μ)-uMean‖+max 1 CM*Cmean) := mul_le_mul_of_nonneg_left hnorm hN'
      _ ≤ _ := by rw [mul_add]; exact add_le_add hclip (by ring_nf; exact le_rfl)
  exact he.trans (by linarith only [hnear,hfar,hbudget])

end ChaosF.Proofs
