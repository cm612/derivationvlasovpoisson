module
public import ChaosF.Section4.Proofs.ContactListStep
public import ChaosF.Section4.Proofs.ContactBothGrid
public import ChaosF.Section4.Proofs.ContactSpeedGrid
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

/-- Frame-level contact list, with the exact frozen position, exceptional
component, contact-count and retained-list assertions. -/
theorem contact_lists_proof (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos) (hSigned : Work.SignedUnif) :
    ∃ C : ℝ,0<C ∧ ∃ m m₁ mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N : ℕ,N₀≤N → 2≤N →
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r → ∀ j<nSteps (innerLen T N) te,
        let I := R.inner E Z te j
        let Λ := C*logScale N^m
        (∀ i,i∉I.J→∀ u∈Icc I.a I.b,∀ back,‖(Z u i).1-(I.ref E Z back u i).1‖≤Step.regErr C N ∧
          ‖(Z u i).1-((Z (I.from' back) i).1+(u-I.from' back)•(Z (I.from' back) i).2)‖≤Step.regErr C N) ∧
        (∃ Ex : Finset (Fin N),(Ex.card:ℝ)≤Λ*likelihoodScale N ∧ ∀ i,i∉I.J→i∉Ex→
          (I.regComp Z i).card ≤ m₁ ∧ ∀ u∈Icc I.a I.b, ‖(Z u i).2‖≤2*logScale N^2) ∧
        ((I.touched Z).card:ℝ)≤Λ*pPlus (scH N) N ∧
        ∃ S : Finset (Fin N),I.IsContactList E Z (Step.regErr C N) Λ m₁ S := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,0,0,fun E hE hET=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨Cr,hCr,mr,m₁,mtr,n₁,hReg⟩ := regular_components_proof T pad Cf cf (a+3) (by linarith) r hr
  obtain ⟨Cseed,hCseed,ms,mts,n₂,hSeed⟩ := contacts_with_fixed_set_proof T pad Cf cf (a+3) (by linarith) r hr hSigned
  obtain ⟨Cfast,Ct,hCfast,hCt,mt,mtest,n₃,hfixed⟩ := regular_fixed_tests T pad Cf cf (a+3) (by linarith)
  obtain ⟨n₄,hBoth⟩ := contact_both_grid T pad Cf cf (a+3) (by linarith) (fun N z=>RegularTests z Cfast Ct mt mtest) n₃ hfixed
  obtain ⟨Cd,hCd,md,n₅,hDB⟩ := contact_Dball_grid T pad Cf cf (a+3) (by linarith)
  obtain ⟨Cs,hCs,n₆,hSpeed⟩ := contact_speed_grid_tests T pad Cf cf (a+3) (by linarith)
  let Cs' := Cfast+Cs
  have hCs' : 0<Cs' := by unfold Cs'; positivity
  obtain ⟨C,hC,hCrC,m,n₇,hmr,hStep⟩ := contact_list_step T pad Cf cf hT hCf r hr Cr Cs' Ct Cd Cseed hCr hCs' hCt hCd hCseed mr mt md ms m₁ mtest
  refine ⟨C,hC,m,m₁,max (max (max mtr mts+1) (max 16 3+1)+1) (max 12 12+1)+1,n₁+n₂+n₄+n₅+n₆+n₇,?_⟩
  intro E hE hET N hN hN2
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by unfold eta; norm_num)
  have hR := hReg E hE hET N (by omega) hN2
  have hS := hSeed E hE hET N (by omega) hN2
  have hG := hBoth E hE hET N (by omega) hN2
  have hD := hDB E hE hET N (by omega) hN2
  have hV := hSpeed E hE hET N (by omega) hN2
  have hA := tested_and_proof hN2 (a:=a+2) (a':=a+3) (by linarith) hR hS hp
  have hB := tested_and_proof hN2 (a:=a+2) (a':=a+3) (by linarith) hG hD hp
  have hAB := tested_and_proof hN2 (a:=a+1) (a':=a+2) (by linarith) hA hB hp
  have hV' := tested_and_proof hN2 (a:=a+1) (a':=a+3) (by linarith) hV hV hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof hN2 (a:=a) (a':=a+1) (by linarith) hAB hV' hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun j hj I Λ
  obtain ⟨⟨⟨hreg,hseed⟩,⟨hgrid,hDBall⟩⟩,⟨hspeed,_⟩⟩ := hAll te hte Z hZ hPass
  have ht : te∈Icc 0 T := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te (hET ▸ hte))
  obtain ⟨hpos,hEx⟩ := hreg R hRun j hj
  have hGrid' (back : Bool) : RegularTests (Z (I.from' back)) Cs' Ct mt mtest := by
    have he : I.from' back=(fdiffCanon T N te j).from' back := by simp [I,Run.inner,Run.bare,fdiffCanon,Step.from',hET]
    rw [he]
    obtain ⟨h1,h2,h3,h4⟩ := hgrid j hj back
    exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_right (by unfold Cs'; linarith) (by linarith)),h3,h4⟩
  have hDB' : ContactDBallTest (Z I.a) Cd md := by simpa [I,Run.inner,Run.bare,hET] using hDBall j hj
  have hFast' (u : ℝ) (hu : u∈Icc 0 te) :
    (∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖))≤Cs'*likelihoodScale N :=
    (hspeed u hu).trans (mul_le_mul_of_nonneg_right (by unfold Cs'; linarith) (by linarith))
  have hres := hStep E hE hET N (by omega) hN2 Z te R ht hZ hRun j hj hpos hEx (hseed R hRun j hj) hGrid' hDB' hFast'
  have hδ : Step.regErr Cr N≤Step.regErr C N := by unfold Step.regErr; exact mul_le_mul_of_nonneg_right hCrC (by unfold scH scds powScale; positivity)
  refine ⟨(fun i hi u hu back=>⟨(hpos i hi u hu back).1.trans hδ,(hpos i hi u hu back).2.trans hδ⟩),?_,hres.1,hres.2⟩
  obtain ⟨Ex,hcard,hEx⟩ := hEx
  refine ⟨Ex,?_ ,hEx⟩
  exact hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul hCrC (pow_le_pow_right₀ (mid_logScale_one_le N hN2) hmr) (pow_nonneg (by linarith [mid_logScale_one_le N hN2]) _) hC.le) (by linarith))
end ChaosF.Proofs
