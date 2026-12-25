module
public import ChaosF.Section4.Proofs.ContactBlockAssembly

@[expose] public section
namespace ChaosF.Proofs
open Set Classical MeasureTheory S4
set_option backward.isDefEq.respectTransparency false

theorem block_contacts_proof (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos)
    (hSigned : Work.SignedUnif) (hFixed : Work.FixedUnif) :
    ∃ C : ℝ,0<C ∧ ∃ m mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N : ℕ,N₀≤N → 2≤N →
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r → ∀ l<nSteps (blockLen T N) te,
        ∑ j∈(Finset.range (nSteps (innerLen T N) te)).filter (fun j=>j/(nOuter T N*nInner T N)=l),
          ((Finset.univ.filter fun i=>i∉(R.inner E Z te j).J ∧ ∃ i'∈(R.inner E Z te j).J,((R.inner E Z te j).graph Z).Adj i i').card:ℝ)≤
        C*logScale N^m*(likelihoodScale N*(1+scBigH N/hc' N)) := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C,hC,m,mt,n₁,hClass⟩ := class_contacts_proof T pad Cf cf (a+3) (by linarith) r hr hSigned hFixed
  obtain ⟨Cr,hCr,mr,m₁,mtr,n₂,hReg⟩ := regular_components_proof T pad Cf cf (a+3) (by linarith) r hr
  obtain ⟨Cfast,Ct,hCfast,hCt,mt₀,m₁₀,n₃,hGrid⟩ := regular_grid_tests T pad Cf cf (a+3) (by linarith)
  obtain ⟨Cw,hCw,mw,n₄,hWide⟩ := contact_narrow_grid T pad Cf cf (a+3) (by linarith)
  obtain ⟨Cs,hCs,n₅,hSpeed⟩ := contact_speed_grid_tests T pad Cf cf (a+3) (by linarith)
  obtain ⟨C',hC',n₆,hDet⟩ := contact_block_det T pad Cf cf hT r hr C Cr Cfast Cw Cs hC hCr hCfast hCw hCs m mw
  refine ⟨C',hC',m+mw+1,max (max (max mt mtr+1) (max 16 3+1)+1) (max 12 12+1)+1,n₁+n₂+n₃+n₄+n₅+n₆,?_⟩
  intro E hE hET N hN hN2
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by unfold eta; norm_num)
  have hC' := hClass E hE hET N (by omega) hN2
  have hR := hReg E hE hET N (by omega) hN2
  have hG := hGrid E hE hET N (by omega) hN2
  have hW := hWide E hE hET N (by omega) hN2
  have hS := hSpeed E hE hET N (by omega) hN2
  have hA := tested_and_proof hN2 (a:=a+2) (a':=a+3) (by linarith) hC' hR hp
  have hB := tested_and_proof hN2 (a:=a+2) (a':=a+3) (by linarith) hG hW hp
  have hAB := tested_and_proof hN2 (a:=a+1) (a':=a+2) (by linarith) hA hB hp
  have hS' := tested_and_proof hN2 (a:=a+1) (a':=a+3) (by linarith) hS hS hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof hN2 (a:=a) (a':=a+1) (by linarith) hAB hS' hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun l hl
  obtain ⟨⟨⟨hclass,hreg⟩,⟨hgrid,hwide⟩⟩,⟨hspeed,_⟩⟩ := hAll te hte Z hZ hPass
  have ht : te∈Icc 0 T := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te (hET ▸ hte))
  have hpos (j : ℕ) (hj : j<nSteps (innerLen T N) te) :
      let I := R.inner E Z te j
      ∀ i,i∉I.J→∀ u∈Icc I.a I.b,‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖≤Step.regErr Cr N := by
    intro I i hi u hu
    simpa [Step.from'] using ((hreg R hRun j hj).1 i hi u hu false).2
  exact hDet E hE hET N (by omega) hN2 Z te R ht hRun l hl hpos
    (fun j hj=>(hgrid j hj).1) (fun j hj=>(hgrid j hj).2.1) hwide hspeed (hclass R hRun l hl)

end ChaosF.Proofs
