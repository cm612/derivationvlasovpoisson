module
public import ChaosF.Section4.Proofs.ContactStepCount
public import ChaosF.Section4.Proofs.ContactStepData
public import ChaosF.Section4.Proofs.RegularComponents
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
set_option backward.isDefEq.respectTransparency false

/-- Uniform stress input at the parameters used by the contact count.
This is the exact quantifier order needed from the independent
rescaling of the signed scalar theorem. -/
def ContactUniformScalar (Cf C₀ : ℝ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
    ∀ ζ : ℝ→ℝ, Cutoff ζ → CutoffBound Cf ζ →
    ∀ (P : Work.Pars) (U : Finset (Fin N)) (γ : ℝ → Config N) (tf : ℝ),
      Work.Data ζ P (1/100000) C₀ 3 U (fun _=>0) γ tf →
      ContactScalarInput ζ P U γ tf C eta

/-- The exact contacts_with_fixed_set node, with the independently
proved uniform signed scalar work estimate supplied as an explicit
proof input. -/
theorem contacts_with_fixed_set_of_uniform (T pad Cf cf a : ℝ) (ha : 0<a) (r : RunConst) (hr : r.Pos)
    (hUniform : ContactUniformScalar Cf (2*r.C)) :
    ∃ C : ℝ,0<C ∧ ∃ m mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T →∀ N : ℕ,N₀≤N → 2≤N →
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r →
        ∀ j<nSteps (innerLen T N) te,let I := R.inner E Z te j
        ((Finset.univ.filter fun i=>i∉I.J ∧ ∃ i'∈I.J,(I.graph Z).Adj i i').card:ℝ)≤
          C*logScale N^m*pPlus (scH N) N := by
  obtain ⟨C,hC,n₀,hScalar⟩ := hUniform
  obtain ⟨Cr,hCr,mr,m₁,mt,n₁,hReg⟩ := regular_components_proof T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨Cfast,Ct,hCfast,hCt,mt₀,m₁₀,n₂,hGrid⟩ := regular_grid_tests T pad Cf cf (a+2) (by linarith)
  obtain ⟨Cw,hCw,mw,n₃,hWide⟩ := contact_wide_grid T pad Cf cf (a+2) (by linarith)
  obtain ⟨Cs,hCs,n₄,hSpeed⟩ := contact_speed_grid_tests T pad Cf cf (a+2) (by linarith)
  obtain ⟨n₅,hData⟩ := contact_step_data T pad Cf cf r hr
  obtain ⟨C',hC',n₆,hCount⟩ := contact_step_count r.CR C Cs (2*r.C) Cw Cfast mw
    hr.1 hC.le hCs.le (by linarith [hr.2.2.1]) hCw hCfast.le
  obtain ⟨n₇,hSmall⟩ := fdiff_reg_small Cr hCr.le 0
  refine ⟨C',hC',mw+13,max (max mt 16+1) (max 3 12+1)+1,n₀+n₁+n₂+n₃+n₄+n₅+n₆+n₇,?_⟩
  intro E hE hET N hN hN2
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega))
    (by unfold eta; norm_num)
  have hR := hReg E hE hET N (by omega) hN2
  have hG := hGrid E hE hET N (by omega) hN2
  have hW := hWide E hE hET N (by omega) hN2
  have hS := hSpeed E hE hET N (by omega) hN2
  have hA := tested_and_proof hN2 (a:=a+1) (a':=a+2) (by linarith) hR hG hp
  have hB := tested_and_proof hN2 (a:=a+1) (a':=a+2) (by linarith) hW hS hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof hN2 (a:=a) (a':=a+1) (by linarith) hA hB hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun j hj I
  obtain ⟨⟨hreg,hgrid⟩,⟨hwide,hspeed⟩⟩ := hAll te hte Z hZ hPass
  have hj' : j<nSteps (innerLen E.T N) te := by simpa only [hET] using hj
  have hreg' := (hreg R hRun j hj).1
  have hgrid' := hgrid j hj
  have hwide' := hwide j hj
  obtain ⟨htf0,htfh,hkl,hku,hdata,hExt⟩ := hData E hE hET N (by omega) hN2 Z te R hRun j hj'
  let P := contactRunPars E R
  let γ := fun u=>Z (I.a+u)
  let tf := I.b-I.a
  have hdata' : Work.Data E.ζ P (1/100000) (2*r.C) 3 I.J (fun _=>0) γ tf := hdata
  have hScalar' := hScalar N (by omega) hN2 E.ζ hE.cut hE.core P I.J γ tf hdata'
  have hpos' (i : Fin N) (hi : i∉I.J) (u : ℝ) (hu : u∈Icc I.a I.b) :
      ‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖ ≤ scd N/8 := by
    have h := (hreg' i hi u hu false).2
    have hs := (hSmall N (by omega) hN2).1
    simp only [pow_zero,mul_one] at hs
    exact (by simpa [Step.from'] using h : ‖(Z u i).1-((Z I.a i).1+(u-I.a)•(Z I.a i).2)‖≤Step.regErr Cr N).trans hs
  have hstart : I.a = startOf (innerLen T N) j := by
    change startOf (innerLen E.T N) j = _
    rw [hET]
  have hwide'' : ContactWideTest (Z I.a) Cw mw := by rw [hstart]; exact hwide'
  have hbox : ∀ i,‖Z I.a i‖≤(N:ℝ)^3 := by rw [hstart]; exact hgrid'.1
  have hfast : (∑ i∈regularFast (Z I.a),(1+‖(Z I.a i).2‖))≤Cfast*likelihoodScale N := by rw [hstart]; exact hgrid'.2.1
  have hFast (u : ℝ) (hu : u∈Icc 0 tf) :
      (∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(γ u i).2‖),(1+‖(γ u i).2‖))≤Cs*likelihoodScale N := by
    have ha0 : 0≤I.a := by rw [hstart]; unfold startOf innerLen outerLen blockLen; have ht := hE.data.T_pos; rw [hET] at ht; positivity
    have hbt : I.b≤te := min_le_right _ _
    have ht' : I.a+u∈Icc 0 te := ⟨by linarith [hu.1],by dsimp [tf] at hu; linarith [hu.2]⟩
    exact hspeed (I.a+u) ht'
  have hab : I.a≤I.b := sub_nonneg.mp htf0
  exact hCount N (by omega) hN2 E.β hE.beta E.ζ hE.cut P rfl rfl hku I Z hab htfh rfl hpos' hbox hfast hwide''
    hdata' hScalar' hExt hFast

end ChaosF.Proofs
