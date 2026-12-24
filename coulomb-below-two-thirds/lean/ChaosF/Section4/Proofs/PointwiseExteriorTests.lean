module
public import ChaosF.Section4.Proofs.PointwiseScales
public import ChaosF.Section5.Proofs.FutureStepGrid
public import ChaosF.Section6.Proofs.TestedFamily
public import ChaosF.Section2.Proofs.ImpFinal
public import ChaosF.Setting.Sanity

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory
open scoped ENNReal

/-- Beyond the smaller cutoff all profiles give the identical
exterior kernel. This lets the test constants be chosen with one
fixed admissible profile, before E is quantified. -/
theorem pointwise_out_profile_eq {χ ζ ζ' : ℝ→ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) (hζ' : Cutoff ζ')
    {ε d : ℝ} (hε : 0<ε) (hd : 0<d) (hed : ε≤d/4) :
    outForce χ ζ ε d=outForce χ ζ' ε d := by
  funext x
  by_cases h : ‖x‖≤d/4
  · rw [xt_out_zero hχ hd h,xt_out_zero hχ hd h]
  · have he := hed.trans (le_of_not_ge h)
    rw [xt_out_factor,xt_out_factor,xt_coreForce_far hζ hε he,xt_coreForce_far hζ' hε he]

/-- Exact exterior impulse tests on both issuing arrays at every
shortened inner step. The finite grid is the same as for the endpoint
tests, but the sampling is at the issuing, not terminal, time. -/
theorem pointwise_exterior_tests (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (hT : 0<T) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ k mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      Tested (N:=N) E a mt (fun Z te=>∀ j<nSteps (innerLen T N) te,∀ back : Bool,
        let l := innerLen T N
        let s := startOf l j
        let t := endOf l te j
        let ss := if back then t else s
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^k*likelihoodScale N ∧
          ∀ i∉O,∀ v∈Icc s t,‖impulseVec (scH N) ss v
            (fun u=>outRow (outForce χ E.ζ (E.ε N) (scd N)) E.f u (fun j=>E.φ u ss (Z ss j)) univ i)‖≤
              C*logScale N^k*(scH N*a0 (scd N) N)) := by
  classical
  obtain ⟨ζ,hζ⟩ := exists_cutoff
  obtain ⟨C,hC,k,Ne,hTest⟩ := exterior_impulse_proof χ ζ hχ hζ (370559*eta) (260880*eta) exteriorExponents_inner T pad Cf cf (a+1) (by linarith)
  obtain ⟨kg,Ng,hGrid⟩ := future_inner_step_grid T hT
  obtain ⟨Nt,hTested⟩ := tested_of_family_proof a (kg+1)
  obtain ⟨Ns,hSmall⟩ := pointwise_smallness 0 0 0 0 (by norm_num) (by norm_num)
  refine ⟨C,hC,k,kg+1,max Ne (max Ng (max Nt Ns)),?_⟩
  intro E hE hET N hN h2
  obtain ⟨F,hF,hBounds,hCover⟩ := hGrid N (by omega) h2
  obtain ⟨hε,hed,hh,hd,_,_,_⟩ := hSmall N (by omega) h2 E.β hE.beta
  change E.ε N≤scd N/16 at hed
  change 0<E.ε N at hε
  have hEq := pointwise_out_profile_eq hχ hE.cut hζ hε hd (by linarith : E.ε N≤scd N/4)
  let ι := (↑F : Type)×Bool
  let s := fun p : ι=>if p.2 then p.1.val.2 else p.1.val.1
  let t := fun p : ι=>if p.2 then p.1.val.1 else p.1.val.2
  have hcard : (Fintype.card ι:ℝ)≤(N:ℝ)^(kg+1) := by
    unfold ι
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    exact mul_le_mul hF (by exact_mod_cast h2) (by norm_num) (by positivity)
  have hGood (p : ι) : ∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw E.f (s p) N) G ∧
      ∀ w∈G, ExteriorImpulseBounds (C*logScale N^k) (scH N) (scd N) (s p) (t p)
        (fun u i=>outRow (outForce χ E.ζ (E.ε N) (scd N)) E.f u (fun j=>E.φ u (s p) (w j)) univ i) := by
    have hb := hBounds p.1.val p.1.property
    have hs : s p∈Icc 0 T := by rcases p with ⟨p,b⟩; cases b <;> simp [s,Set.mem_Icc] <;> exact ⟨by linarith [hb.1,hb.2.1],by linarith [hb.2.1,hb.2.2.1]⟩
    have ht : t p∈Icc 0 T := by rcases p with ⟨p,b⟩; cases b <;> simp [t,Set.mem_Icc] <;> exact ⟨by linarith [hb.1,hb.2.1],by linarith [hb.2.1,hb.2.2.1]⟩
    have hlen : |t p-s p|≤scH N := by
      rcases p with ⟨p,b⟩
      cases b
      · simp only [s,t,Bool.false_eq_true,if_false,abs_of_nonneg (sub_nonneg.mpr hb.2.1)]; exact hb.2.2.2
      · simp only [s,t,if_true,abs_of_nonpos (sub_nonpos.mpr hb.2.1)]; linarith [hb.2.2.2]
    have hdEq : (N:ℝ)^(-(370559*eta))=scd N := by unfold scd powScale; congr 1; norm_num
    have hhEq : (N:ℝ)^(-(260880*eta))=scH N := by unfold scH powScale; congr 1; norm_num
    obtain ⟨G,hG,hProp⟩ := hTest E.β hE.beta E.f (hET ▸ hE.data) E.φ (hET ▸ hE.flow) N (by omega) h2 (s p) hs (t p) ht (hhEq.symm ▸ hlen) univ
    refine ⟨G,hG,?_⟩
    intro w hw
    rw [hEq]
    simpa only [hdEq,hhEq,Env.ε] using (hProp w hw).1
  choose G hG hProp using hGood
  have hGs (p : ι) : s p∈Icc 0 E.T ∧ SampleGood (a+1) 1 (productLaw E.f (s p) N) (G p) := by
    refine ⟨?_,hG p⟩
    rw [hET]
    have hb := hBounds p.1.val p.1.property
    rcases p with ⟨p,b⟩
    cases b <;> simp [s,Set.mem_Icc] <;> exact ⟨by linarith [hb.1,hb.2.1],by linarith [hb.2.1,hb.2.2.1]⟩
  apply hTested E N (by omega) h2 ι hcard s G hGs
  intro te hte Z hZ hPass j hj back l ss₀ to₀ ss
  have hte' : te∈obsMesh T N := by rwa [←hET]
  let p : ↑F := ⟨(ss₀,to₀),hCover te hte' j hj⟩
  have hb : 0≤ss₀ ∧ ss₀≤to₀ ∧ to₀≤T ∧ to₀-ss₀≤scH N := hBounds p.val p.property
  have hteb : to₀≤te := by unfold to₀ endOf; exact min_le_right _ _
  have hs : s (p,back)≤te := by cases back <;> simp [s,p,hteb,hb.2.1.trans hteb]
  have hh' := hProp (p,back) (Z (s (p,back))) (hPass (p,back) hs)
  obtain ⟨v,hv,_,_,O,hO,hO'⟩ := hh'
  refine ⟨O,hO,?_⟩
  intro i hi w hw
  have huI : w∈uIcc (s (p,back)) (t (p,back)) := by
    cases back <;> simp only [s,t,p,Bool.false_eq_true,if_false,if_true,uIcc_comm to₀ ss₀,uIcc_of_le hb.2.1] <;> exact hw
  exact (hv i w huI).trans (hO' i hi)

end ChaosF.Proofs
