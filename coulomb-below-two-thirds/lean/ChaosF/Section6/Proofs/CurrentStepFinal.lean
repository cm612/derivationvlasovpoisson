module
public import ChaosF.Section6.Proofs.CurrentFixedTests
public import ChaosF.Section6.Proofs.CurrentBudgetDom
public import ChaosF.Section4.Proofs.FrameFineGrid
public import ChaosF.Section4.Proofs.FrameFineNodeInputs
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.Proofs.FrameNearLists
public import ChaosF.Section7.Proofs.CurProjectionEnv
public import ChaosF.Section6.Proofs.PairCapKernel
public import ChaosF.Section6.Proofs.Fixed
public import ChaosF.Gen.EnvVel
public import ChaosF.Section6.Proofs.VelBridge

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S4 ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

/-- Exact inner_step_list input, used before the further list constants. -/
def CurrentStepListInput : Prop :=
  ∀ (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∃ m m₁ mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      Tested (N:=N) E a mt fun Z te=>∀ R : Run N,R.Valid E Z te pad Cf cf r→∀ j < nSteps (innerLen T N) te,
        ∃ S₀ : Finset (Fin N),StepList (R.inner E Z te j) E χ Z c (C*logScale N^m) m₁ S₀

/-- Continuity of the unweighted reference integrand along the
Vlasov paths. The fixed coefficient cutoff is inserted only after
this fact, so the slow subtraction is justified by integrability. -/
theorem current_raw_integrable {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (i j : Fin N) :
    IntervalIntegrable (currentRaw F L.I.a Z i j) volume L.I.a L.I.b := by
  have ha : 0≤L.I.a := hF.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hwin : Icc L.I.a L.I.b⊆paddedWindow F.E.T pad := by
    intro t ht
    exact ⟨by linarith [ha,ht.1,hF.env.data.pad_pos],by linarith [hb,ht.2,hF.env.data.pad_pos]⟩
  have hwa := hwin (show L.I.a∈Icc L.I.a L.I.b from ⟨le_rfl,hL.order⟩)
  have hpath (k : Fin N) : ContinuousOn (F.path L.I.a Z k) (Icc L.I.a L.I.b) := by
    intro t ht
    exact (hF.env.flow.deriv L.I.a hwa t (hwin ht) _).continuousAt.continuousWithinAt
  have hscore (k : Fin N) : ContinuousOn (fun t=>F.E.s t (F.path L.I.a Z k t)) (Icc L.I.a L.I.b) :=
    (hF.env.vel.cont).comp
      (continuousOn_id.prodMk (hpath k)) (fun t ht=>⟨hwin ht,Set.mem_univ _⟩)
  obtain ⟨hKc,_,_,_,_,_⟩ := cur_env_fine_facts hF.env hF.two hF.ok.smoothed
    (fun _ _ hζ hε=>⟨pi_core_continuous hζ hε,cap_core_bound hζ hε⟩)
  have hraw : ContinuousOn (currentRaw F L.I.a Z i j) (Icc L.I.a L.I.b) := by
    unfold currentRaw Pred.rel
    simp only [Prod.fst_sub]
    exact (hKc.comp_continuousOn ((hpath i).fst.sub (hpath j).fst)).inner ((hscore i).sub (hscore j))
  exact hraw.intervalIntegrable_of_Icc hL.order

set_option maxHeartbeats 700000 in
/-- Closing assembly for the exact current_step statement (the
predictor sum PiC is definitionally the same Pi on canon). The
protected signed companion is a target to be proved by the
cur_signed construction, not an added frozen hypothesis. -/
theorem current_step_proof
    (hListInput : CurrentStepListInput) (hShift : CurrentShiftInput)
    (hSigned : CurrentProtectedSignedInput) (hSlow : CurrentSlowInput)
    (hAnn : CurrentAnnulusInput) (hCap : CurrentCapInput) :
    FrameFineCurrentInput := by
  intro P hP Bs T pad Cf cf a ha r hr
  by_cases hT : 0 < T
  swap
  · exact ⟨20,le_rfl,fun _ _=>⟨0,fun _ _=>⟨1,one_pos,0,0,0,fun _ _=>⟨1,1,one_pos,one_pos,
        0,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩⟩⟩
  let χ := P.φ
  have hχ : RadialCutoff χ := hP.φ
  obtain ⟨c₀,C₀,hc₀,hC₀,m₀,mPhys,mt₀,n₀,hList⟩ :=
    hListInput χ hχ T pad Cf cf (a+1) (by linarith) r hr
  let Cl := max 1 C₀
  have hCl : 1≤Cl := le_max_left _ _
  refine ⟨20,le_rfl,?_⟩
  intro A hA
  obtain ⟨mc₀,hmc₀⟩ := current_fixed_tests P hP Bs T pad Cf cf χ hχ A hA (a+2)
    (by linarith) Cl m₀ hShift hSigned hSlow hAnn
  refine ⟨mc₀,?_⟩
  intro mc hmc
  obtain ⟨Ct,ct,hCt,hct,mt,nt,hTest⟩ := hmc₀ mc hmc
  obtain ⟨Kp,hKp,np,hPair⟩ := pair_cap_proof P hP Bs T pad Cf cf A hA mc
  obtain ⟨Kv,hKv,nv,hVcap⟩ := current_vlasov_cap_from_node hCap P Bs T pad Cf cf hP χ hχ
  obtain ⟨cp,hcp,nproj,hProj⟩ := cur_projection_env_proof Bs pad Cf cf
    (fun _ _ hζ hε=>⟨pi_core_continuous hζ hε,cap_core_bound hζ hε⟩)
  obtain ⟨nr,hradius⟩ := current_small_radius
  obtain ⟨nl,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨ng,hGrid⟩ := frame_fine_grid_lift T (a+1) hT
  let Cret := C₀+(mPhys:ℝ)*Ct+1
  let mret := m₀+mt
  refine ⟨Cret,by dsimp [Cret]; positivity,mret,mPhys,max mt₀ 16+1,?_⟩
  intro C' m'
  let K := Kp+(mPhys:ℝ)*Kv+2*Ct+1
  let B := max 0 C'+C₀+3*Ct+Ct*C₀+1
  let C₁ := K*B
  let m₃ := mt+(m'+m₀+mt)
  have hC₁ : 0 < C₁ := by dsimp [C₁,K,B]; positivity
  obtain ⟨c,hc,nPow,hPow⟩ := frame_fine_two_power 3 1 ct cp (by norm_num) one_pos.le hct hcp
  refine ⟨C₁,c,hC₁,hc,m₃,n₀+nt+np+nv+nproj+nr+nl+ng+nPow,?_⟩
  intro E hE hET N hN h2 Kt KR hKt hKR
  obtain ⟨hno,hni,hna,hBlen,hOlen,hIlen,hAlen,hpart₁,hpart₂⟩ := hpart N (by omega)
  have hL := mid_logScale_one_le N h2
  have hL0 : 0≤logScale N := by linarith
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hΛ : 1≤Cl*logScale N^m₀ := one_le_mul_of_one_le_of_one_le hCl (one_le_pow₀ hL)
  let F := fun te j=>frameFinePred E Kt KR P T N te (j/nInner T N/nAvg T N)
  let L := fun te j=>currentGridRestart T N te j
  let Q := fun te j X=>CurrentPointData (F te j) (L te j) χ X A mc (Cl*logScale N^m₀)
    (Ct*logScale N^mt) (Ct*logScale N^mt) (Ct*logScale N^mt) (Ct*logScale N^mt)
    (tiny (L te j) ct) (tiny (L te j) ct) (tiny (L te j) ct)
  have hGeom (te : ℝ) (hte : te∈Icc 0 T) (j : ℕ) (hj : j < nSteps (innerLen T N) te) :
      (F te j).Setup (L te j).I.a P Bs T pad Cf cf N ∧ (L te j).InnerL ∧ (L te j).Ok (F te j) (Cl*logScale N^m₀) :=
    current_grid_restart_ok E Kt KR P Bs T pad Cf cf te (Cl*logScale N^m₀) hE hET h2 hte hΛ hKt hKR
      hni hna hIlen hOlen hAlen hpart₂ j hj
  have hFixed (te : ℝ) (hte : te∈Icc 0 T) (j : ℕ) (hj : j < nSteps (innerLen T N) te) :
      (L te j).I.a∈Icc 0 te ∧ ∃ G : Set (Config N),SampleGood ((a+1)+1) 1 (productLaw E.f (L te j).I.a N) G ∧ ∀ X∈G,Q te j X := by
    obtain ⟨hs,hi,ho⟩ := hGeom te hte j hj
    have hθ : (F te j).θ≤te := by unfold F frameFinePred endOf; exact min_le_right _ _
    refine ⟨⟨hs.ok.start.trans hs.mem.1,hs.mem.2.trans hθ⟩,?_⟩
    have hEnv : (F te j).E=E := rfl
    simpa only [Q,hEnv,show (a+1)+1=a+2 from by ring] using hTest (F te j) N (L te j) (by omega) h2 hs ho hi
  have hTests := hGrid E hET N (by omega) h2 hIlen.1 (fun te j=>(L te j).I.a) Q hFixed
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof h2 (a:=a) (a':=a+1) (by linarith)
    (hList E hE hET N (by omega) h2) hTests hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun j hj I F'
  obtain ⟨hStep,hTest'⟩ := hAll te hte Z hZ hPass
  obtain ⟨S₀,hS₀⟩ := hStep R hRun j hj
  have hte' : te∈Icc 0 T := fdiff_obs_inTime T h2 hT te (fdiff_obs_mem T h2 hT te (by simpa only [hET] using hte))
  obtain ⟨hs,hInner,hOk⟩ := hGeom te hte' j hj
  let L' := L te j
  have hFa : F'=F te j := rfl
  have hFEnv : F'.E=E := rfl
  have hFKt : F'.Kt=Kt := rfl
  have ha' : I.a=L'.I.a := by simp [I,L',L,currentGridRestart,Run.inner,Run.bare,hET]
  have hb' : I.b=L'.I.b := by simp [I,L',L,currentGridRestart,Run.inner,Run.bare,hET]
  have hh' : I.h=L'.I.h := rfl
  have hd' : I.d=L'.I.d := rfl
  have hh : 0 < I.h := by change 0 < scH N; unfold scH powScale; positivity
  have ht : I.a≤I.b := by rw [ha',hb']; exact hOk.order
  have hP : likelihoodScale N≤I.P := by
    change likelihoodScale N≤likelihoodScale N+((I.touched Z).card:ℝ)
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hP0 : 0≤I.P := (show 0≤likelihoodScale N by linarith).trans hP
  have hss : 0≤sStar2 F'.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  have hR : 20*scRf N≤I.d/2 := hradius N (by omega) h2
  have hΛ₀ : 0≤C₀*logScale N^m₀ := mul_nonneg hC₀.le (pow_nonneg hL0 _)
  have hΛ₁ : C₀*logScale N^m₀≤Cl*logScale N^m₀ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hL0 _)
  have hData : CurrentPointData F' L' χ (Z I.a) A mc (Cl*logScale N^m₀)
      (Ct*logScale N^mt) (Ct*logScale N^mt) (Ct*logScale N^mt) (Ct*logScale N^mt)
      (tiny L' ct) (tiny L' ct) (tiny L' ct) := by
    simpa only [Q,hFa,ha',L'] using hTest' j hj
  have hF' : F'.Setup L'.I.a P Bs T pad Cf cf N := by simpa only [hFa,L'] using hs
  have hOk' : L'.Ok F' (Cl*logScale N^m₀) := by simpa only [hFa,L'] using hOk
  have hInner' : L'.InnerL := hInner
  have hPair' (D : Finset (Fin N)) :=
    (hPair F' N L'.I.a (by omega) hF' (Z I.a) (fun _=>0)
      (fun _=>⟨le_rfl,zero_le_one⟩) L'.I.a L'.I.b le_rfl hOk'.order
      (hOk'.suffix.trans hOk'.stop) D).2
  have hVcap' := hVcap F' N L' (Cl*logScale N^m₀) (by omega) hF' hOk' hInner' (Z I.a)
  have hRaw (i j' : Fin N) := current_raw_integrable F' L' (Z I.a) P Bs T pad Cf cf _ hF' hOk' i j'
  have hProj' (B' : Finset (Fin N)) :
      |I.work F'.E (fineK F'.E F'.Kt N) B' (I.ref F'.E Z false)-frameFinePairs B' (currentFullWeight F' L' (Z I.a))|≤tiny L' cp := by
    have h := hProj E hE N (by omega) h2 Kt hKt I.a I.b I.h
      (hF'.ok.start.trans (ha'.symm ▸ hOk'.start)) ht
      (hb'.symm ▸ (hOk'.suffix.trans (hOk'.stop.trans hF'.ok.stop)))
      (by rw [ha',hb',hh']; exact hOk'.len) (Z I.a) B'
    have href : I.ref E Z false=(fun u i=>E.φ u I.a (Z I.a i)) := by
      funext u i
      rfl
    simp only [hFEnv,hFKt,Step.work_eq_vel,href,ha',hb',hh',frameFinePairs,
      currentFullWeight,currentRaw,Pred.rel,Pred.path,Prod.fst_sub,tiny]
    simpa only [ha',hb',hh'] using h
  obtain ⟨S,hS,hSList,hComp⟩ := current_point_assembly F' L' I χ Z A mc mPhys c₀
    (C₀*logScale N^m₀) (Cl*logScale N^m₀)
    (Ct*logScale N^mt) (Ct*logScale N^mt) (Ct*logScale N^mt) (Ct*logScale N^mt)
    Kp Kv (tiny L' ct) (tiny L' ct) (tiny L' ct) (tiny L' cp) S₀
    hF'.ok.smoothed h2 hF'.env.beta ha' hb' hh' hd' hh ht hR hP hΛ₀ hΛ₁
    (by positivity) (by positivity) (by positivity) (by positivity) hKp.le hKv.le
    (by simpa only [I,F'] using hS₀) hData hPair' hVcap' hRaw hProj'
  have hSList' := frame_list_mono hP0
    (current_list_budget_dom (logScale N) C₀ Ct hL hC₀.le hCt.le m₀ mt mPhys) (le_refl _) hSList
  refine ⟨S,hSList',?_⟩
  intro S' hsub had
  have hcmp := hComp S' hsub (C'*logScale N^m') had
  have hbudget := current_point_budget_dom (logScale N) C₀ Ct Kp Kv C' I.P (sStar2 F'.E N)
    hL hC₀.le hCt.le hKp.le hKv.le hP0 hss m₀ mt m' mPhys
  have herr : tiny L' ct+tiny L' ct+tiny L' ct+tiny L' cp≤(N:ℝ)^(-c)*(likelihoodScale N*scH N) := by
    have h := mul_le_mul_of_nonneg_right (hPow N (by omega) h2) (show 0≤likelihoodScale N*scH N by unfold likelihoodScale scH powScale; positivity)
    unfold tiny
    rw [hInner'.1] 
    nlinarith only [h]
  -- The charges share the factor P*s_*²; the three local tests and
  -- the deterministic projection estimate share the factor p*h.
  have hFinal := hcmp.trans (by
    change _ ≤ (C₁*logScale N^m₃)*(I.P*sStar2 E N)+(N:ℝ)^(-c)*(likelihoodScale N*scH N)
    have hbudget' : (Kp+(mPhys:ℝ)*Kv+2*(Ct*logScale N^mt))*
        (C'*logScale N^m'+Ct*logScale N^mt+C₀*logScale N^m₀+
          Ct*logScale N^mt*(1+C₀*logScale N^m₀)+Ct*logScale N^mt)*I.P*sStar2 E N ≤
      (C₁*logScale N^m₃)*(I.P*sStar2 E N) := hbudget
    nlinarith only [hbudget',herr])
  simpa only [frameFinePi,hFEnv,hFKt,ha',hb'] using hFinal

end ChaosF.Proofs
