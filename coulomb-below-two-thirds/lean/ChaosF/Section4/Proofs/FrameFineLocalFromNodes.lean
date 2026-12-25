module
public import ChaosF.Section4.Proofs.FrameFineRawEvents
public import ChaosF.Section4.Proofs.FrameFineFinal
public import ChaosF.Section6.Proofs.Fixed
public import ChaosF.Section6.Proofs.Fixed2
public import ChaosF.Section6.Proofs.PiAdd

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
/-- Assemble the fine-work predictor certificates from the actual frozen
Section 6 nodes. The three marker events and the restart/current tests
are intersected at a larger likelihood exponent before choosing lists. -/
theorem frame_fine_local_of_nodes
    (hMarkerO : FrameFineMarkerOuterInput) (hMarkerI : FrameFineMarkerInnerInput)
    (hOuter : FrameFineOuterRestartInput) (hInner : FrameFineInnerRestartInput)
    (hCurrent : FrameFineCurrentInput) (hInitial : FrameFineInitialInput) :
    FrameFineLocalInput := by
  intro Bs T pad Cf cf a ha r hr
  by_cases hT : 0 < T
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,1,one_pos,one_pos,0,0,
      fun E hE hET =>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  obtain ⟨P,hP⟩ := exists_prof_proof
  obtain ⟨Br,hBr⟩ := exists_trunc_proof
  let B := fun j => max (Bs j) (Br j)
  obtain ⟨Ao,hAo,ho⟩ := hOuter P hP B T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨Ai,hAi,hi⟩ := hInner P hP B T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨Ac,hAc,hcur⟩ := hCurrent P hP B T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨Am,hAm,hm⟩ := frame_fine_marker_tests P hP B T pad Cf cf hT hMarkerO hMarkerI hInitial
  let A := max (max Ao Ai) (max Ac Am)
  have hao : Ao ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hai : Ai ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hac : Ac ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have ham : Am ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨mo,ho⟩ := ho A hao
  obtain ⟨mi,hi⟩ := hi A hai
  obtain ⟨mc,hcur⟩ := hcur A hac
  obtain ⟨mm,hm⟩ := hm A ham
  let m₀ := mo+mi+mc+mm
  obtain ⟨Cout,cout,hCout,hcout,mout,mtout,no,hOut'⟩ := ho m₀ (by dsimp [m₀]; omega)
  obtain ⟨Cin,cin,hCin,hcin,mIn,mtin,ni,hIn'⟩ := hi m₀ (by dsimp [m₀]; omega)
  obtain ⟨C,hC,m,m₁,mtcur,hCur'⟩ := hcur m₀ (by dsimp [m₀]; omega)
  obtain ⟨co,ci,cp,hco,hci,hcp,nm,hMark'⟩ := hm m₀ (by dsimp [m₀]; omega) (a+2) (by linarith)
  obtain ⟨np,hPi⟩ := pi_add_proof P hP B T pad Cf cf
  obtain ⟨nl,hpart⟩ := partition_lengths_proof T hT
  refine ⟨C,hC,m,m₁,max (max mtout mtin+1) (max mtcur 18+1)+1,?_⟩
  intro C' m'
  obtain ⟨Ccur,ccur,hCcur,hccur,mcur,nc,hCurrent'⟩ := hCur' C' m'
  let Cl := Cout+Cin+Ccur+1
  let ml := mout+mIn+mcur
  let d := min (min co ci) (min cp (min cout (min cin ccur)))
  have hd : 0 < d := lt_min (lt_min hco hci) (lt_min hcp (lt_min hcout (lt_min hcin hccur)))
  obtain ⟨c,hc,nPow,hPow⟩ := frame_fine_two_power 4 0 d d (by norm_num) (by norm_num) hd hd
  refine ⟨Cl,c,by dsimp [Cl]; positivity,hc,ml,no+ni+nc+nm+np+nl+nPow,?_⟩
  intro E hE hET N hN h2 Kt hKt
  obtain ⟨KR,hKR⟩ := hBr (scRf N) (by unfold scRf powScale; positivity)
  have hKt' := frame_fine_smoothed_mono (B':=B) (by unfold scRho powScale; positivity) hKt (fun j=>le_max_left _ _)
  have hKR' := frame_fine_trunc_mono (B':=B) (by unfold scRf powScale; positivity) hKR (fun j=>le_max_right _ _)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have h₁ := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith)
    (hOut' E hE hET N (by omega) h2 Kt KR hKt' hKR') (hIn' E hE hET N (by omega) h2 Kt KR hKt' hKR') hp
  have h₂ := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith)
    (hCurrent' E hE hET N (by omega) h2 Kt KR hKt' hKR') (hMark' E hE hET N (by omega) h2 Kt KR hKt' hKR') hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof h2 (a:=a) (a':=a+1) (by linarith) h₁ h₂ hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hR
  obtain ⟨⟨hO,hI⟩,⟨hCtest,hM⟩⟩ := hAll te hte Z hZ hPass
  let S := fun j => if hj : j<nSteps (innerLen T N) te then Classical.choose (hCtest R hR j hj) else ∅
  have hS (j : ℕ) (hj : j<nSteps (innerLen T N) te) : (R.inner E Z te j).IsList Z (C*logScale N^m) m₁ (S j) := by
    unfold S
    rw [dif_pos hj]
    exact (Classical.choose_spec (hCtest R hR j hj)).1
  refine ⟨S,hS,?_⟩
  intro S' hsub g
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hw (x ce : ℝ) (he : d≤ce) (hx : 0≤x) : (N:ℝ)^(-ce)*x≤(N:ℝ)^(-d)*x :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hx
  have hdo : d≤co := (min_le_left _ _).trans (min_le_left _ _)
  have hdi : d≤ci := (min_le_left _ _).trans (min_le_right _ _)
  have hdp : d≤cp := (min_le_right _ _).trans (min_le_left _ _)
  have hdout : d≤cout := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdin : d≤cin := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdcur : d≤ccur := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hi0 : 0≤likelihoodScale N*scH N := by unfold likelihoodScale scH powScale; positivity
  have ho0 : 0≤likelihoodScale N*sch1 N := by unfold likelihoodScale sch1 powScale; positivity
  have ht0 : 0≤likelihoodScale N*scTau N := by unfold likelihoodScale scTau powScale; positivity
  have hEvents : FrameFineRawEvents R E Kt KR P A m₀ Z te S' (Cout*logScale N^mout)
      (Cin*logScale N^mIn) (Ccur*logScale N^mcur) d := by
    refine ⟨?_,?_,?_,?_⟩
    · intro j hj
      have hm := hM j (by simpa only [hET] using hj)
      simp only [FrameFineOuterMarkerAt,FrameFineInnerMarkerAt,FrameFineInitialAt] at hm ⊢
      obtain ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅⟩,h₆⟩ := hm
      simpa only [hET] using And.intro
        (And.intro (h₁.trans (hw _ _ hdo ho0)) (And.intro (h₂.trans (hw _ _ hdo ho0)) (h₃.trans (hw _ _ hdo ht0))))
        (And.intro (And.intro (h₄.trans (hw _ _ hdi hi0)) (h₅.trans (hw _ _ hdi hi0))) (h₆.trans (hw _ _ hdp ht0)))
    · intro jo hjo
      have h := hO R hR jo (by simpa only [hET] using hjo)
      simpa only [hET,frameFinePred] using h.trans (add_le_add le_rfl (hw _ _ hdout ho0))
    · intro j hj
      have h := hI R hR j (by simpa only [hET] using hj)
      simpa only [hET,frameFinePred] using h.trans (add_le_add le_rfl (hw _ _ hdin hi0))
    · intro j hj
      have hj' : j<nSteps (innerLen T N) te := by simpa only [hET] using hj
      have h := (Classical.choose_spec (hCtest R hR j hj')).2 (S' j)
        (by have h := (hsub j hj').1; simpa only [S,dif_pos hj'] using h) (hsub j hj').2
      simpa only [hET,frameFinePred,frameFineWorkAt] using h.trans (add_le_add le_rfl (hw _ _ hdcur hi0))
  have hL := mid_logScale_one_le N h2
  have hΛo : Cout*logScale N^mout≤Cl*logScale N^ml := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mout≤ml by dsimp [ml]; omega)) hCout.le
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [Cl]; linarith) (by positivity))
  have hΛi : Cin*logScale N^mIn+Ccur*logScale N^mcur≤Cl*logScale N^ml := by
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mIn≤ml by dsimp [ml]; omega)) hCin.le
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mcur≤ml by dsimp [ml]; omega)) hCcur.le
    calc
      _ ≤ Cin*logScale N^ml+Ccur*logScale N^ml := add_le_add h₁ h₂
      _ = (Cin+Ccur)*logScale N^ml := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [Cl]; linarith) (by positivity)
  have hPow' : 4*(N:ℝ)^(-d)≤(N:ℝ)^(-c) := by simpa using hPow N (by omega) h2
  have hte' : te∈Icc 0 T := fdiff_obs_inTime T h2 hT te (fdiff_obs_mem T h2 hT te (by simpa only [hET] using hte))
  obtain ⟨hno,hni,hna,hBlen,hOlen,hIlen,hAlen,hpart₁,hpart₂⟩ := hpart N (by omega)
  have hAdd (F : Pred) (s : ℝ) (hs : F.Setup s P B E.T pad Cf cf N) (Y : Config N) (Em : ℝ→ℝ)
      (x y z : ℝ) (hx : s≤x) (hxy : x≤y) (hyz : y≤z) (hz : z≤F.θ) :
      frameFinePi F A m₀ s Y Em (Icc x z)=frameFinePi F A m₀ s Y Em (Icc x y)+frameFinePi F A m₀ s Y Em (Icc y z) :=
    (hPi F N s (by omega) (by simpa only [hET] using hs) Y Em (F.canon s Y A m₀)).1 x y z hx hxy hyz hz
  have hc' := frame_fine_cert_from_events R E Kt KR P B A m₀ Z te S'
    _ _ _ _ d c hE h2 (by simpa only [hET] using hte') hKt' hKR'
    (by simpa only [hET]) (by simpa only [hET]) (by simpa only [hET]) (by simpa only [hET])
    (by simpa only [hET]) (by simpa only [hET]) hΛo hΛi hPow' hAdd hEvents
  have hIpos : 0< innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hIlen.1
  have hOpos : 0<outerLen T N := (by unfold sch1 powScale; positivity : 0<sch1 N/2).trans_le hOlen.1
  exact frame_fine_local_to_restart R E Kt KR P A m₀ Z te hte'.1 S' _ c
    (by simpa only [hET]) (by simpa only [hET]) (by simpa only [hET]) (by simpa only [hET])
    (by simpa only [hET]) hc' g
end ChaosF.Proofs
