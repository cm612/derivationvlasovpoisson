module
public import ChaosF.Section4.Proofs.FrameNearInputs
public import ChaosF.Section4.Proofs.FrameNearFinish
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter Topology
open scoped Interval

set_option maxHeartbeats 750000 in
/-- Final near-work assembly: exact frozen inputs, one common tested
event and one common list on each step. -/
theorem frame_near_work_proof (hRun : FrameRunExistsStatement) (hStep : FrameStepComparisonStatement)
    (hMid : FrameMidStepStatement) (hFine : FrameFineWorkStatement) (hOmit : FrameOmittedWorkStatement)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => |∫ u in (0 : ℝ)..te, scoreSumS E.s E.f (nearK E χ N) u (Z u)| ≤ (N : ℝ) ^ (-c) * likelihoodScale N := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,fun E hE _ he=>(hT (he ▸ hE.data.T_pos)).elim⟩
  let a' := a+4
  have ha' : 0<a' := by dsimp [a']; positivity
  obtain ⟨r,hr,mtR,Nr,hR⟩ := hRun ζ hζ T pad Cf cf a' ha'
  obtain ⟨Bs,Nsm,hSm⟩ := frame_smoothed_exists_proof ζ hζ
  obtain ⟨Cs,hCs,ms,mStep,mtS,hS⟩ := hStep χ hχ T pad Cf cf a' ha' r hr
  obtain ⟨Cm,hCm,mm,mMid,mtM,hM⟩ := hMid χ hχ Bs T pad Cf cf a' ha' r hr
  obtain ⟨Cfin,hCfin,mf,mFine,mtF,hF⟩ := hFine Bs T pad Cf cf a' ha' r hr
  obtain ⟨Co,hCo,mo,mOmit,mtO,hO⟩ := hOmit ζ hζ χ hχ T pad Cf cf a' ha' r hr
  let C' := Cs+Cm+Cfin+Co
  let m' := ms+mm+mf+mo
  obtain ⟨cs,hcs,Ns,hSN⟩ := hS C' m'
  obtain ⟨cm,hcm,Nm,hMN⟩ := hM C' m'
  obtain ⟨cfin,hcfin,Nf,hFN⟩ := hF C' m'
  obtain ⟨co,hco,No,hON⟩ := hO C' m'
  let d := min cs (min cm (min cfin co))
  have hd : 0<d := lt_min hcs (lt_min hcm (lt_min hcfin hco))
  have hds : d≤cs := min_le_left _ _
  have hdm : d≤cm := (min_le_right _ _).trans (min_le_left _ _)
  have hdf : d≤cfin := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdo : d≤co := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAbs : ∀ᶠ N : ℕ in atTop,6*T+10≤(N:ℝ)^(d/2) :=
    ((tendsto_rpow_atTop (show 0<d/2 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (6*T+10))
  obtain ⟨Na,hNa⟩ := eventually_atTop.mp hAbs
  obtain ⟨Npart,hPart⟩ := partition_lengths_proof T hT
  let N₀ := Nr+Nsm+Ns+Nm+Nf+No+Na+Npart
  refine ⟨d/2,by positivity,frameFiveMt mtR mtS mtM mtF mtO,N₀,?_⟩
  intro E hE hEζ hET N hNN hN
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hL : 1≤logScale N := by
    have h4 : (4:ℝ)≤2*(N:ℝ) := by
      have hh : (2:ℝ)≤N := by exact_mod_cast hN
      linarith
    have he : Real.exp 1≤4 := by linarith [Real.exp_one_lt_d9]
    unfold logScale RepulsiveChaos.logScale
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (he.trans h4)
  obtain ⟨_,hni,hna,_,_,hI,hAvg,_,hOlen⟩ := hPart N (show Npart≤N by dsimp [N₀] at hNN; omega)
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn0 _
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn0 _
  have hερ : E.ε N≤scRho N := by
    unfold Env.ε coreRadius scRho powScale
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hb := hE.beta.1
    norm_num [eta] at *
    linarith
  have hρτ : scRho N≤scTau N := by
    unfold scRho scTau powScale
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta]
  obtain ⟨Kt,hKt0⟩ := hSm E.β hE.beta N (show Nsm≤N by dsimp [N₀] at hNN; omega) hN
  have hKt : IsSmoothed Bs (E.K N) (scRho N) Kt := by simpa [Env.K,Env.ε,hEζ] using hKt0
  have hRtest := hR E hE hEζ hET N (show Nr≤N by dsimp [N₀] at hNN; omega) hN
  have hStest := hSN E hE hET N (show Ns≤N by dsimp [N₀] at hNN; omega) hN
  obtain ⟨canon,hMtest⟩ := hMN E hE hET N (show Nm≤N by dsimp [N₀] at hNN; omega) hN Kt hKt
  have hFtest := hFN E hE hET N (show Nf≤N by dsimp [N₀] at hNN; omega) hN Kt hKt
  have hOtest := hON E hE hEζ hET N (show No≤N by dsimp [N₀] at hNN; omega) hN
  have hAll := frame_tested_five hN hRtest hStest hMtest hFtest hOtest hp
  apply frame_tested_map hAll
  intro te hte Z hZ hpass
  obtain ⟨⟨R,hRvalid⟩,hPassS,hPassM,hPassF,hPassO⟩ := hpass
  have hte' : te∈Icc 0 E.T := by
    obtain ⟨n,rfl⟩ := hte
    exact ⟨le_min hE.data.T_pos.le (by positivity),min_le_left _ _⟩
  let P := fun t=>pairSum (canon t (Z t)) (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) (Z t)
  let l := innerLen E.T N
  let p := likelihoodScale N
  let Λs := Cs*logScale N^ms
  let Λm := Cm*logScale N^mm
  let Λf := Cfin*logScale N^mf
  let Λo := Co*logScale N^mo
  let Λ := C'*logScale N^m'
  let es := (N:ℝ)^(-cs)*(p*scH N)
  let em := (N:ℝ)^(-cm)*(p*scH N)
  let ef := (N:ℝ)^(-cfin)*(p*scTau N)
  let eo := (N:ℝ)^(-co)*p
  have hI' := hET.symm ▸ hI
  have hAvg' := hET.symm ▸ hAvg
  have hOlen' := hET.symm ▸ hOlen
  have hni' := hET.symm ▸ hni
  have hna' := hET.symm ▸ hna
  have hΛ : (Λs+Λm)+(Λf+Λo)≤Λ :=
    frame_list_log_allowance hL hCs.le hCm.le hCfin.le hCo.le ms mm mf mo
  have hStepOut (j : ℕ) (hj : j<nSteps l te) : let I := R.inner E Z te j
      ∃ S : Finset (Fin N), I.IsList Z Λs mStep S ∧ ∀ S'⊆S,I.IsList Z Λ mStep S'→
        |I.work E (nearK E χ N) S' Z-I.work E (nearK E χ N) S' (I.ref E Z false)|≤es := by
    obtain ⟨S,hS,hcmp⟩ := hPassS R hRvalid j (by simpa [l,hET] using hj)
    exact ⟨S,hS,(hcmp false).2.2⟩
  obtain ⟨hP0,hPt,hMidOut⟩ := hPassM R hRvalid
  have hMidOut' (j : ℕ) (hj : j<nSteps l te) : let I := R.inner E Z te j
      ∃ S : Finset (Fin N), I.IsList Z Λm mMid S ∧ ∀ S'⊆S,I.IsList Z Λ mMid S'→
        |I.work E (midK χ Kt N) S' (I.ref E Z false)-(P I.a-P I.b)|≤em :=
    hMidOut j (by simpa [l,hET] using hj)
  have hFineOut := hPassF R hRvalid
  rw [←hET] at hFineOut
  obtain ⟨So,hSo,hOout⟩ := hPassO R hRvalid
  rw [←hET] at hSo hOout
  have hOmitOut : ∃ S : ℕ→Finset (Fin N), (∀ j<nSteps l te,(R.inner E Z te j).IsList Z Λo mOmit (S j)) ∧
      ∀ S' : ℕ→Finset (Fin N), (∀ j<nSteps l te,S' j⊆S j ∧ (R.inner E Z te j).IsList Z Λ mOmit (S' j)) →
        |(∫ u in (0:ℝ)..te,scoreSumS E.s E.f (nearK E χ N) u (Z u))-∑ j∈Finset.range (nSteps l te),(R.inner E Z te j).work E (nearK E χ N) (S' j) Z|≤eo :=
    ⟨So,hSo,fun S' h=> (hOout S' h).1⟩
  have hAssembly := frame_near_assemble hE hχ hN hKt hε hρ hερ hρτ Z te hte' R hI' hAvg' hOlen' hni' hna'
    hΛ P es em ef eo hStepOut hMidOut' hFineOut hOmitOut
  have hcounts := frame_near_partition_counts hN hte' hI' hAvg' hOlen' hni' hna'
  have hAbsN : 6*E.T+10≤(N:ℝ)^(d/2) := by rw [hET]; exact hNa N (show Na≤N by dsimp [N₀] at hNN; omega)
  exact frame_near_finish_bound hN hE.data.T_pos.le (zero_le_one.trans hp)
    (Real.rpow_nonneg hn0.le _) (Real.rpow_nonneg hn0.le _)
    hds hdm hdf hdo hAbsN _ _ hcounts.1 hcounts.2.1 _ _ _ hP0 hPt hAssembly

end ChaosF.Proofs
