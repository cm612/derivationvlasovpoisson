module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FrameOmitInputs
public import ChaosF.Section4.Proofs.FrameOmitStepIntegral
public import ChaosF.Section4.Proofs.FrameOmitProjectionBudget
public import ChaosF.Section4.Proofs.FrameOmitSums
public import ChaosF.Section4.Proofs.FrameOmitBudget
public import ChaosF.Section4.Proofs.FrameStepInputs
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.Proofs.FrameFinePower
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime
public import ChaosF.Gen.KernelShell

@[expose] public section
namespace ChaosF.Proofs
open Finset Set Classical MeasureTheory ChaosF.S9

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem frame_omitted_work_proof
    (hContact : FrameContactListsInput) (hProj : FrameOmitProjectionInput) (hFar : FrameOmitFarInput)
    (hMixed : FrameOmitMixedInput) (hReg : FrameOmitRegularUniformInput) (hInner : FrameOmitInnerInput)
    (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
        ∃ S : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, (R.inner E Z te j).IsList Z (C * logScale N ^ m) m₁ (S j)) ∧
          ∀ S' : ℕ → Finset (Fin N), (∀ j < nSteps (innerLen T N) te, S' j ⊆ S j ∧ (R.inner E Z te j).IsList Z (C' * logScale N ^ m') m₁ (S' j)) →
            |(∫ u in (0 : ℝ)..te, scoreSumS E.s E.f (nearK E χ N) u (Z u)) - ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (R.inner E Z te j).work E (nearK E χ N) (S' j) Z| ≤
              (N : ℝ) ^ (-c) * likelihoodScale N ∧
            ∑ j ∈ Finset.range (nSteps (innerLen T N) te), (let I := R.inner E Z te j
              ∫ u in I.a..I.b, ∑ i ∈ (S' j)ᶜ, ∑ i' ∈ (S' j)ᶜ.filter (fun i' => i < i' ∧ ‖(Z u i).1 - (Z u i').1‖ < I.d ∧ ¬ (i ∈ I.J ∧ i' ∈ I.J)),
                charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖ * min 1 (‖(Z u i).1 - (Z u i').1‖ + ‖(Z u i).2 - (Z u i').2‖)) ≤ (N : ℝ) ^ (-c) * likelihoodScale N := by
  by_cases hT : 0 < T
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE _ hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  obtain ⟨C,hC,m,m₁,mtC,nC,hCtest⟩ := hContact T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨Cp,hCp,np,hP⟩ := hProj χ hχ T pad Cf cf
  obtain ⟨Cfar,hCfar,mfar,mtF,nF,hFtest⟩ := hFar T pad Cf cf (a+2) (by linarith)
  obtain ⟨cm,hcm,nm,hM⟩ := hMixed T pad Cf cf r hr
  obtain ⟨ci,hci,mtI,ni,hItest⟩ := hInner ζ hζ T pad Cf cf (a+2) (by linarith) r hr
  obtain ⟨mtR,hRtest⟩ := hReg T pad Cf cf (a+2) (by linarith) r hr m₁
  let Cs₀ := 2*|Cf|+1
  let Cs := max 1 Cs₀
  have hCs : 1≤Cs := le_max_left _ _
  obtain ⟨nl,hpart⟩ := partition_lengths_proof T hT
  refine ⟨C,hC,m,m₁,max (max mtC mtF+1) (max mtI mtR+1)+1,?_⟩
  intro C' m'
  obtain ⟨cr,hcr,nr,hReg'⟩ := hRtest C' m'
  let K := (1+C)*(3*Cp*(2*C+7*max 0 C')+12*Cs*max 0 C'*Cfar)
  let M := m+m+m'+mfar+2
  have hK : 0≤K := by dsimp [K]; positivity
  obtain ⟨nb,hbudget⟩ := frame_omit_log_absorb (2*(T+1)*K) (by positivity) M
  let d := min (40000*eta) (min cm (min cr ci))
  have hd : 0 < d := lt_min (by norm_num [eta]) (lt_min hcm (lt_min hcr hci))
  let A := 2+Cs*(2*(T+1)+1)
  obtain ⟨c,hc,nPow,hPow⟩ := frame_fine_two_power A 0 d d (by dsimp [A]; positivity) (by norm_num) hd hd
  refine ⟨c,hc,nC+np+nF+nm+ni+nr+nl+nb+nPow,?_⟩
  intro E hE hEζ hET N hN h2
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hp0 : 0≤likelihoodScale N := by linarith
  have hL : 1≤logScale N := RepulsiveChaos.StepRest.step_logScale_one_le h2
  have hL0 : 0≤logScale N := by linarith
  obtain ⟨hno,hni,hna,hBlen,hOlen,hIlen,hAlen,hpart₁,hpart₂⟩ := hpart N (by omega)
  obtain ⟨hdm,hdmτ,hdτ,hmesh,hsmall₁,hsmall₂⟩ := frame_omit_scales N h2
  have hτ : 0 < scTau N := by unfold scTau powScale; positivity
  have hh : 0 < scH N := by unfold scH powScale; positivity
  have hH : 0 < scBigH N := by unfold scBigH powScale; positivity
  have hh1 : scH N≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤N by omega)) (by norm_num [scH,powScale,eta])
  have hH1 : scBigH N≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤N by omega)) (by norm_num [scBigH,powScale,eta])
  have hlen : 0 < innerLen T N := (half_pos hh).trans_le hIlen.1
  have hBpos : 0 < blockLen T N := (half_pos hH).trans_le hBlen.1
  have hTests₁ := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith)
    (hCtest E hE hET N (by omega) h2) (hFtest E hE hET N (by omega) h2) hp
  have hTests₂ := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith)
    (hItest E hE hEζ hET N (by omega) h2) (hReg' E hE hET N (by omega) h2) hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof h2 (a:=a) (a':=a+1) (by linarith) hTests₁ hTests₂ hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun
  obtain ⟨⟨hContact',hFar'⟩,⟨hInner',hRegular'⟩⟩ := hAll te hte Z hZ hPass
  let S := fun j=>if hj : j < nSteps (innerLen T N) te then Classical.choose ((hContact' R hRun j hj).2.2.2) else ∅
  have hS₀ (j : ℕ) (hj : j < nSteps (innerLen T N) te) :=
    Classical.choose_spec ((hContact' R hRun j hj).2.2.2)
  have hS (j : ℕ) (hj : j < nSteps (innerLen T N) te) : (R.inner E Z te j).IsContactList E Z (Step.regErr C N) (C*logScale N^m) m₁ (S j) := by
    simp only [S,dif_pos hj]
    exact hS₀ j hj
  refine ⟨S,fun j hj=>(hS j hj).list,?_⟩
  intro S' hsub
  let n := nSteps (innerLen T N) te
  let I := fun j=>R.inner E Z te j
  let Full := fun j=>∫ u in (I j).a..(I j).b,scoreSumS E.s E.f (nearK E χ N) u (Z u)
  let Kept := fun j=>(I j).work E (nearK E χ N) (S' j) Z
  let Inside := fun j=>∫ u in (I j).a..(I j).b,frameOmitInner E (Z u) (I j).J u
  let Proj := fun j=>∫ u in (I j).a..(I j).b,frameOmitProjRow (Z u) (S' j)
  let Far := fun j=>∫ u in (I j).a..(I j).b,frameOmitFarRow E (Z u) (S' j)
  let Mix := fun j=>∫ u in (I j).a..(I j).b,frameOmitMixedRow E (Z u) (I j).J
  let Reg := fun j=>∫ u in (I j).a..(I j).b,frameOmitRegular E (Z u) (S' j) (I j).J
  let Abs := fun j=>∫ u in (I j).a..(I j).b,frameOmitAbs (I j) E (Z u) (S' j)
  have hObs : te∈obsMesh T N := by simpa only [hET] using hte
  have hte' : te∈Icc 0 T := by
    obtain ⟨l,hl⟩ := hObs
    rw [hl]
    exact ⟨le_min hT.le (by positivity),min_le_left _ _⟩
  have htime (j : ℕ) (hj : j < n) : (I j).InTime E.T := by
    have ht := frame_fine_interval (innerLen T N) te hlen hte'.1 j hj
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [I,Run.inner,Run.bare,hET,startOf] using ht.1
    · simpa only [I,Run.inner,Run.bare,hET,startOf,endOf,Nat.cast_add,Nat.cast_one] using ht.2.1
    · have hb := ht.2.2.1.trans hte'.2
      simpa only [I,Run.inner,Run.bare,hET,endOf,Nat.cast_add,Nat.cast_one] using hb
    · have hl := ht.2.2.2.trans hIlen.2
      simpa only [I,Run.inner,Run.bare,hET,startOf,endOf,Nat.cast_add,Nat.cast_one] using hl
  have hbefore (j : ℕ) : (I j).b≤te := by unfold I Run.inner Run.bare endOf; exact min_le_right _ _
  have hAllow (j : ℕ) (hj : j < n) : (I j).P≤(1+C)*logScale N^m*pPlus (scH N) N := by
    have hTouch := (hContact' R hRun j hj).2.2.1
    have hmu : 1≤muPlus (scH N) N := by unfold muPlus ChaosF.hc scD scH scW powScale; exact le_add_of_nonneg_right (by positivity)
    have hpp : likelihoodScale N≤pPlus (scH N) N := le_mul_of_one_le_right hp0 hmu
    change likelihoodScale N+((I j).touched Z).card≤_
    calc
      _ ≤ pPlus (scH N) N+C*logScale N^m*pPlus (scH N) N := add_le_add hpp hTouch
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=m)) (hp0.trans hpp)
        nlinarith only [h]
  have hP0 (j : ℕ) : 0≤(I j).P := by
    change 0≤likelihoodScale N+((I j).touched Z).card
    exact add_nonneg hp0 (Nat.cast_nonneg _)
  have hStep (j : ℕ) (hj : j < n) :
      |Full j-Kept j-Inside j|≤Cp*scTau N*Proj j+Cs*(Far j+Mix j+Reg j) ∧
      Abs j≤Far j+Mix j+Reg j := by
    have ht := htime j hj
    exact frame_omit_step_integral (I j) E χ Z (S' j) hE h2 hχ hZ ht (hsub j hj).2 hdm hdτ hdmτ Cp Cs hCp.le (by linarith)
      (fun u hu=>hP E hE hET N (by omega) h2 u (by rw [←hET]; exact ⟨ht.start.trans hu.1,hu.2.trans ht.stop⟩))
      (fun u hu z z'=>by
        have hwin : u∈paddedWindow T pad := by
          simpa only [hET] using (dns_stop_padded hE.data.toDensData ⟨ht.start.trans hu.1,hu.2.trans ht.stop⟩)
        exact (gen_vel_difference_bound hE.vel (by rw [hET]; exact hwin) z z').trans
          (mul_le_mul_of_nonneg_right ((show 2*Cf+1≤Cs₀ by dsimp [Cs₀]; linarith [le_abs_self Cf]).trans (le_max_right _ _)) (by positivity)))
  have hStepBud (j : ℕ) (hj : j < n) : Cp*scTau N*Proj j+Cs*Far j≤
      K*logScale N^M*scH N*(likelihoodScale N*powScale (-80000) N) := by
    have ht := htime j hj
    have hproj := frame_omit_projection_integral h2 (I j) E Z hZ ht hh (S j) (S' j)
      (Step.regErr C N) (C*logScale N^m) (C'*logScale N^m') m₁ m₁ (hsub j hj).1 (hS j hj) (hsub j hj).2
    have hfar := frame_omit_far_integral (I j) E Z (S' j) hE h2 hZ ht (Cfar*logScale N^mfar)
      (fun i=>by
        have hf := (hFar' i (I j).a ⟨ht.start,ht.order.trans (hbefore j)⟩ (I j).b ⟨ht.order,hbefore j⟩).1
        unfold frameOmitForce frameOmitDist
        convert hf using 1 <;> congr)
    have hfar' : Far j≤(C'*logScale N^m'*(I j).P)*(Cfar*logScale N^mfar)*(2*scH N)*
        (scTau N+likelihoodScale N*charge N/dm N^2) := by
      refine hfar.trans ?_
      have hB : 0≤scTau N+likelihoodScale N*charge N/dm N^2 :=
        add_nonneg hτ.le (div_nonneg (mul_nonneg hp0 (by unfold charge; positivity)) (sq_nonneg _))
      have hlen' : (I j).b-(I j).a+(N:ℝ)^(-10:ℝ)≤2*scH N := by
        have hl := ht.length
        change (I j).b-(I j).a≤scH N at hl
        linarith
      have hD := (hsub j hj).2.missing
      have h₁ := mul_le_mul_of_nonneg_right hlen'
        (show 0≤((S' j)ᶜ.card:ℝ)*(Cfar*logScale N^mfar) by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (show 0≤Cfar*logScale N^mfar by positivity))
        (show 0≤2*scH N by positivity)
      have h₁' : ((S' j)ᶜ.card:ℝ)*(Cfar*logScale N^mfar)*((I j).b-(I j).a+(N:ℝ)^(-10:ℝ))≤((S' j)ᶜ.card:ℝ)*(Cfar*logScale N^mfar)*(2*scH N) := by nlinarith only [h₁]
      exact mul_le_mul_of_nonneg_right (h₁'.trans h₂) hB
    exact frame_omit_step_budget N h2 C Cfar C' Cp Cs (I j).P (Proj j) (Far j) hC.le hCfar.le hCp.le hCs
      (hP0 j) m mfar m' (hAllow j hj) hproj hfar'
  have hNom := frame_omit_nominal_count hh hh1 hIlen hte'
  have hProjFar : Cp*scTau N*(∑ j∈range n,Proj j)+Cs*(∑ j∈range n,Far j)≤likelihoodScale N*powScale (-40000) N := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _j∈range n,K*logScale N^M*scH N*(likelihoodScale N*powScale (-80000) N) := sum_le_sum fun j hj=>hStepBud j (mem_range.mp hj)
      _ = (n:ℝ)*scH N*(K*logScale N^M*(likelihoodScale N*powScale (-80000) N)) := by rw [sum_const,nsmul_eq_mul,card_range]; ring
      _ ≤ 2*(T+1)*(K*logScale N^M*(likelihoodScale N*powScale (-80000) N)) :=
        mul_le_mul_of_nonneg_right hNom (mul_nonneg (mul_nonneg hK (pow_nonneg hL0 _)) (mul_nonneg hp0 (by unfold powScale; positivity)))
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (hbudget N (by omega) h2) hp0
        nlinarith only [h]
  let k := nOuter T N*nInner T N
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have hNest : blockLen T N=(k:ℝ)*innerLen T N := by unfold k; rw [hpart₁,hpart₂,Nat.cast_mul]; ring
  have hJ (j : ℕ) : (I j).J=R.U E Z te (j/k) := by
    have hpart₁' : blockLen E.T N=(nOuter E.T N:ℝ)*outerLen E.T N := by simpa only [hET] using hpart₁
    have hpart₂' : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N := by simpa only [hET] using hpart₂
    simpa only [I,k,hET] using frame_omit_inner_J R E Z te j (by simpa only [hET] using (show 0 < nInner T N by omega))
      (by simpa only [hET] using (show 0 < nOuter T N by omega)) (by simpa only [hET] using hlen) hpart₁' hpart₂'
  -- Use an enlarged nominal height for integrability on the whole prefix.
  let All := fun g : ℕ=>(⟨0,te,te+1,1,R.U E Z te g,0⟩:Step N)
  have hAllTime (g : ℕ) : (All g).InTime E.T := ⟨le_rfl,hte'.1,hte'.2.trans_eq hET.symm,by change te-0≤te+1; linarith⟩
  have hInt (g : ℕ) := frame_omit_int_data (All g) E χ Z ∅ hE h2 hχ hZ (hAllTime g)
  have hFullEq : ∑ j∈range n,Full j=∫ u in (0:ℝ)..te,scoreSumS E.s E.f (nearK E χ N) u (Z u) := by
    simpa only [n,Full,I,Run.inner,Run.bare,hET] using
      frame_omit_full_partition hlen hte'.1 (fun u=>scoreSumS E.s E.f (nearK E χ N) u (Z u)) (hInt 0).full
  have hInnerEq : ∑ j∈range n,Inside j=
      ∑ g∈range (nSteps (blockLen T N) te),∫ u in (startOf (blockLen T N) g)..(endOf (blockLen T N) te g),frameOmitInner E (Z u) (R.U E Z te g) u := by
    calc
      _ = ∑ j∈range n,∫ u in (startOf (innerLen T N) j)..(endOf (innerLen T N) te j),frameOmitInner E (Z u) (R.U E Z te (j/k)) u := by
        apply sum_congr rfl
        intro j hj
        rw [←hJ j]
        simp only [Inside,I,Run.inner,Run.bare,hET]
      _ = _ := frame_omit_block_integral _ _ _ k hlen hk hNest hte'.1 _ (fun g=>(hInt g).inner)
  have hMixedEq : ∑ j∈range n,Mix j=
      ∑ g∈range (nSteps (blockLen T N) te),∫ u in (startOf (blockLen T N) g)..(endOf (blockLen T N) te g),frameOmitMixedRow E (Z u) (R.U E Z te g) := by
    calc
      _ = ∑ j∈range n,∫ u in (startOf (innerLen T N) j)..(endOf (innerLen T N) te j),frameOmitMixedRow E (Z u) (R.U E Z te (j/k)) := by
        apply sum_congr rfl
        intro j hj
        rw [←hJ j]
        simp only [Mix,I,Run.inner,Run.bare,hET]
      _ = _ := frame_omit_block_integral _ _ _ k hlen hk hNest hte'.1 _ (fun g=>(hInt g).mixed)
  have hInnerSum : |∑ j∈range n,Inside j|≤(N:ℝ)^(-ci)*likelihoodScale N := by
    rw [hInnerEq]
    unfold frameOmitInner frameOmitDist
    convert hInner' R hRun using 1 <;> congr
  have hMixedSum : ∑ j∈range n,Mix j≤2*(T+1)*(N:ℝ)^(-cm)*likelihoodScale N := by
    rw [hMixedEq]
    calc
      _ ≤ ∑ _g∈range (nSteps (blockLen T N) te),(N:ℝ)^(-cm)*(likelihoodScale N*scBigH N) :=
        sum_le_sum fun g hg=>by
          unfold frameOmitMixedRow frameOmitDist frameOmitForce
          convert hM E hE hET N (by omega) h2 Z hZ te hte' R hRun g (mem_range.mp hg) using 1 <;> congr
      _ = (nSteps (blockLen T N) te:ℝ)*scBigH N*((N:ℝ)^(-cm)*likelihoodScale N) := by rw [sum_const,nsmul_eq_mul,card_range]; ring
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_right (frame_omit_nominal_count hH hH1 hBlen hte') (mul_nonneg (by positivity : 0≤(N:ℝ)^(-cm)) hp0)
        nlinarith only [he]
  have hRegSum : ∑ j∈range n,Reg j≤(N:ℝ)^(-cr)*likelihoodScale N := by
    unfold Reg I n frameOmitRegular frameOmitDist
    convert hRegular' R hRun S' (fun j hj=>(hsub j hj).2) using 1 <;> congr
  have hProj0 (j : ℕ) (hj : j < n) : 0≤Proj j := by unfold Proj frameOmitProjRow frameOmitProjW; exact intervalIntegral.integral_nonneg (htime j hj).order (fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by unfold charge; positivity)
  have hFar0 (j : ℕ) (hj : j < n) : 0≤Far j := by
    unfold Far frameOmitFarRow
    exact intervalIntegral.integral_nonneg (htime j hj).order (fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by unfold frameOmitFarW; split; exact frame_omit_force_nonneg _ _ _ _; exact le_rfl)
  have hMix0 (j : ℕ) (hj : j < n) : 0≤Mix j := by unfold Mix frameOmitMixedRow; exact intervalIntegral.integral_nonneg (htime j hj).order (fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>frame_omit_force_nonneg _ _ _ _)
  have hReg0 (j : ℕ) (hj : j < n) : 0≤Reg j := by unfold Reg frameOmitRegular; exact intervalIntegral.integral_nonneg (htime j hj).order (fun _ _=>sum_nonneg fun _ _=>sum_nonneg fun _ _=>by unfold Fω charge; positivity)
  obtain ⟨hOut₁,hOut₂⟩ := frame_omit_sum_assembly n Full Kept Inside Proj Far Mix Reg Abs (Cp*scTau N) Cs
    (mul_nonneg hCp.le hτ.le) hCs hProj0 hFar0 hMix0 hReg0 (fun j hj=>(hStep j hj).1) (fun j hj=>(hStep j hj).2)
  have hweak (e : ℝ) (he : d≤e) : (N:ℝ)^(-e)≤(N:ℝ)^(-d) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have hBnd : |∑ j∈range n,Inside j|+Cp*scTau N*(∑ j∈range n,Proj j)+
      Cs*((∑ j∈range n,Far j)+(∑ j∈range n,Mix j)+(∑ j∈range n,Reg j))≤(N:ℝ)^(-c)*likelihoodScale N := by
    have h₁ := hInnerSum.trans (mul_le_mul_of_nonneg_right (hweak ci ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hp0)
    have h₂ := hProjFar.trans (mul_le_mul_of_nonneg_left (show powScale (-40000) N≤(N:ℝ)^(-d) from by
      unfold powScale
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega))
        (by
          have h := min_le_left (40000*eta) (min cm (min cr ci))
          norm_num only [Int.cast_neg,Int.cast_ofNat]
          dsimp only [d]
          linarith)) hp0)
    have h₃ := hMixedSum.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hweak cm ((min_le_right _ _).trans (min_le_left _ _))) (by positivity : 0≤2*(T+1))) hp0)
    have h₄ := hRegSum.trans (mul_le_mul_of_nonneg_right (hweak cr ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hp0)
    have hpow : A*(N:ℝ)^(-d)≤(N:ℝ)^(-c) := by simpa using hPow N (by omega) h2
    have htotal := mul_le_mul_of_nonneg_right hpow hp0
    unfold A at htotal
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (show 0≤Cs by linarith),
      mul_le_mul_of_nonneg_left h₄ (show 0≤Cs by linarith),htotal]
  rw [hFullEq] at hOut₁
  exact ⟨hOut₁.trans hBnd, hOut₂.trans hBnd⟩

end ChaosF.Proofs
