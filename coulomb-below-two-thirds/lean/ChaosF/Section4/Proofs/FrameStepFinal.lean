module
public import ChaosF.Section4.Proofs.FrameStepDet
public import ChaosF.Section5.Proofs.MidDyadicCount
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical ChaosF.S4
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 700000 in
theorem frame_step_comparison_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos)
    (hContactLists : FrameContactListsInput) (hInner : FrameInnerListsInput) (hFd : FrameForceDifferenceInput)
    (hWork : FrameWorkSignedInput) (hTr : FrameSignedTripleInput) (hTriple : FrameTripleTestInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        let I := R.inner E Z te j
        ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ back,
          (∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ C * logScale N ^ m * scH N) ∧
          ∑ i ∈ S, I.err E Z back i ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N) ∧
          ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
            |I.work E (nearK E χ N) S' Z - I.work E (nearK E χ N) S' (I.ref E Z back)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩⟩
  obtain ⟨Cl,hCl,ml,mi,ti,n₁,h₁⟩ := hInner χ hχ T pad Cf cf (a+3) (by linarith) r hr
  obtain ⟨Cfd,hCfd,mfd,mf,tf,n₂,h₂⟩ := hFd χ hχ T pad Cf cf (a+3) (by linarith) r hr Cl ml mi
  obtain ⟨Cw,hCw,mw,mwcap,tw,h₃⟩ := hWork χ hχ T pad Cf cf (a+3) (by linarith) r hr Cl ml mi
  obtain ⟨Ct,hCt,mt,mtcap,tt,h₄⟩ := hTr χ hχ T pad Cf cf (a+3) (by linarith) r hr Cl ml mi
  obtain ⟨Cq,hCq,mq,h₅⟩ := frame_step_triple_grid χ hχ T pad Cf cf (a+3) hCf (by linarith) hTriple
  obtain ⟨Cc,hCc,mc,mcc,tc,n₆,h₆⟩ := hContactLists T pad Cf cf (a+3) (by linarith) r hr
  obtain ⟨n₇,hpart⟩ := partition_lengths_proof T hT
  let M := min (min mf mwcap) mtcap
  let CP := 1+Cc
  let C := Cl+Cfd+Cw+Ct+2*(M:ℝ)*Cq+1
  let m := ml+mfd+mw+mt+mq
  have hC : 0<C := by unfold C; positivity
  have hCP : 0<CP := by unfold CP; positivity
  let tests := max (max (max ti tf+1) (max tw tt+1)+1) (max (max 16 tc+1) (max 16 tc+1)+1)+1
  refine ⟨C,hC,m,M,tests,?_⟩
  intro C' m'
  obtain ⟨cw,hcw,n₃,hW⟩ := h₃ C' m'
  obtain ⟨ct,hct,n₄,hTr⟩ := h₄ C' m'
  obtain ⟨cq,hcq,n₅,hQ⟩ := h₅ (max 0 C'*CP) (m'+mc)
  obtain ⟨c,hc,n₈,hpow⟩ := frame_step_power cw ct cq hcw hct hcq
  refine ⟨c,hc,n₁+n₂+n₃+n₄+n₅+n₆+n₇+n₈,?_⟩
  intro E hE hET N hN h2
  have hp : 1≤likelihoodScale N := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL := mid_logScale_one_le N h2
  have hL₀ : 0≤logScale N := by linarith
  have hAB := tested_and_proof h2 (a:=a+2) (a':=a+3) (by linarith)
    (h₁ E hE hET N (by omega) h2) (h₂ E hE hET N (by omega) h2) hp
  have hCD := tested_and_proof h2 (a:=a+2) (a':=a+3) (by linarith)
    (hW E hE hET N (by omega) h2) (hTr E hE hET N (by omega) h2) hp
  have hEF := tested_and_proof h2 (a:=a+2) (a':=a+3) (by linarith)
    (hQ E hE hET N (by omega) h2) (h₆ E hE hET N (by omega) h2) hp
  have hA := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith) hAB hCD hp
  have hB := tested_and_proof h2 (a:=a+1) (a':=a+2) (by linarith) hEF hEF hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof h2 (a:=a) (a':=a+1) (by linarith) hA hB hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hPass R hRun j hj I
  obtain ⟨⟨⟨hIList,hDiff⟩,⟨hWork',hTriple'⟩⟩,⟨⟨hCert,hContact⟩,_⟩⟩ := hAll te hte Z hZ hPass
  obtain ⟨S₀,S,hIL⟩ := hIList R hRun j hj
  obtain ⟨Sfd,hsubFd,hListFd,hFD⟩ := hDiff R hRun j hj S₀ S hIL
  obtain ⟨Sw,_,hListW,hWW⟩ := hWork' R hRun j hj S₀ S hIL
  obtain ⟨St,_,hListT,hTT⟩ := hTriple' R hRun j hj S₀ S hIL
  have hte' : te∈Icc 0 T := fdiff_obs_inTime T h2 hT te (fdiff_obs_mem T h2 hT te (hET ▸ hte))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hl : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have ht : I.InTime E.T := by
    have ht' := fdiff_canon_time T hl hlen.2 te hte' j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.length
  have hI : I.Inner := ⟨rfl,rfl⟩
  have hP : I.P=likelihoodScale N+(I.touched Z).card := rfl
  have hpP : likelihoodScale N≤I.P := by rw [hP]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hmu : 1 ≤ muPlus (scH N) N := by unfold muPlus; exact le_add_of_nonneg_right (by unfold ChaosF.hc scD scH scW powScale; positivity)
  have hpp : likelihoodScale N≤pPlus (scH N) N := le_mul_of_one_le_right (by linarith) hmu
  have hTouch := (hContact R hRun j hj).2.2.1
  have hP' : I.P≤CP*logScale N^mc*pPlus (scH N) N := by
    rw [hP]
    calc
      _ ≤ pPlus (scH N) N+Cc*logScale N^mc*pPlus (scH N) N := add_le_add hpp hTouch
      _ ≤ CP*logScale N^mc*pPlus (scH N) N := by
        have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hL (n:=mc)) (show 0≤pPlus (scH N) N by linarith)
        unfold CP; nlinarith
  have hCert' (back : Bool) :
      FrameStepTripleCert I E χ back (Z (I.from' back)) (Cq*logScale N^mq) (max 0 C'*CP) (m'+mc) cq := by
    let Ic := fdiffCanon T N te j
    have he₁ : I.a=Ic.a := by simp [I,Ic,Run.inner,Run.bare,fdiffCanon,hET]
    have he₂ : I.b=Ic.b := by simp [I,Ic,Run.inner,Run.bare,fdiffCanon,hET]
    have hfrom : I.from' back=Ic.from' back := by simp [Step.from',he₁,he₂]
    rw [hfrom]
    exact frame_step_triple_geom I Ic he₁ he₂ rfl rfl E χ back _ _ _ _ _ (hCert j hj back)
  let Λ := C*logScale N^m
  have hdom (D : ℝ) (hD : 0≤D) (hDC : D≤C) (k : ℕ) (hk : k ≤ m) : D*logScale N^k≤Λ :=
    mul_le_mul hDC (pow_le_pow_right₀ hL hk) (pow_nonneg hL₀ _) hC.le
  have hΛi := hdom Cl hCl.le (by unfold C; linarith [mul_nonneg (show 0≤2*(M:ℝ) by positivity) hCq.le]) ml (by unfold m; omega)
  have hΛf := hdom Cfd hCfd.le (by unfold C; linarith [mul_nonneg (show 0≤2*(M:ℝ) by positivity) hCq.le]) mfd (by unfold m; omega)
  have hΛ : Cfd*logScale N^mfd+Cw*logScale N^mw+Ct*logScale N^mt+2*(M:ℝ)*(Cq*logScale N^mq)≤Λ := by
    have h₁' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mfd≤m by unfold m; omega)) hCfd.le
    have h₂' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mw≤m by unfold m; omega)) hCw.le
    have h₃' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mt≤m by unfold m; omega)) hCt.le
    have h₄' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show mq≤m by unfold m; omega)) (show 0≤2*(M:ℝ)*Cq by positivity)
    unfold Λ C
    nlinarith [mul_nonneg hCl.le (pow_nonneg hL₀ m)]
  exact frame_step_det I E χ Z hE h2 ht hI hZ hpP _ _ _ _ _ Λ mi mf mwcap mtcap
    (by positivity) hΛi hΛf hΛ S₀ S Sfd Sw St hIL hsubFd hListFd hFD hListW hListT
    C' CP m' mc hCP.le hL hP' cw ct cq c hWW hTT hCert' (hpow N (by omega) h2)
end ChaosF.Proofs
