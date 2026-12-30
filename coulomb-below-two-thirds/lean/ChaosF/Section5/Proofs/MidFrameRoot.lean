module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.MidFrameList
public import ChaosF.Section5.Proofs.MidFrameInputs
public import ChaosF.Section4.Proofs.FrameStepInputs
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem frame_mid_step_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos)
    (hCanon : FrameCanonListsInput) (hMid : FrameMidEndpointInput) (hTransport : FrameMidTransportInput)
    (hContact : FrameContactListsInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Kt : Pos → Pos, IsSmoothed Bs (E.K N) (scRho N) Kt → ∃ canon : ℝ → Config N → Finset (Fin N),
        Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r →
          let Pr := fun t => pairSum (canon t (Z t)) (primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N) t) (Z t)
          |Pr 0| ≤ (N : ℝ) ^ (-c) * likelihoodScale N ∧ |Pr te| ≤ (N : ℝ) ^ (-c) * likelihoodScale N ∧
          ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
            ∃ S : Finset (Fin N), I.IsList Z (C * logScale N ^ m) m₁ S ∧ ∀ S' ⊆ S, I.IsList Z (C' * logScale N ^ m') m₁ S' →
              |I.work E (midK χ Kt N) S' (I.ref E Z false) - (Pr I.a - Pr I.b)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩⟩
  obtain ⟨Cp,hCp,kp,hp⟩ := hCanon χ hχ Bs T pad Cf cf (a+2+3) (by positivity)
  obtain ⟨Ce,hCe,ke,M,te,hEpt⟩ := hMid χ hχ Bs T pad Cf cf (a+2) (by positivity) r hr
  obtain ⟨Cc,hCc,kc,mc,tc,Nc,hCList⟩ := hContact T pad Cf cf (a+2) (by positivity) r hr
  obtain ⟨Nt,hTrans⟩ := hTransport χ hχ Bs T pad Cf cf
  obtain ⟨Ng,hGrid⟩ := mid_canon_tested T (a+2) hT
  obtain ⟨Np,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨Nτ,hNτ⟩ := visit_tau_small (pad/2) (by positivity)
  let C := 1+Ce+3*(M:ℝ)*Cp
  let k := ke+kp
  let CP := 1+Cc
  let mt := max (max te tc+1) (max 17 17+1)+1
  let D := 16*Cf*max (Bs 0) 0
  have hD : 0≤D := by unfold D; positivity
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,k,M,mt,?_⟩
  intro C' m'
  obtain ⟨dc,hdc,Ncanon,hCan⟩ := hp (max 0 C'*CP) (m'+kc)
  obtain ⟨de,hde,Ne,hEnd⟩ := hEpt C' m'
  obtain ⟨d,hd,hdc',Na,hNa⟩ := mid_frame_absorb D dc de hD hdc hde
  refine ⟨d,hd,Nc+Nt+Ng+Np+Nτ+Ncanon+Ne+Na,?_⟩
  intro E hE hET N hNN hN Kt hKt
  let P := primitivePS E.s E.f E.φ (midK χ Kt N) N (scTau N)
  let B := primitiveBS E.s E.f E.φ (midK χ Kt N) N (scTau N)
  let Λp := Cp*logScale N^kp
  let Λe := Ce*logScale N^ke
  let δc := (N:ℝ)^(-dc)*(likelihoodScale N*scH N)
  let δe := (N:ℝ)^(-de)*(likelihoodScale N*scH N)
  let err := D*(N:ℝ)^(-5:ℝ)*scH N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hprob : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0 : 0≤likelihoodScale N := zero_le_one.trans hprob
  have hlog := mid_logScale_one_le N hN
  have hlog0 := zero_le_one.trans hlog
  obtain ⟨hh,hτ,_,_,_,_,_,hh1,hτ1,_,_,_,_⟩ := future_step_scales N hN
  have hΛp : 0≤Λp := by unfold Λp; positivity
  obtain ⟨canon,hCanon⟩ := hCan E hE hET N (by omega) hN Kt hKt
  let Q := MidCanonCert canon P B Λp (max 0 C'*CP) (m'+kc) dc
  have hFixed (t : ℝ) (ht : t∈Icc 0 T) :
      ∃ G : Set (Config N),SampleGood (a+2+3) 1 (productLaw E.f t N) G ∧ ∀ w∈G,Q t w := hCanon t ht
  have hG := hGrid E pad Cf cf hE hET N (by omega) hN Q hFixed
  have hEndTest := hEnd E hE hET N (by omega) hN Kt hKt
  have hCtest := hCList E hE hET N (by omega) hN
  have hAB := tested_and_proof hN (a:=a+1) (a':=a+2) (by linarith only []) hEndTest hCtest hprob
  have hGG := tested_and_proof hN (a:=a+1) (a':=a+2) (by linarith only []) hG hG hprob
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof hN (a:=a) (a':=a+1) le_rfl hAB hGG hprob
  refine ⟨canon,𝒯,G,hcard,hGood,?_⟩
  intro obs hobs Z hZ hpass R hRun Pr
  obtain ⟨⟨hEndpoint,hContact⟩,⟨⟨hGrid,hObs⟩,_⟩⟩ := hAll obs hobs Z hZ hpass
  have hPbound (t : ℝ) (ht : Q t (Z t)) : |Pr t|≤(N:ℝ)^(-d)*likelihoodScale N := by
    exact ht.2.1.trans ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp0 hτ1) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hp0))
  refine ⟨hPbound 0 hObs.1,hPbound obs hObs.2,?_⟩
  intro j hj I
  obtain ⟨Se,hSe,hSeTest⟩ := hEndpoint R hRun j hj
  have hobs' : obs∈Icc 0 T := fdiff_obs_inTime T hN hT obs (fdiff_obs_mem T hN hT obs (hET ▸ hobs))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hl : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  let Ic := fdiffCanon T N obs j
  have ht : I.InTime E.T := by
    have ht' := fdiff_canon_time T hl hlen.2 obs hobs' j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.length
  have hI : I.Inner := ⟨rfl,rfl⟩
  have htT : I.InTime T := hET ▸ ht
  have haE : I.a∈Icc 0 E.T := ⟨ht.start,ht.order.trans ht.stop⟩
  have hbE : I.b∈Icc 0 E.T := ⟨ht.start.trans ht.order,ht.stop⟩
  have he₁ : I.a=Ic.a := by simp [I,Ic,Run.inner,Run.bare,fdiffCanon,hET]
  have he₂ : I.b=Ic.b := by simp [I,Ic,Run.inner,Run.bare,fdiffCanon,hET]
  have heGrid (back : Bool) (k : Fin (N^10+1)) : Q (midBTime I k) (I.ref E Z back (midBTime I k)) := by
    have htime : midBTime I k=midBTime Ic k := by simp [midBTime,he₁,he₂]
    have href (t : ℝ) : I.ref E Z back t=Ic.ref E Z back t := by
      funext i
      change E.φ t (I.from' back) (Z (I.from' back) i)=E.φ t (Ic.from' back) (Z (Ic.from' back) i)
      cases back <;> simp [Step.from',he₁,he₂]
    rw [htime,href]
    exact hGrid j hj back k
  obtain ⟨hgridA,hgridB⟩ := mid_B_grid_ends I hN hI ht
  have hA : Q I.a (Z I.a) := by
    have h := heGrid false ⟨0,by omega⟩
    rw [hgridA] at h
    have href : I.ref E Z false I.a=Z I.a := by
      funext i
      exact hE.flow.self _ (dns_stop_padded hE.data.toDensData haE) _
    rwa [href] at h
  have hBz : Q I.b (Z I.b) := by
    have h := heGrid true ⟨N^10,by omega⟩
    rw [hgridB] at h
    have href : I.ref E Z true I.b=Z I.b := by
      funext i
      exact hE.flow.self _ (dns_stop_padded hE.data.toDensData hbE) _
    rwa [href] at h
  have hBy : Q I.b (fin I E Z false) := by
    have h := heGrid false ⟨N^10,by omega⟩
    rw [hgridB] at h
    exact h
  let Da := (canon I.a (Z I.a))ᶜ
  let Dy := (canon I.b (fin I E Z false))ᶜ
  let Dz := (canon I.b (Z I.b))ᶜ
  have hP : I.P=likelihoodScale N+(I.touched Z).card := rfl
  have hpP : likelihoodScale N≤I.P := by rw [hP]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hP0 : 0≤I.P := hp0.trans hpP
  have hmu : 1≤muPlus (scH N) N := by unfold muPlus; exact le_add_of_nonneg_right (by unfold ChaosF.hc scD scH scW powScale; positivity)
  have hpp : likelihoodScale N≤pPlus (scH N) N := le_mul_of_one_le_right hp0 hmu
  have hTouch := (hContact R hRun j hj).2.2.1
  have hP' : I.P≤CP*logScale N^kc*pPlus (scH N) N := by
    rw [hP]
    calc
      _ ≤ pPlus (scH N) N+Cc*logScale N^kc*pPlus (scH N) N := add_le_add hpp hTouch
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hlog (n:=kc)) (show 0≤pPlus (scH N) N from hp0.trans hpp)
        unfold CP
        nlinarith only [h]
  obtain ⟨S,hS,hSa,hSy,hSz,hList⟩ := mid_frame_list I Z Se Da Dy Dz Λe Λp M hΛp hpP hSe hA.1 hBy.1 hBz.1
  have hLe : Λe≤Ce*logScale N^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold k; omega)) hCe.le
  have hLp : Λp≤Cp*logScale N^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold k; omega)) hCp.le
  have hList' : I.IsList Z (C*logScale N^k) M S := frame_list_mono hP0 (by
    unfold C
    nlinarith only [hLe,mul_le_mul_of_nonneg_left hLp (show 0≤3*(M:ℝ) by positivity),pow_nonneg hlog0 k]) le_rfl hList
  refine ⟨S,hList',?_⟩
  intro S' hS' hSlist
  have hBud := frame_step_omission_bound I Z S' C' CP m' kc M hP0 (by unfold CP; positivity) hlog hP' hSlist
  have hAa : S'⊆canon I.a (Z I.a) := by simpa only [Da,compl_compl] using hS'.trans hSa
  have hBzz : S'⊆canon I.b (Z I.b) := by simpa only [Dz,compl_compl] using hS'.trans hSz
  have hPa := hA.2.2.1 S' hAa hBud
  have hPb := hBz.2.2.1 S' hBzz hBud
  have hEP := hSeTest S' (hS'.trans hS) hSlist
  have hW := hTrans E hE hET N (by omega) hN Kt hKt I htT Z S'
  obtain ⟨hKc,hKodd,hM,hKb⟩ := mid_actual_force_bound hN hχ hKt
  let Mforce := max (Bs 0) 0*(scRho N)^(-2:ℝ)
  have hIntegral := mid_B_grid_integral hN hE I hI ht (scTau N) hτ (hNτ N (by omega)) (midK χ Kt N) hKc hKodd Mforce hM hKb Z S'
    ((N:ℝ)^(-dc)*likelihoodScale N) (by positivity) (fun j=>(heGrid false j).2.2.2 S' hBud)
  have hIntegral' : |∫ u in I.a..I.b,pairSum S' (B u) (I.ref E Z false u)|≤δc+err := by
    apply hIntegral.trans
    have h := mid_B_mesh_scale N hN (max (Bs 0) 0) Cf (le_max_right _ _) hCf.le
    have h' := mul_le_mul_of_nonneg_right h hh.le
    unfold δc err D Mforce
    nlinarith only [h']
  have hWork : I.work E (midK χ Kt N) S' (I.ref E Z false) =
      pairSum S' (P I.a) (Z I.a)-pairSum S' (P I.b) (fin I E Z false)+∫ u in I.a..I.b,pairSum S' (B u) (I.ref E Z false u) := hW
  exact (mid_frame_scalar _ _ _ _ _ _ _ δc δe err hWork hPa hPb hEP hIntegral').trans (hNa N (by omega) hN)

end ChaosF.Proofs
