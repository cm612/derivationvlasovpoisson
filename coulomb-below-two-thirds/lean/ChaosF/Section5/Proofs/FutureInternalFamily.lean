module
public import ChaosF.Section5.Proofs.FutureBinConfidence

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset

abbrev FutureBinIdx (K : ℕ) := Fin K×Fin K×Fin K×Fin K×Bool
noncomputable def futureBinY (N k : ℕ) : ℝ := 2*(N:ℝ)⁻¹*(2:ℝ)^k
noncomputable def futureBinU (N k : ℕ) : ℝ := 2*futureBinY N k

/-- A bin family keeps only the geometric ranges needed for the
joint-test estimate. Every actual near price is covered. -/
def FutureBinValid (N K : ℕ) (p : FutureBinIdx K) : Prop :=
  let y := futureBinY N p.1
  let u := futureBinU N p.2.1
  let z := futureBinY N p.2.2.1
  let v := futureBinU N p.2.2.2.1
  let V := 20*logScale N^2
  u≤V ∧ v≤V ∧ y≤scH N*u ∧ z≤scH N*v

noncomputable def futureBinFirst (E : Env) (N K : ℕ) (t₀ r : ℝ) (p : FutureBinIdx K)
    (q : FutureQuad N) (w : Config N) : ℝ :=
  let y := futureBinY N p.1
  let u := futureBinU N p.2.1
  let V := 20*logScale N^2
  let h := scH N
  let τ := scTau N
  let J := futureVisitMask E t₀ (2*τ) r V (scd N/h) V
  let P := futureOneKernel E t₀ (2*h) y u true true
  let D := futureJointSameKernel E t₀ h τ y r u
  (256*S4.aStep N*charge N^2/(y^2*u^3))*futureInternalFirst J P D q w

noncomputable def futureBinWedge (E : Env) (N K : ℕ) (t₀ r : ℝ) (p : FutureBinIdx K)
    (q : FutureQuad N) (w : Config N) : ℝ :=
  let y := futureBinY N p.1
  let u := futureBinU N p.2.1
  let z := futureBinY N p.2.2.1
  let v := futureBinU N p.2.2.2.1
  let back := p.2.2.2.2
  let V := 20*logScale N^2
  let h := scH N
  let τ := scTau N
  let J := futureVisitMask E t₀ (2*τ) r V (scd N/h) V
  let P := futureOneKernel E t₀ (2*h) y u true true
  let Q := futureOneKernel E t₀ (2*h) z v true true
  let D := futureJointSameKernel E t₀ h τ y r u
  let D₂ := futureJointKernel E t₀ (2*h) (2*τ) z r v V
  (256*h*charge N^2/(y^2*u*z*v))*futureInternalWedge J P Q D D₂ back q w

set_option maxHeartbeats 750000 in
/-- A simultaneous endpoint event for all valid bin indices, with
the exact omission-threshold expectation M/s for each family. -/
theorem future_internal_family (T pad Cf cf a : ℝ) (hp : 0<pad) (hT : 0<T) (hcf : 0<cf) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∃ K n : ℕ,1≤K ∧ (K:ℝ)≤35*logScale N^2 ∧ 1≤n ∧ (n:ℝ)≤(a+4)*likelihoodScale N ∧
      (∀ x : ℝ,(N:ℝ)⁻¹≤x → x≤4*logScale N^2 → ∃ k<K,x≤futureBinY N k ∧ futureBinY N k≤2*x) ∧
      ∀ t₀∈Icc 0 T,∀ r : ℝ,0<r → r≤scH N →
      let m := (N:ℝ)*scTau N*r^2
      let M := C*logScale N^20*S4.aStep N*(scH N*m+r)
      let s := S4.aStep N*(scH N*m+r)/likelihoodScale N
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t₀ N) G ∧
        ∀ w∈G,∀ p : FutureBinIdx K,FutureBinValid N K p →
          FutureTupleBudget futureQuadSupport (fun q=>futureBinFirst E N K t₀ r p q w) M n 4 ∧
          FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinFirst E N K t₀ r p q w then 1 else 0) (M/s) n 4 ∧
          FutureTupleBudget futureQuadSupport (fun q=>futureBinWedge E N K t₀ r p q w) M n 4 ∧
          FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinWedge E N K t₀ r p q w then 1 else 0) (M/s) n 4 := by
  classical
  obtain ⟨C,d₀,hC,hd₀,hTest⟩ := future_internal_bin_test T pad Cf cf hp hT hcf
  obtain ⟨Nt,hNt⟩ := visit_tau_small (min (d₀/4) (pad/8)) (lt_min (by positivity) (by positivity))
  obtain ⟨Np,hNp⟩ := polynomial_paid_by_confidence 41 1 (by norm_num)
  let C' := C*20^10
  refine ⟨C',by positivity,max Nt Np,?_⟩
  intro E hE hET N hN h2
  obtain ⟨K,hK1,hKc,hCover⟩ := future_price_bin_family N h2
  obtain ⟨n,hn,hnp,hconf⟩ := future_bin_confidence a ha N h2
  refine ⟨K,n,hK1,hKc,hn,hnp,hCover,?_⟩
  intro t₀ ht₀ r hr hrh
  let V := 20*logScale N^2
  let h := scH N
  let τ := scTau N
  let m := (N:ℝ)*τ*r^2
  let M := C'*logScale N^20*S4.aStep N*(h*m+r)
  let s := S4.aStep N*(h*m+r)/likelihoodScale N
  obtain ⟨hh,hτ,_,_,hp',hhτ,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hA : 0<S4.aStep N := zero_lt_one.trans_le (future_aStep_lower N h2).1
  have hs : 0<s := by unfold s m; positivity
  have hl := mid_logScale_one_le N h2
  have hV : 1≤V := by unfold V; nlinarith
  have hsmall : 2*h+2*τ≤d₀ := by
    have ht := (hNt N (by omega)).trans (min_le_left _ _)
    linarith
  have hW (w : ℝ) (hw : w∈Icc (-(2*τ)) (2*τ)) : t₀+w∈paddedWindow T (pad/2) := by
    have ht := (hNt N (by omega)).trans (min_le_right _ _)
    exact ⟨by linarith [ht₀.1,hw.1],by linarith [ht₀.2,hw.2]⟩
  have hEq : C*V^10*S4.aStep N*(h*m+r)=M := by
    unfold M C' V; ring
  let Good := fun p : FutureBinIdx K => fun G : Set (Config N) =>
    SampleGood (a+1) 1 (productLaw E.f t₀ N) G ∧ ∀ w∈G,FutureBinValid N K p →
      FutureTupleBudget futureQuadSupport (fun q=>futureBinFirst E N K t₀ r p q w) M n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinFirst E N K t₀ r p q w then 1 else 0) (M/s) n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>futureBinWedge E N K t₀ r p q w) M n 4 ∧
      FutureTupleBudget futureQuadSupport (fun q=>if s<futureBinWedge E N K t₀ r p q w then 1 else 0) (M/s) n 4
  have hG (p : FutureBinIdx K) : ∃ G,Good p G := by
    by_cases hv : FutureBinValid N K p
    · obtain ⟨huV,hvV,hyu,hzv⟩ := hv
      have hy : 0<futureBinY N p.1 := by unfold futureBinY; positivity
      have hu : 0<futureBinU N p.2.1 := by unfold futureBinU futureBinY; positivity
      have hz : 0<futureBinY N p.2.2.1 := by unfold futureBinY; positivity
      have hv' : 0<futureBinU N p.2.2.2.1 := by unfold futureBinU futureBinY; positivity
      obtain ⟨G,hGm,hGp,hgood⟩ := hTest E hE hET t₀ ht₀ N h2 (futureBinY N p.1) (futureBinU N p.2.1)
        (futureBinY N p.2.2.1) (futureBinU N p.2.2.2.1) r V (scd N/h) hy hu hz hv' hr hV huV hvV hyu hzv hrh hsmall hW n hn s hs p.2.2.2.2
      refine ⟨G,⟨hGm,?_⟩,?_⟩
      · simpa only [one_mul] using hGp.trans hconf
      · intro w hw _
        have hEq' : C*V^10*S4.aStep N*(scH N*((N:ℝ)*scTau N*r^2)+r)=M := hEq
        have hgood' := hgood w hw
        dsimp only at hgood'
        rw [hEq'] at hgood'
        refine ⟨?_,?_,?_,?_⟩
        · simpa only [futureBinFirst,h,V] using hgood'.1
        · convert hgood'.2.1 using 1 <;> simp only [futureBinFirst,h,V]
          funext q
          by_cases hq : s<futureBinFirst E N K t₀ r p q w
          · exact (if_pos hq).trans (if_pos hq).symm
          · exact (if_neg hq).trans (if_neg hq).symm
        · simpa only [futureBinWedge,h,V] using hgood'.2.2.1
        · convert hgood'.2.2.2 using 1 <;> simp only [futureBinWedge,h,V]
          funext q
          by_cases hq : s<futureBinWedge E N K t₀ r p q w
          · exact (if_pos hq).trans (if_pos hq).symm
          · exact (if_neg hq).trans (if_neg hq).symm
    · exact ⟨univ,⟨MeasurableSet.univ,by simp⟩,fun _ _ h=>False.elim (hv h)⟩
  choose G hG using hG
  have hL2 : logScale N≤2*(N:ℝ) := by
    unfold logScale RepulsiveChaos.logScale
    linarith [Real.log_le_sub_one_of_pos (show 0<2*(N:ℝ) by positivity)]
  have hK : (K:ℝ)≤(N:ℝ)^10 := by
    have hn2 : (2:ℝ)≤N := by exact_mod_cast h2
    calc
      _ ≤ 35*logScale N^2 := hKc
      _ ≤ 35*(2*(N:ℝ))^2 := by gcongr
      _ = 140*(N:ℝ)^2 := by ring
      _ ≤ (N:ℝ)^8*(N:ℝ)^2 := by
        gcongr
        exact (show (140:ℝ)≤2^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn2 8)
      _ = _ := by ring
  have hCard : (Fintype.card (FutureBinIdx K):ℝ)≤(N:ℝ)^41 := by
    simp only [FutureBinIdx,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    have hn2 : (2:ℝ)≤N := by exact_mod_cast h2
    calc
      _ ≤ (N:ℝ)^10*((N:ℝ)^10*((N:ℝ)^10*((N:ℝ)^10*N))) := by gcongr
      _ = _ := by ring
  have hpaid : (N:ℝ)^41≤Real.exp (likelihoodScale N) := by simpa only [one_mul] using hNp N (by omega)
  refine ⟨⋂ p,G p,future_bin_union _ a 41 hCard hpaid (G:=G) (fun p=>(hG p).1),?_⟩
  intro w hw p hv
  exact (hG p).2 w ((mem_iInter.mp hw) p) hv
end ChaosF.Proofs
