module
public import ChaosF.Section5.Proofs.FutureStepGrid
public import ChaosF.Section5.Proofs.FutureEndpointLaw
public import ChaosF.Section6.Proofs.TestedFamily

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- Pull back the endpoint product tests to the finite deterministic
family of issuing times, then form the exact Tested predicate.
Both arrays are covered, including the shortened step at te. -/
theorem future_tested_endpoint (T pad Cf cf a : ℝ) (hT : 0<T) :
    ∃ mt N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N≥N₀,2≤N →
      ∀ P : ℝ→Config N→Prop,
      (∀ t∈Icc 0 T,∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw E.f t N) G ∧
        ∀ w∈G,P t w) →
      Tested E a mt (fun Z te=>∀ j<nSteps (innerLen T N) te,∀ (back : Bool),
        let l := innerLen T N
        let s := startOf l j
        let t := endOf l te j
        P t (fun i=>E.φ t (if back then t else s) (Z (if back then t else s) i))) := by
  classical
  obtain ⟨k,Ng,hGrid⟩ := future_inner_step_grid T hT
  obtain ⟨Nt,hTest⟩ := tested_of_family_proof a (k+1)
  obtain ⟨Np,hPart⟩ := partition_lengths_proof T hT
  refine ⟨k+1,max Np (max Ng Nt),?_⟩
  intro E hE hET N hN h2 P hP
  obtain ⟨F,hFcard,hFbounds,hF⟩ := hGrid N (by omega) h2
  let ι := (↑F : Type)×Bool
  have hι : (Fintype.card ι:ℝ)≤(N:ℝ)^(k+1) := by
    have hn : (2:ℝ)≤N := by exact_mod_cast h2
    unfold ι
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    exact mul_le_mul hFcard hn (by norm_num) (by positivity)
  have hbound (p : (↑F : Type)) : 0≤p.val.1 ∧ p.val.1≤p.val.2 ∧ p.val.2≤T ∧ p.val.2-p.val.1≤scH N :=
    hFbounds p.val p.property
  have hgood (p : ↑F) : ∃ G : Set (Config N),SampleGood (a+1) 1 (productLaw E.f p.val.2 N) G ∧ ∀ w∈G,P p.val.2 w :=
    hP p.val.2 ⟨(hbound p).1.trans (hbound p).2.1,(hbound p).2.2.1⟩
  choose G hG hPG using hgood
  let I := fun p : ↑F=>({a:=p.val.1,b:=p.val.2,h:=scH N,d:=scd N,J:=∅,P:=0}:Step N)
  have hI (p : ↑F) : (I p).InTime E.T := ⟨(hbound p).1,(hbound p).2.1,by rw [hET]; exact (hbound p).2.2.1,(hbound p).2.2.2⟩
  let s := fun p : ι=>(I p.1).from' p.2
  let H := fun p : ι=>((fun w : Config N=>fun i=>(I p.1).path E p.2 (I p.1).b (w i)) ⁻¹' G p.1)
  have hH (p : ι) : s p∈Icc 0 E.T ∧ SampleGood (a+1) 1 (productLaw E.f (s p) N) (H p) := by
    refine ⟨?_,future_endpoint_law hE (I p.1) (hI p.1) (a+1) (G p.1) (hG p.1) p.2⟩
    have h := hI p.1
    rcases p with ⟨x,back⟩
    cases back <;> simp [s,Step.from',Set.mem_Icc]
    · exact ⟨h.start,h.order.trans h.stop⟩
    · exact ⟨h.start.trans h.order,h.stop⟩
  apply hTest E N (by omega) h2 ι hι s H hH
  intro te hte Z hZ hpass j hj back
  have hte' : te∈obsMesh T N := by rw [←hET]; exact hte
  let p : ↑F := ⟨(startOf (innerLen T N) j,endOf (innerLen T N) te j),hF te hte' j hj⟩
  have hte0 : 0≤te := by
    obtain ⟨n,he⟩ := hte'
    rw [he]
    exact le_min hT.le (by positivity)
  obtain ⟨_,_,_,_,_,hL,_,_,_⟩ := hPart N (by omega)
  have hpos : 0 < innerLen T N := by
    have hp : 0<scH N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
    exact (half_pos hp).trans_le hL.1
  obtain ⟨ha,hord,hb,hl⟩ := future_step_grid_bounds (innerLen T N) te hpos hte0 j hj
  have hs : s (p,back)≤te := by cases back <;> simp [s,I,p,Step.from',hb,hord.trans hb]
  have hh := hpass (p,back) hs
  apply hPG p
  exact hh
end ChaosF.Proofs
