module
public import ChaosF.Section5.Proofs.CentralEdgeRows
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

/-- The central-edge lists retain all sources. The incoming bound is
for every source anchor, including one that is itself omitted. -/
theorem central_edge_lists (Bs : ℕ→ℝ) (T pad Cf cf a CM : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ I : Step N,I.Inner→I.InTime T→∀ back,∀ M : Phase→Phase→Phase,IsRecv CM M→
      ∀ Q : Piece,Q.Ok N Bs→Q.Central N→
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧
        ∀ w∈G,let K := C*logScale N^m
          let A := coefA I E back M w
          ∃ D : Finset (Fin N),(D.card:ℝ)≤K*likelihoodScale N ∧
            (∀ i∈Dᶜ,((edges A (Q.tc N) i).card:ℝ)≤K) ∧
            (∀ k,((Dᶜ.filter (fun i=>k∈edges A (Q.tc N) i)).card:ℝ)≤K) ∧
            (∀ i∈Dᶜ,∀ k∈edges A (Q.tc N) i,‖(w i).1-(w k).1‖≤K*scH N) ∧
            ∑ i∈Dᶜ,rowD A Q.ell (Q.tc N) i≤K*(scH N/Q.ell^2) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  obtain ⟨Cd,hCd,kd,Nd,hd⟩ := coef_lists_proof T pad Cf cf (a+1) CM (by positivity)
  obtain ⟨C,Cr,Cs,hC,hCr,hCs,kr,Nr,hr⟩ := coef_envelope_events T pad Cf cf (a+1) CM hpad hCf (by positivity)
  refine ⟨Cd+Cr,by positivity,kd+kr,Nd+Nr,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ hc
  let p := likelihoodScale N
  let L := logScale N
  let h := scH N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL : 1≤L := mid_logScale_one_le N hN
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  obtain ⟨_,htc,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc
  obtain ⟨Gd,hGd,hDd⟩ := hd E hE hET N (by omega) hN I hI ht back M hM
  obtain ⟨hhpad,hU,_,n,_,Gr,hGr,hDr⟩ := hr E hE hET N (by omega) hN I.b htT
  let U := coefEnvelope E N Cf CM I.b
  let μ := markLaw E.f I.b
  refine ⟨Gd∩Gr,⟨hGd.1.inter hGr.1,?_⟩,?_⟩
  · rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGd.2 hGr.2).trans (by simpa only [one_mul] using confidence_two (a:=a) le_rfl hp))
  · intro w hw K A
    obtain ⟨Dd,hDd',_,hddeg,_,hdpos,hdsq⟩ := hDd w hw.1
    obtain ⟨Dr,hDr',hrdeg,_,_,_⟩ := hDr w hw.2
    let D := Dd∪Dr
    have hS₁ : Dᶜ⊆Ddᶜ := by intro i hi; simp [D] at hi ⊢; exact hi.1
    have hS₂ : Dᶜ⊆Drᶜ := by intro i hi; simp [D] at hi ⊢; exact hi.2
    have hKd : Cd*L^kd≤K := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : kd≤kd+kr)) hCd.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCr.le) (by positivity))
    have hKr : Cr*L^kr≤K := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega : kr≤kd+kr)) hCr.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCd.le) (by positivity))
    have hKsum : Cd*L^kd+Cr*L^kr≤K := by
      change _≤(Cd+Cr)*L^(kd+kr)
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hCd.le)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hCr.le)
    have hDcard : (D.card:ℝ)≤K*p := by
      calc
        _ ≤ (Dd.card:ℝ)+(Dr.card:ℝ) := by exact_mod_cast Finset.card_union_le Dd Dr
        _ ≤ Cd*L^kd*p+Cr*L^kr*p := add_le_add hDd' hDr'
        _ = _ := by rw [←add_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hKsum (zero_le_one.trans hp)
    have hdom (i k : Fin N) (hik : i≠k) : ‖A i k‖≤U (w i) (w k) := by
      unfold A coefA
      rw [if_neg hik.symm]
      have he := coef_abs_dominates hE hN I (hET.symm ▸ ht) (hI.1.symm ▸ hh) hε (hI.1.symm ▸ hhpad) back (w i) (w k)
      rw [hI.1] at he
      exact (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left he (zero_le_one.trans (le_max_left _ _))))
    obtain ⟨hrow,hsum⟩ := central_edge_row_budget hN hQ hc A Ddᶜ (show 0≤Cd*L^kd by positivity) hddeg hdsq
    refine ⟨D,hDcard,?_,?_,?_,?_⟩
    · intro i hi
      exact (hrow i (hS₁ hi)).trans hKd
    · intro k
      have hs : Dᶜ.filter (fun i=>k∈edges A (Q.tc N) i)⊆Finset.univ.filter (fun i=>i∉Dr ∧ k≠i ∧ tStar N<U (w k) (w i)) := by
        intro i hi
        obtain ⟨hi,hki⟩ := Finset.mem_filter.mp hi
        obtain ⟨hki₀,hki'⟩ := Finset.mem_filter.mp hki
        have hne := (Finset.mem_erase.mp hki₀).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_compl.mp (hS₂ hi),hne,?_⟩
        have he := (htc.trans_lt hki').trans_le (hdom i k hne.symm)
        exact he.trans_eq (hU (w i) (w k)).2
      have hh : ((Dᶜ.filter (fun i=>k∈edges A (Q.tc N) i)).card:ℝ)≤((Finset.univ.filter (fun i=>i∉Dr ∧ k≠i ∧ tStar N<U (w k) (w i))).card:ℝ) := by exact_mod_cast Finset.card_le_card hs
      exact hh.trans ((hrdeg k).trans hKr)
    · intro i hi k hk
      exact (hdpos i (hS₁ hi) k (htc.trans_lt (Finset.mem_filter.mp hk).2)).trans (mul_le_mul_of_nonneg_right hKd hh.le)
    · have hnn (i : Fin N) : 0≤rowD A Q.ell (Q.tc N) i := by unfold rowD; exact Finset.sum_nonneg fun k _=>by unfold edgeD; positivity
      exact ((Finset.sum_le_sum_of_subset_of_nonneg hS₁ (fun i _ _=>hnn i)).trans hsum).trans
        (mul_le_mul_of_nonneg_right hKd (by positivity))

end ChaosF.Proofs
