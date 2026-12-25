module
public import ChaosF.Section4.Proofs.FrameNearLists
public import ChaosF.Section4.Proofs.FrameNearWorkSplit
public import ChaosF.Section4.Proofs.FrameNearSum
public import ChaosF.Gen.EnvVel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

set_option maxHeartbeats 650000 in
/-- Deterministic intersection and summation of the four list outputs.
Each output retains its own component-size cap. -/
theorem frame_near_assemble {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {N : ℕ} (hN : 2≤N)
    {Bs : ℕ→ℝ} {Kt : Pos→Pos} (hsm : IsSmoothed Bs (E.K N) (scRho N) Kt)
    (hε : 0<E.ε N) (hρ : 0<scRho N) (hερ : E.ε N≤scRho N) (hρτ : scRho N≤scTau N)
    (Z : ℝ→Config N) (te : ℝ) (hte : te∈Icc 0 E.T) (R : Run N)
    (hI : innerLen E.T N∈Icc (scH N/2) (scH N))
    (hA : avgLen E.T N∈Icc (scTau N/2) (scTau N))
    (hOlen : outerLen E.T N=(nInner E.T N:ℝ)*innerLen E.T N)
    (hni : 1≤nInner E.T N) (hna : 1≤nAvg E.T N)
    {Λs Λm Λf Λo Λ : ℝ} {ms mm mf mo : ℕ}
    (hΛ : (Λs+Λm)+(Λf+Λo)≤Λ)
    (P : ℝ→ℝ) (es em ef eo : ℝ)
    (hS : ∀ j<nSteps (innerLen E.T N) te, let I := R.inner E Z te j
      ∃ S : Finset (Fin N), I.IsList Z Λs ms S ∧ ∀ S'⊆S,I.IsList Z Λ ms S'→
        |I.work E (nearK E χ N) S' Z-I.work E (nearK E χ N) S' (I.ref E Z false)|≤es)
    (hM : ∀ j<nSteps (innerLen E.T N) te, let I := R.inner E Z te j
      ∃ S : Finset (Fin N), I.IsList Z Λm mm S ∧ ∀ S'⊆S,I.IsList Z Λ mm S'→
        |I.work E (midK χ Kt N) S' (I.ref E Z false)-(P I.a-P I.b)|≤em)
    (hF : ∃ S : ℕ→Finset (Fin N), (∀ j<nSteps (innerLen E.T N) te,(R.inner E Z te j).IsList Z Λf mf (S j)) ∧
      ∀ S' : ℕ→Finset (Fin N), (∀ j<nSteps (innerLen E.T N) te,S' j⊆S j ∧ (R.inner E Z te j).IsList Z Λ mf (S' j)) →
        ∀ g : ℕ, |∑ j∈(Finset.range (nSteps (innerLen E.T N) te)).filter (fun j=>j/(nAvg E.T N*nInner E.T N)=g),
          (R.inner E Z te j).work E (fineK E Kt N) (S' j) ((R.inner E Z te j).ref E Z false)|≤ef)
    (hO : ∃ S : ℕ→Finset (Fin N), (∀ j<nSteps (innerLen E.T N) te,(R.inner E Z te j).IsList Z Λo mo (S j)) ∧
      ∀ S' : ℕ→Finset (Fin N), (∀ j<nSteps (innerLen E.T N) te,S' j⊆S j ∧ (R.inner E Z te j).IsList Z Λ mo (S' j)) →
        |(∫ u in (0:ℝ)..te,scoreSumS E.s E.f (nearK E χ N) u (Z u))-
          ∑ j∈Finset.range (nSteps (innerLen E.T N) te),(R.inner E Z te j).work E (nearK E χ N) (S' j) Z|≤eo) :
    let m := nSteps (innerLen E.T N) te
    let g := m/(nAvg E.T N*nInner E.T N)+1
    |∫ u in (0:ℝ)..te,scoreSumS E.s E.f (nearK E χ N) u (Z u)|≤
      eo+(m:ℝ)*(es+em)+|P 0|+|P te|+(g:ℝ)*ef := by
  intro m g
  let l := innerLen E.T N
  let I := R.inner E Z te
  let k := nAvg E.T N*nInner E.T N
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<scH N := Real.rpow_pos_of_pos hn0 _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn0 _
  have hl : 0<l := (half_pos hh).trans_le hI.1
  obtain ⟨Sf,hSf,hFcmp⟩ := hF
  obtain ⟨So,hSo,hOcmp⟩ := hO
  choose Ss hSs hScmp using hS
  choose Sm hSm hMcmp using hM
  have hcommon (j : ℕ) (hj : j<m) : ∃ S : Finset (Fin N),
      (S⊆Ss j hj ∧ (I j).IsList Z Λ ms S) ∧ (S⊆Sm j hj ∧ (I j).IsList Z Λ mm S) ∧
      (S⊆Sf j ∧ (I j).IsList Z Λ mf S) ∧ (S⊆So j ∧ (I j).IsList Z Λ mo S) := by
    have hP : 0≤(I j).P := by
      change 0≤likelihoodScale N+((R.bare E Z te l (scH N) (scd N) j).touched Z).card
      positivity
    exact frame_list_four hP hΛ (hSs j hj) (hSm j hj) (hSf j hj) (hSo j hj)
  choose S hS' using hcommon
  let S' := fun j=>if hj : j<m then S j hj else ∅
  have hs (j : ℕ) (hj : j<m) :
      (S' j⊆Ss j hj ∧ (I j).IsList Z Λ ms (S' j)) ∧
      (S' j⊆Sm j hj ∧ (I j).IsList Z Λ mm (S' j)) ∧
      (S' j⊆Sf j ∧ (I j).IsList Z Λ mf (S' j)) ∧
      (S' j⊆So j ∧ (I j).IsList Z Λ mo (S' j)) := by
    simpa [S',hj] using hS' j hj
  let W := fun j=>(I j).work E (nearK E χ N) (S' j) Z
  let Mid := fun j=>(I j).work E (midK χ Kt N) (S' j) ((I j).ref E Z false)
  let Fine := fun j=>(I j).work E (fineK E Kt N) (S' j) ((I j).ref E Z false)
  have hO' := hOcmp S' (fun j hj=>(hs j hj).2.2.2)
  have hF' := hFcmp S' (fun j hj=>(hs j hj).2.2.1)
  have hS'' (j : ℕ) (hj : j<m) : |W j-(Mid j+Fine j)|≤es := by
    obtain ⟨_,_,hmid,hmem⟩ := frame_near_endpoints hl hte.1
    have hja : (I j).a=frameNearEnd l te j := (hmid j hj).1.symm
    have hjb : (I j).b=frameNearEnd l te (j+1) := (hmid j hj).2.symm
    have ha : (I j).a∈Icc 0 E.T := by rw [hja]; exact ⟨(hmem j).1,(hmem j).2.trans hte.2⟩
    have hb : (I j).b∈Icc 0 E.T := by rw [hjb]; exact ⟨(hmem (j+1)).1,(hmem (j+1)).2.trans hte.2⟩
    have hab : (I j).a≤(I j).b := by
      rw [hja,hjb]
      exact min_le_min (by push_cast; nlinarith) le_rfl
    have hsub : Icc (I j).a (I j).b⊆Icc 0 E.T := fun u hu=>⟨ha.1.trans hu.1,hu.2.trans hb.2⟩
    have hz := frame_near_ref_cont hE (I j) Z ha hsub
    have hsplit := frame_near_work_split hE hχ hN hsm hε hρ hερ hρτ
      (I j) Z ((I j).ref E Z false) (S' j) hab hsub hz
    change (I j).work E (nearK E χ N) (S' j) ((I j).ref E Z false)=Mid j+Fine j at hsplit
    have hh := hScmp j hj (S' j) (hs j hj).1.1 (hs j hj).1.2
    change |W j-(I j).work E (nearK E χ N) (S' j) ((I j).ref E Z false)|≤es at hh
    rwa [hsplit] at hh
  have hM'' (j : ℕ) (hj : j<m) : |Mid j-(P (startOf l j)-P (endOf l te j))|≤em :=
    hMcmp j hj (S' j) (hs j hj).2.1.1 (hs j hj).2.1.2
  have hcounts := frame_near_partition_counts hN hte hI hA hOlen hni hna
  exact frame_near_sum hl hte.1 k g hcounts.2.2 W Mid Fine P _ eo es em ef hO' hS'' hM'' hF'

end ChaosF.Proofs
