module
public import ChaosF.Section6.Proofs.CurrentProtectedEdges
public import ChaosF.Section6.Proofs.CurrentMatchingCover
public import ChaosF.Section6.Proofs.CurrentSignedClip
public import ChaosF.Section7.Proofs.SignedInducedCover

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- All current visits are in the retained coarse graph; discarded
vertices have degree zero, and no extra event is spent on colouring. -/
theorem current_protected_matching {F : Pred} {N : ℕ} (L : Restart N) (Zh : Config N)
    (S : Finset (Fin N)) (A : ℝ) (hA : 20≤A) (m : ℕ) (hR : 0<scRf N)
    (Λ : ℝ) (hL : L.Ok F Λ) (hS : S⊆F.canon L.I.a Zh (A+4) m) :
    let E := currentVisitEdges (F:=F) L Zh S
    ∃ (n : Fin (2*m*(m+1)+1)→ℕ) (M : ∀ r,Fin (n r)→Fin N×Fin N),
      (∀ r,IsMatching (M r) ∧ ∀ e,M r e∈E) ∧
      ∀ a∈E,∃! p : (r : Fin (2*m*(m+1)+1))×Fin (n r),M p.1 p.2=a := by
  intro E
  let G := signedRetainedGraph (F:=F) L.I.a (A+4) Zh S
  have hdeg (i : Fin N) : (G.neighborFinset i).card≤m := by
    by_cases hi : i∈S
    · have hsub : G.neighborFinset i⊆F.ccomp L.I.a Zh (A+4) i := by
        intro j hj
        have hh := (signed_retained_adj L.I.a (A+4) Zh S i j).mp ((G.mem_neighborFinset i j).mp hj)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2.2.reachable⟩
      exact (Finset.card_le_card hsub).trans (mem_filter.mp (hS hi)).2.1
    · have hh : G.neighborFinset i=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi ((signed_retained_adj L.I.a (A+4) Zh S i j).mp ((G.mem_neighborFinset i j).mp hj)).1
      simp [hh]
  refine current_matching_cover G E m ?_ hdeg
  intro x hx
  obtain ⟨hmem,hlt,hvisit⟩ := Finset.mem_filter.mp hx
  have hS' := Finset.mem_product.mp hmem
  refine ⟨hlt,(signed_retained_adj L.I.a (A+4) Zh S x.1 x.2).mpr ⟨hS'.1,hS'.2,?_⟩⟩
  obtain ⟨t,ht,hv⟩ := hvisit
  rw [Pred.cgraph,SimpleGraph.fromRel_adj]
  exact ⟨ne_of_lt hlt,Or.inl ⟨t,⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩,
    hv.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)⟩⟩

/-- Restriction of an ordered double sum to a fixed edge predicate. -/
theorem current_upper_sum_filter {N : ℕ} (S : Finset (Fin N))
    (V : Fin N→Fin N→Prop) (f : Fin N→Fin N→ℝ)
    (hzero : ∀ i∈S,∀ j∈S,¬V i j→f i j=0) :
    ∑ i∈S,∑ j∈S.filter (fun j=>i<j),f i j =
      ∑ a∈(S.product S).filter (fun a=>a.1<a.2 ∧ V a.1 a.2),f a.1 a.2 := by
  have hEq : ∑ i∈S,∑ j∈S.filter (fun j=>i<j),f i j =
      ∑ a∈(S.product S).filter (fun a=>a.1<a.2),f a.1 a.2 := by
    simp only [Finset.sum_filter]
    exact (Finset.sum_product S S (fun a : Fin N×Fin N=>if a.1<a.2 then f a.1 a.2 else 0)).symm
  rw [hEq]
  symm
  apply Finset.sum_subset
  · intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2.1⟩
  · intro a ha hnot
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp ha
    have hm' := Finset.mem_product.mp hm
    exact hzero a.1 hm'.1 a.2 hm'.2 (fun h=>hnot (Finset.mem_filter.mpr ⟨hm,hl,h⟩))

set_option maxHeartbeats 750000 in
/-- Outside the protected visit all time integrands vanish. -/
theorem current_protected_zero {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1)
    (i j : Fin N) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hR : 0<scRf N)
    (he : 0<F.E.ε N) (heρ : F.E.ε N≤scRho N) (hρR : scRho N≤scRf N)
    (h₁ : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤scRf N)
    (h₂ : ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh j i t‖≤scRf N)
    (hv : ¬currentVisit (F:=F) L Zh i j) :
    currentSignedWeight F L χ Zh (shift Zh ξ) i j=0 := by
  unfold currentSignedWeight Pred.workAt
  have hpoint (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :=
    current_signed_coarse_gate F L χ Zh ξ hξ i j P Bs T pad Cf cf Λ hF hL hexp hR he heρ hρR t ht
      (h₁ t ht) (h₂ t ht) (lt_of_not_ge (fun h=>hv ⟨t,ht,h⟩))
  have hz (g : ℝ→Pos) (hg : ∀ t∈Icc L.I.a L.I.b, fineK F.E F.Kt N (g t)=0) :
      (∫ t in Icc L.I.a L.I.b, inner ℝ (fineK F.E F.Kt N (g t))
        (F.coef L.I.a (shift Zh ξ) i j t))=0 := by
    calc
      _ = ∫ _ : ℝ in Icc L.I.a L.I.b,(0:ℝ) :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun t ht=>by rw [hg t ht]; simp))
      _ = 0 := integral_zero _ _
  rw [hz _ (fun t ht=>(hpoint t ht).1),hz _ (fun t ht=>(hpoint t ht).2)]
  ring

set_option maxHeartbeats 750000 in
/-- The physical work sum equals the sum over the preselected
coarse visit edges for every supported offset array. -/
theorem current_protected_sum_eq {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1)
    (S : Finset (Fin N)) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hR : 0<scRf N)
    (he : 0<F.E.ε N) (heρ : F.E.ε N≤scRho N) (hρR : scRho N≤scRf N)
    (hcur : ∀ i∈S,∀ j∈S,∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖≤scRf N) :
    ∑ i∈S,∑ j∈S.filter (fun j=>i<j),currentSignedWeight F L χ Zh (shift Zh ξ) i j =
      ∑ a∈currentVisitEdges (F:=F) L Zh S,currentClippedPairValue F L χ Zh a.1 a.2 (ξ a.1,ξ a.2) := by
  let f : Fin N→Fin N→ℝ := fun i j=>currentSignedWeight F L χ Zh (shift Zh ξ) i j
  have hz : ∀ i∈S,∀ j∈S,¬currentVisit (F:=F) L Zh i j→f i j=0 := by
    intro i hi j hj hv
    exact current_protected_zero (F:=F) L χ Zh ξ hξ i j P Bs T pad Cf cf Λ hF hL hexp hR he heρ hρR
      (hcur i hi j hj) (hcur j hj i hi) hv
  have hEq : ∑ i∈S,∑ j∈S.filter (fun j=>i<j),f i j =
      ∑ a∈currentVisitEdges (F:=F) L Zh S,f a.1 a.2 :=
    current_upper_sum_filter S (currentVisit (F:=F) L Zh) f hz
  change (∑ i∈S,∑ j∈S.filter (fun j=>i<j),f i j)=_
  calc
    _ = ∑ a∈currentVisitEdges (F:=F) L Zh S,f a.1 a.2 := hEq
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have hlt : a.1<a.2 := (Finset.mem_filter.mp ha).2.1
      have h₁ : currentPairValue F L χ Zh a.1 a.2 (ξ a.1,ξ a.2)=f a.1 a.2 :=
        current_pair_value_eq F L χ Zh a.1 a.2 (ne_of_lt hlt) ξ
      have h₂ : currentClippedPairValue F L χ Zh a.1 a.2 (ξ a.1,ξ a.2)=
          currentPairValue F L χ Zh a.1 a.2 (ξ a.1,ξ a.2) :=
        current_clipped_pair_value_eq F L χ Zh a.1 a.2 (ξ a.1,ξ a.2) (hξ a.1) (hξ a.2)
      exact (h₂.trans h₁).symm
end ChaosF.Proofs
