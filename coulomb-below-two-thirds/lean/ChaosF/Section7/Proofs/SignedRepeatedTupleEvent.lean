module

public import ChaosF.Section7.Proofs.SignedRetainedPlacement

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Positive test for a repeated-source cost on an actual retained tree.
The cost contributes its sup norm to incidence and its true mixed
moment to the leading term. The event works for every retained list. -/
theorem signed_repeated_tuple_event {F : Pred} {N m : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hL : L.Ok F Λ) (hpad : scTau N ≤ pad/2) (hA : 0 ≤ A) (hΛ : 0 ≤ Λ)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (n : ℕ) (hn : 1 ≤ n)
    (parent : Fin m → Fin (m+1)) (hp : ∀ j, (parent j).val < j.val+1)
    (kind : Fin m → SignedEdgeKind) (swap : Fin m → Bool)
    (g q : (Fin (m+1) → Phase) → ℝ) (hg : Measurable g) (hq : Measurable q)
    (G M : ℝ) (hG : 0 ≤ G) (hM : 0 ≤ M) (hcap : ∀ z, 0 ≤ g z ∧ g z ≤ G)
    (hqCap : ∀ z, 0 ≤ q z ∧ q z ≤ 1)
    (hfactor : ∀ (Z : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Z A Λ S →
      ∀ t : Fin (m+1) → Fin N, (∏ j, (if swap j then
        signedRetainedEdge (F:=F) L A Z S (kind j) (t j.succ) (t (parent j)) else
        signedRetainedEdge (F:=F) L A Z S (kind j) (t (parent j)) (t j.succ))) ≤ q (Z ∘ t))
    (hmean : (∫ z, q z*g z ∂(Measure.pi fun _ : Fin (m+1) => μ)) ≤ M) :
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ Q : Set (Config N), MeasurableSet Q ∧ ν Qᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈Q, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      ∀ w : (Fin (m+1) → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
      let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
      (∑ t : Fin (m+1) → Fin N, if Function.Injective t then
        w t*(∏ j, K j (t (parent j)) (t j.succ))*g (Z ∘ t) else 0) ≤
        2*Real.exp 1*((N:ℝ)^(m+1)*M)+2*(n:ℝ)*((m:ℝ)+1)*(((m:ℝ)+1)*Λ^m*G) := by
  classical
  let f := fun z => q z*g z
  have hwin := signed_suffix_subset hL
  have hf : Measurable f := hq.mul hg
  have hfc (z) : 0 ≤ f z ∧ f z ≤ G :=
    ⟨mul_nonneg (hqCap z).1 (hcap z).1,
      (mul_le_of_le_one_left (hcap z).1 (hqCap z).2).trans (hcap z).2⟩
  obtain ⟨Q,hQ,hQP,hQt⟩ := coarse_tuple_test μ N (m+1) n (by omega) hn f hf G hG hfc M hM hmean
  refine ⟨Q,hQ,hQP,?_⟩
  intro Z hZ S hS w hw
  let K := fun j i l => if swap j then signedRetainedEdge (F:=F) L A Z S (kind j) l i
        else signedRetainedEdge (F:=F) L A Z S (kind j) i l
  let U := fun t : Fin (m+1) → Fin N => ∏ j, K j (t (parent j)) (t j.succ)
  have hn (j i l) : 0 ≤ K j i l := by
    have hr := (signed_retained_edge_rows L P Bs T pad Cf cf A Λ h hwin Z S hS hΛ (kind j)).1
    unfold K
    split_ifs <;> apply hr
  have hU (t) : 0 ≤ U t := Finset.prod_nonneg fun j _ => hn j _ _
  let v := fun t => w t*signedRetainedRatio (U t) (q (Z ∘ t))
  have hr (t) := signed_retained_ratio (U t) (q (Z ∘ t)) (hU t) (hfactor Z S hS t)
  have hv (t) : 0 ≤ v t ∧ v t ≤ 1 :=
    ⟨mul_nonneg (hw t).1 (hr t).1.1, (mul_le_of_le_one_right (hw t).1 (hr t).1.2).trans (hw t).2⟩
  have hfEq (t) : v t*coarseTupleValue f t Z =
      if Function.Injective t then w t*U t*g (Z ∘ t) else 0 := by
    have he := (hr t).2
    by_cases ht : Function.Injective t
    · simp only [coarseTupleValue,ht,if_true,f]
      change (w t*signedRetainedRatio (U t) (q (Z ∘ t)))*(q (Z ∘ t)*g (Z ∘ t)) = _
      rw [show (w t*signedRetainedRatio (U t) (q (Z ∘ t)))*(q (Z ∘ t)*g (Z ∘ t)) =
        w t*(signedRetainedRatio (U t) (q (Z ∘ t))*q (Z ∘ t))*g (Z ∘ t) by ring,he]
    · simp [coarseTupleValue,ht]
  have hinc' (i) :
      (∑ t∈Finset.univ.filter (fun t : Fin (m+1) → Fin N => i∈Finset.univ.image t),
        v t*coarseTupleValue f t Z) ≤ ((m:ℝ)+1)*Λ^m*G := by
    simp_rw [hfEq]
    refine (Finset.sum_le_sum (fun t _ => show
      (if Function.Injective t then w t*U t*g (Z ∘ t) else 0) ≤ w t*U t*G from ?_)).trans ?_
    · split_ifs
      · exact mul_le_mul_of_nonneg_left (hcap _).2 (mul_nonneg (hw t).1 (hU t))
      · exact mul_nonneg (mul_nonneg (hw t).1 (hU t)) hG
    · rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (signed_retained_tree_incidence L P Bs T pad Cf cf A Λ h hwin Z S hS hΛ parent hp kind swap w hw i) hG
  have hh := hQt Z hZ v hv (((m:ℝ)+1)*Λ^m*G) (by positivity) hinc'
  simpa only [hfEq,Nat.cast_succ] using hh

end ChaosF.S7
