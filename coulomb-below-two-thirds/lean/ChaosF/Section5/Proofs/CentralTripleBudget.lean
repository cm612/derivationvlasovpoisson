module
public import ChaosF.Section5.Proofs.CentralTupleBudget

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Finset
open scoped ENNReal

/-- Distinct three-label terms, with either the full or the
position-restricted visit weight. -/
theorem central_triple_budget {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (W D : α→α→ℝ) (MW MD mW mD : ℝ)
    (hW : CentralKernelData μ W MW mW) (hD : CentralKernelData μ D MD mD) (N n : ℕ) (hn : 1≤n) :
    ∃ G : Set (Fin N→α),MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ w∈G,FutureTupleBudget ballTripleSupport
        (fun p=>ballTripleTerm (Set.univ : Set α) W D p w) ((N:ℝ)^3*(mW*mD)) n 3 := by
  let P := Measure.pi (fun _ : Fin N=>μ)
  let F := fun p : BallTriple N=>ballTripleTerm (Set.univ : Set α) W D p
  have hcard (p : BallTriple N) : (ballTripleSupport p).card≤3 := by
    unfold ballTripleSupport
    exact (Finset.card_insert_le _ _).trans (by
      have h := Finset.card_insert_le p.2.1 ({p.2.2}:Finset (Fin N))
      simp at h
      omega)
  have hWm (i j : Fin N) : Measurable (fun w : Fin N→α=>W (w i) (w j)) :=
    hW.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hDm (i j : Fin N) : Measurable (fun w : Fin N→α=>D (w i) (w j)) :=
    hD.meas.comp (show Measurable (fun w : Fin N→α=>(w i,w j)) from (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hEq (p : BallTriple N) (w : Fin N→α) : F p w=if p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2 then
      W (w p.1) (w p.2.1)*D (w p.1) (w p.2.2) else 0 := by
    simp [F,ballTripleTerm]
  have hFm (p : BallTriple N) : Measurable (F p) := by
    by_cases hp : p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2
    · have he : F p=(fun w=>W (w p.1) (w p.2.1)*D (w p.1) (w p.2.2)) := funext fun w=>by rw [hEq,if_pos hp]
      rw [he]
      exact (hWm _ _).mul (hDm _ _)
    · have he : F p=(fun _=>0) := funext fun w=>by rw [hEq,if_neg hp]
      rw [he]
      exact measurable_const
  have hFb (p : BallTriple N) (w : Fin N→α) : 0≤F p w ∧ F p w≤MW*MD := by
    rw [hEq]
    split
    · exact ⟨mul_nonneg (hW.bound _ _).1 (hD.bound _ _).1,
        mul_le_mul (hW.bound _ _).2 (hD.bound _ _).2 (hD.bound _ _).1 hW.Mpos⟩
    · exact ⟨le_rfl,by positivity [hW.Mpos,hD.Mpos]⟩
  have hdep (p : BallTriple N) (w w' : Fin N→α) (he : ∀ i∈ballTripleSupport p,w i=w' i) : F p w=F p w' := by
    rw [hEq,hEq,he p.1 (by simp [ballTripleSupport]),he p.2.1 (by simp [ballTripleSupport]),he p.2.2 (by simp [ballTripleSupport])]
  have hmean (p : BallTriple N) : ∫ w,F p w ∂P≤mW*mD := by
    by_cases hp : p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2
    · simp_rw [hEq,if_pos hp]
      exact future_tuple_two μ p.1 p.2.1 p.2.2 hp.1 hp.2.1 hp.2.2 W D MW MD mW mD
        hW.Mpos hD.Mpos hW.mpos hD.mpos hW.meas hD.meas hW.bound hD.bound hW.mean hD.mean
    · simp_rw [hEq,if_neg hp]
      simp only [integral_zero]
      exact mul_nonneg hW.mpos hD.mpos
  obtain ⟨G,hGm,hGp,hG⟩ := RepulsiveChaos.disjoint_tuple_test μ (d:=3) (n:=n) (by norm_num) hn
    ballTripleSupport hcard F hFm (fun p w=>(hFb p w).1)
    (fun p=>visit_integrable_bounded P _ (hFm p) _ (hFb p)) hdep
  refine ⟨G,hGm,hGp,?_⟩
  intro w hw v hv J hJ hi
  have hsum : (∑ p : BallTriple N,∫ w,F p w ∂P)≤(N:ℝ)^3*(mW*mD) :=
    (sum_le_sum fun p _=>hmean p).trans_eq (by
      have hc : Fintype.card (BallTriple N)=N^3 := by simp [BallTriple,pow_succ]; ring
      rw [sum_const,nsmul_eq_mul,card_univ,hc,Nat.cast_pow])
  exact (hG w hw v hv J hJ hi).trans (by nlinarith only [mul_le_mul_of_nonneg_left hsum (show 0≤2*Real.exp 1 by positivity)])

/-- Apply to an actual adaptive array, with no deletion of the last
source label. -/
theorem central_triple_apply {α : Type} {N : ℕ} (w : Fin N→α) (W B : α→α→ℝ)
    (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (D : Fin N→Fin N→ℝ) (hD : ∀ i k,0≤D i k ∧ D i k≤B (w i) (w k)) (hDii : ∀ i,D i i=0)
    (S : Finset (Fin N)) {J L : ℝ} (hJ : 0≤J) (hL : 0≤L)
    (hWrow : ∀ i,∑ j∈S.erase i,W (w i) (w j)≤J)
    (hDrow : ∀ i∈S,∑ k,D i k≤L) (hDcol : ∀ k,∑ i∈S,D i k≤L)
    (m : ℝ) (n : ℕ)
    (hTest : FutureTupleBudget ballTripleSupport (fun p=>ballTripleTerm (Set.univ : Set α) W B p w) m n 3) :
    (∑ i∈S,∑ j∈S.erase i,W (w i) (w j)*∑ k∈univ.erase j,D i k)≤2*Real.exp 1*m+18*(n:ℝ)*J*L := by
  have hh := ball_visit_triple_apply w (Set.univ : Set α) W B hW hWs D hD hDii S hJ hL hWrow hDrow hDcol n (2*Real.exp 1*m)
    (fun v hv J' hJ' hi=> (hTest v hv J' hJ' hi).trans_eq (by ring))
  simpa only [Set.mem_univ,true_or,ite_true] using hh

end ChaosF.Proofs
