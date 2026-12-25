module
public import ChaosF.Section5.Proofs.BallVisitTripleMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

/-- Simultaneous weighted triples over the prescribed union catalogue,
with adaptive masks on the actual coefficient edges. -/
theorem ball_visit_triple_test {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N K : ℕ} (hN : 2≤N) {a : ℝ} (ha : 0<a)
    (A : Finset Pos→Set α) (hA : ∀ Cs,MeasurableSet (A Cs))
    (W B : α→α→ℝ) (M m b : ℝ) (hM : 0≤M) (hm : 0≤m) (hb : 0≤b)
    (hW : Measurable (Function.uncurry W)) (hB : Measurable (Function.uncurry B))
    (hWb : ∀ x y,0≤W x y ∧ W x y≤M) (hBb : ∀ x y,0≤B x y ∧ B x y≤1)
    (hWs : ∀ x y,W x y=W y x)
    (hWmean : ∀ x,∫ y,W x y ∂μ≤m) (hBmean : ∀ x,∫ y,B x y ∂μ≤b) :
    let P := Measure.pi (fun _ : Fin N=>μ)
    let n := ballVisitConfidence N K a
    ∃ G : Set (Fin N→α),MeasurableSet G ∧ P Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
      ∀ Z∈G,∀ Cs∈ballVisitCatalogue N K,∀ w : BallTriple N→ℝ,(∀ p,0≤w p ∧ w p≤1)→
        ∀ J : ℝ,0≤J→
          (∀ j,∑ p∈Finset.univ.filter (fun p=>j∈ballTripleSupport p),w p*ballTripleTerm (A Cs) W B p Z≤J)→
            ∑ p,w p*ballTripleTerm (A Cs) W B p Z≤4*Real.exp 1*((N:ℝ)^3*μ.real (A Cs)*m*b)+6*(n:ℝ)*J := by
  intro P n
  have hcard (p : BallTriple N) : (ballTripleSupport p).card≤3 := by
    unfold ballTripleSupport
    exact (Finset.card_insert_le _ _).trans (by
      have h := Finset.card_insert_le p.2.1 ({p.2.2}:Finset (Fin N))
      simp at h
      omega)
  have hVm (Cs : Finset Pos) (p : BallTriple N) : Measurable (ballTripleTerm (A Cs) W B p) := by
    by_cases hdis : p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2
    · have he : ballTripleTerm (A Cs) W B p=(fun Z=>if Z p.1∈A Cs ∨ Z p.2.1∈A Cs then
          W (Z p.1) (Z p.2.1)*B (Z p.1) (Z p.2.2) else 0) := by
        funext Z
        simp [ballTripleTerm,hdis.1,hdis.2.1,hdis.2.2]
      rw [he]
      exact Measurable.ite ((hA Cs).preimage (measurable_pi_apply p.1) |>.union
        ((hA Cs).preimage (measurable_pi_apply p.2.1)))
        ((hW.comp (show Measurable (fun Z : Fin N→α=>(Z p.1,Z p.2.1)) from (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2.1))).mul
          (hB.comp (show Measurable (fun Z : Fin N→α=>(Z p.1,Z p.2.2)) from (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2.2)))) measurable_const
    · have he : ballTripleTerm (A Cs) W B p=fun _=>0 := by funext Z; exact if_neg (fun h=>hdis ⟨h.1,h.2.1,h.2.2.1⟩)
      rw [he]
      exact measurable_const
  have hVb (Cs : Finset Pos) (p : BallTriple N) (Z : Fin N→α) :
      0≤ballTripleTerm (A Cs) W B p Z ∧ ballTripleTerm (A Cs) W B p Z≤M := by
    unfold ballTripleTerm
    split
    · exact ⟨mul_nonneg (hWb _ _).1 (hBb _ _).1,
        (mul_le_of_le_one_right (hWb _ _).1 (hBb _ _).2).trans (hWb _ _).2⟩
    · exact ⟨le_rfl,hM⟩
  have hdep (Cs : Finset Pos) (p : BallTriple N) (Z Z' : Fin N→α)
      (he : ∀ j∈ballTripleSupport p,Z j=Z' j) : ballTripleTerm (A Cs) W B p Z=ballTripleTerm (A Cs) W B p Z' := by
    unfold ballTripleTerm
    rw [he p.1 (by simp [ballTripleSupport]),he p.2.1 (by simp [ballTripleSupport]),he p.2.2 (by simp [ballTripleSupport])]
  obtain ⟨G,hGm,hGp,hG⟩ := ball_visit_family_test μ hN (d:=3) (K:=K) (by norm_num) ha
    ballTripleSupport hcard (fun Cs=>ballTripleTerm (A Cs) W B) hVm (fun Cs p Z=>(hVb Cs p Z).1)
    (fun Cs p=>visit_integrable_bounded P _ (hVm Cs p) M (hVb Cs p)) hdep
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ Cs hCs w hw J hJ hrow
  have h := hG Z hZ Cs hCs w hw J hJ hrow
  have hmean' : (∑ p : BallTriple N,∫ X,ballTripleTerm (A Cs) W B p X ∂P)≤
      (N:ℝ)^3*(2*μ.real (A Cs)*m*b) := by
    calc
      _ ≤ ∑ _p : BallTriple N,2*μ.real (A Cs)*m*b := Finset.sum_le_sum fun p _=>
        ball_triple_mean μ (A Cs) (hA Cs) W B M m b hM hm hb hW hB hWb hBb hWs hWmean hBmean p
      _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,pow_succ,mul_assoc]
  have hh := mul_le_mul_of_nonneg_left hmean' (show 0≤2*Real.exp 1 by positivity)
  change _≤2*Real.exp 1*(∑ p : BallTriple N,∫ X,ballTripleTerm (A Cs) W B p X ∂P)+2*(n:ℝ)*((3:ℕ):ℝ)*J at h
  norm_num at h
  linarith only [h,hh]

end ChaosF.Proofs
