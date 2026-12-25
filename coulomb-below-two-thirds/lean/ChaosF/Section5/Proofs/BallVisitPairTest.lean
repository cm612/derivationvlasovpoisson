module
public import ChaosF.Section5.Proofs.BallVisitOccupancy

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

def ballPairSupport {N : ℕ} (p : Fin N×Fin N) : Finset (Fin N) := {p.1,p.2}

noncomputable def ballPairTerm {α : Type} {N : ℕ} (A : Set α) (W : α→α→ℝ)
    (p : Fin N×Fin N) (Z : Fin N→α) : ℝ :=
  if p.1≠p.2 ∧ Z p.1∈A then W (Z p.1) (Z p.2) else 0

/-- Mean of a pair with its first mark constrained to a prescribed
union. Conditional integration pays the visit mean and the area law. -/
theorem ball_pair_mean {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (A : Set α) (hA : MeasurableSet A) (W : α→α→ℝ)
    (M m : ℝ) (hM : 0≤M) (hm : 0≤m) (hW : Measurable (Function.uncurry W))
    (hb : ∀ x y,0≤W x y ∧ W x y≤M) (hmean : ∀ x,∫ y,W x y ∂μ≤m)
    (p : Fin N×Fin N) :
    (∫ Z,ballPairTerm A W p Z ∂Measure.pi (fun _ : Fin N=>μ))≤μ.real A*m := by
  by_cases hp : p.1≠p.2
  · let F := fun x y=>if x∈A then W x y else 0
    have hF : Measurable (Function.uncurry F) :=
      hW.ite (measurable_fst hA) measurable_const
    have hFb (x y : α) : 0≤F x y ∧ F x y≤M := by
      by_cases h : x∈A <;> simp [F,h,hb,hM]
    have he : ballPairTerm A W p=(fun Z=>F (Z p.1) (Z p.2)) := by
      funext Z
      simp [ballPairTerm,F,hp]
    rw [he,CoulombCutoff.integral_pi_pair μ hp F hF M (fun x y=>by rw [abs_of_nonneg (hFb x y).1]; exact (hFb x y).2)]
    have hI : Integrable (A.indicator (fun _=>m)) μ := (integrable_const m).indicator hA
    calc
      _ ≤ ∫ x,A.indicator (fun _=>m) x ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x=>integral_nonneg fun y=>(hFb x y).1)
          hI (ae_of_all _ fun x=>by by_cases hx : x∈A <;> simp [F,hx,hmean x])
      _ = _ := by rw [integral_indicator_const _ hA,smul_eq_mul]
  · simp [ballPairTerm,hp]
    exact mul_nonneg measureReal_nonneg hm

/-- Uniform weighted pair tests for the entire ball-family catalogue.
The later deleted list is an adaptive mask on the full product test. -/
theorem ball_visit_pair_test {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N K : ℕ} (hN : 2≤N) {a : ℝ} (ha : 0<a)
    (A : Finset Pos→Set α) (hA : ∀ Cs,MeasurableSet (A Cs)) (W : α→α→ℝ)
    (M m : ℝ) (hM : 0≤M) (hm : 0≤m) (hW : Measurable (Function.uncurry W))
    (hb : ∀ x y,0≤W x y ∧ W x y≤M) (hmean : ∀ x,∫ y,W x y ∂μ≤m) :
    let P := Measure.pi (fun _ : Fin N=>μ)
    let n := ballVisitConfidence N K a
    ∃ G : Set (Fin N→α), MeasurableSet G ∧ P Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
      ∀ Z∈G,∀ Cs∈ballVisitCatalogue N K,∀ w : (Fin N×Fin N)→ℝ,(∀ p,0≤w p ∧ w p≤1)→
        ∀ J : ℝ,0≤J→
          (∀ j,∑ p∈Finset.univ.filter (fun p=>j∈ballPairSupport p),w p*ballPairTerm (A Cs) W p Z≤J)→
            ∑ p,w p*ballPairTerm (A Cs) W p Z≤2*Real.exp 1*((N:ℝ)^2*μ.real (A Cs)*m)+4*(n:ℝ)*J := by
  intro P n
  have hcard (p : Fin N×Fin N) : (ballPairSupport p).card≤2 := by
    unfold ballPairSupport
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hVm (Cs : Finset Pos) (p : Fin N×Fin N) : Measurable (ballPairTerm (A Cs) W p) := by
    by_cases hp : p.1≠p.2
    · have he : ballPairTerm (A Cs) W p=(fun Z=>if Z p.1∈A Cs then W (Z p.1) (Z p.2) else 0) := by funext Z; simp [ballPairTerm,hp]
      rw [he]
      exact Measurable.ite ((hA Cs).preimage (measurable_pi_apply p.1))
        (hW.comp (show Measurable (fun Z : Fin N→α=>(Z p.1,Z p.2)) from (measurable_pi_apply p.1).prodMk (measurable_pi_apply p.2))) measurable_const
    · have he : ballPairTerm (A Cs) W p=(fun _=> (0:ℝ)) := by funext Z; simp [ballPairTerm,hp]
      rw [he]
      exact measurable_const
  have hVb (Cs : Finset Pos) (p : Fin N×Fin N) (Z : Fin N→α) :
      0≤ballPairTerm (A Cs) W p Z ∧ ballPairTerm (A Cs) W p Z≤M := by
    unfold ballPairTerm
    split
    · exact hb _ _
    · exact ⟨le_rfl,hM⟩
  have hdep (Cs : Finset Pos) (p : Fin N×Fin N) (Z Z' : Fin N→α)
      (he : ∀ j∈ballPairSupport p,Z j=Z' j) : ballPairTerm (A Cs) W p Z=ballPairTerm (A Cs) W p Z' := by
    unfold ballPairTerm
    rw [he p.1 (by simp [ballPairSupport]),he p.2 (by simp [ballPairSupport])]
  obtain ⟨G,hGm,hGp,hG⟩ := ball_visit_family_test μ hN (d:=2) (K:=K) (by norm_num) ha
    ballPairSupport hcard (fun Cs=>ballPairTerm (A Cs) W) hVm (fun Cs p Z=>(hVb Cs p Z).1)
    (fun Cs p=>visit_integrable_bounded P _ (hVm Cs p) M (hVb Cs p)) hdep
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ Cs hCs w hw J hJ hrow
  have h := hG Z hZ Cs hCs w hw J hJ hrow
  have hmean' : (∑ p : Fin N×Fin N, ∫ X,ballPairTerm (A Cs) W p X ∂P)≤(N:ℝ)^2*μ.real (A Cs)*m := by
    calc
      _ ≤ ∑ _p : Fin N×Fin N,μ.real (A Cs)*m := Finset.sum_le_sum fun p _=>ball_pair_mean μ (A Cs) (hA Cs) W M m hM hm hW hb hmean p
      _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,pow_two,mul_assoc]
  change (∑ p,w p*ballPairTerm (A Cs) W p Z)≤2*Real.exp 1*(∑ p,∫ X,ballPairTerm (A Cs) W p X ∂P)+2*(n:ℝ)*((2:ℕ):ℝ)*J at h
  have hh := mul_le_mul_of_nonneg_left hmean' (show 0≤2*Real.exp 1 by positivity)
  norm_num at h
  linarith only [h,hh]

end ChaosF.Proofs
