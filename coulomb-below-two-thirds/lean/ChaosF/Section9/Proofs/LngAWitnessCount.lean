module

public import ChaosF.Section9.Proofs.LngASlow
public import ChaosF.Section9.Proofs.LngAWitnessEmbed
public import ChaosF.Section9.Proofs.LngABatchTuple
public import ChaosF.Section3.Proofs.SparseCells

/-! # From disjoint witnesses to labels in bounded slow components -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set S3 S9 Classical

lemma lngA_witness_count {ι : Type} [Fintype ι] {N w d : ℕ} (a : ℝ) (ha : 0 < a)
    (hN : 2 ≤ N) (hcard : Fintype.card ι ≤ (2*N)^d) (hd : 1 ≤ d) (hdN : (d:ℝ) ≤ logScale N)
    (hw : 0 < w) (ν : Measure Phase) [IsProbabilityMeasure ν] (A : ι → Set (Fin w → Phase))
    (B : ι → ℝ) (hμ : ∀ σ, (N:ℝ)^w * (Measure.pi (fun _ : Fin w => ν) (A σ)).toReal ≤ B σ) :
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
      ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ w * ((2*a+2)*likelihoodScale N) ∧
      ∀ (P : Pm) (D : Block N), D.γ 0 = Z → O ⊆ D.O → Closed D D.O →
        (∀ j, j ∉ D.O → (grp D j).card ≤ P.m₀) →
        (∀ j, j ∉ D.O → ((Finset.univ.filter fun i =>
          (lngA_wgraph D P).Reachable j i).card : ℝ) ≤ P.m₀) →
        ∀ σ, ((Finset.univ.filter fun i => lngA_wemb D P i (A σ)).card : ℝ) ≤
          9*logScale N^4*(1+B σ)*(w*((P.m₀:ℝ)*P.m₀)) := by
  obtain ⟨G,hG,ht⟩ := lngA_btuple a ha hN hcard hd hdN hw ν A
  refine ⟨G,hG,?_⟩
  intro Z hZ
  obtain ⟨O,hO,hcount⟩ := ht Z hZ
  refine ⟨O,hO,?_⟩
  intro P D he hsub hcl hs hr σ
  subst Z
  let R (e : Fin w ↪ Fin N) := (fun j => D.γ 0 (e j)) ∈ A σ ∧ ∀ j, e j ∉ D.O
  let S (j : Fin N) := if j ∉ D.O then lngA_support (lngA_wgraph D P) D j else ∅
  have hc : ∀ j, (S j).card ≤ P.m₀ * P.m₀ := by
    refine lngA_support_all (lngA_wgraph D P) D hcl hs ?_
    intro j hj
    exact le_trans (Nat.cast_le.mpr (lngA_reach_card (lngA_wgraph D P) j _ _).le) (hr j hj)
  rw [← Nat.cast_mul (α := ℝ) P.m₀ P.m₀]
  refine lngA_witness_pack hw _ R S hc ?_ _ ?_
  · intro i hi
    obtain ⟨e,he,hj⟩ := (Finset.mem_filter.mp hi).2
    refine ⟨e,⟨he,fun j => (hj j).1⟩,fun j => ?_⟩
    simp only [S,ite_eq_left (hj j).1]
    exact (hj j).2
  intro F hF hdis
  have hc' := hcount σ F (fun e he => (hF e he).1)
    (fun e he j h => (hF e he).2 j (hsub h)) hdis
  have hL := one_le_pow₀ (st_logScale_one hN) (n := 4)
  have hB : 0 ≤ B σ := (by positivity : 0 ≤ (N:ℝ)^w *
    (Measure.pi (fun _ : Fin w => ν) (A σ)).toReal).trans (hμ σ)
  have hmul := mul_le_mul_of_nonneg_left (hμ σ) (by positivity : 0 ≤ logScale N^4)
  have h0 := mul_nonneg (zero_le_one.trans hL) hB
  linarith only [hc',hL,hmul,h0]

end ChaosF.Proofs
