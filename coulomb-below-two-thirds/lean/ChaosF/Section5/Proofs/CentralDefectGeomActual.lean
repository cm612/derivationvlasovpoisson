module
public import ChaosF.Section5.Proofs.CentralDefectActual

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset MeasureTheory Set Classical

theorem central_defect_geom_actual {N : ℕ} (μ : Measure Phase) (Q : Piece) (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (w : Config N) (S : Finset (Fin N)) (A K : ℝ) (hK : 0≤K) (hell : 0<Q.ell)
    (hrow : ∀ i∈S,∑ j∈S.erase i,Q.I E N A I.b (w i) (w j)≤K*(1+Q.m N))
    (hgram : ∀ i∈S,∑ j∈S,visitGram μ N (Q.I E N A I.b) (w i) (w j)≤K*(Q.m N+Q.m N^2))
    (hdegree : ∀ i∈S,((edges (coefA I E back M w) (Q.tc N) i).card:ℝ)≤K)
    (hsum : ∑ i∈S,rowD (coefA I E back M w) Q.ell (Q.tc N) i≤K*(scH N/Q.ell^2+likelihoodScale N)) :
    CentralDefectGeometry μ (Q.I E N A I.b) (centralImpulseD Q I E back M) S
      (K*(1+Q.m N)) (K*(Q.m N+Q.m N^2)) K (K^2*(scH N/Q.ell^2+likelihoodScale N)) w := by
  refine ⟨hrow,hgram,?_,?_⟩
  · intro i hi
    rw [central_impulse_rowD]
    exact (central_rowD_le_card _ hell i).trans (hdegree i hi)
  · simp_rw [central_impulse_rowD]
    calc
      _ ≤ ∑ i∈S,K*rowD (coefA I E back M w) Q.ell (Q.tc N) i := by
        apply sum_le_sum
        intro i hi
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right ((central_rowD_le_card _ hell i).trans (hdegree i hi))
          (central_row_nonneg _ hell i).1
      _ = K*(∑ i∈S,rowD (coefA I E back M w) Q.ell (Q.tc N) i) := by rw [mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hK).trans_eq (by ring)

theorem central_defect_geom_subset {N : ℕ} (μ : Measure Phase) (W d : Phase→Phase→ℝ)
    (S T : Finset (Fin N)) (hTS : T⊆S) (J G Dmax D₂ : ℝ) (w : Config N)
    (hW : ∀ x y,0≤W x y) (hV : ∀ x y,0≤visitGram μ N W x y)
    (h : CentralDefectGeometry μ W d S J G Dmax D₂ w) :
    CentralDefectGeometry μ W d T J G Dmax D₂ w := by
  refine ⟨?_,?_,fun i hi=>h.max i (hTS hi),?_⟩
  · intro i hi
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hTS) (fun j _ _=>hW _ _)).trans (h.row i (hTS hi))
  · intro i hi
    exact (sum_le_sum_of_subset_of_nonneg hTS (fun j _ _=>hV _ _)).trans (h.gram i (hTS hi))
  · exact (sum_le_sum_of_subset_of_nonneg hTS (fun i _ _=>sq_nonneg _)).trans h.square

end ChaosF.Proofs
