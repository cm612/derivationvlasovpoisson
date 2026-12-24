module
public import RepulsiveChaos.Likelihood.Average

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

theorem pairSum_scale {N : ℕ} (S : Finset (Fin N)) (Q : Phase → Phase → ℝ) (Z : Config N) (c : ℝ) :
    pairSum S (fun z z' => c*Q z z') Z=c*pairSum S Q Z := by
  unfold pairSum
  simp only [Finset.mul_sum]

theorem sampleGood_two_confidence {N : ℕ} (δ a : ℝ) (hδ : δ≤1/100) (hN : 2≤N)
    (μ : Measure (Config N)) (G H : Set (Config N))
    (hG : SampleGood δ (a+1) 1 μ G) (hH : SampleGood δ (a+1) 1 μ H) :
    SampleGood δ a 1 μ (G∩H) := by
  refine ⟨hG.1.inter hH.1,?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add hG.2 hH.2).trans ?_)
  simp only [one_mul]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hp : 1≤likelihoodScale δ N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  have he : 2≤Real.exp (likelihoodScale δ N) := by linarith [Real.add_one_le_exp (likelihoodScale δ N)]
  have heq : Real.exp (-(a+1)*likelihoodScale δ N)*Real.exp (likelihoodScale δ N) =
      Real.exp (-a*likelihoodScale δ N) := by rw [← Real.exp_add];congr 1;ring
  nlinarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos (-(a+1)*likelihoodScale δ N)).le,heq]

end RepulsiveChaos.RestartRest
