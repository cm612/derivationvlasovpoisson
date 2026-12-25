module

public import RieszChaos.ProofsB.S11Terms

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma predictionIndexSet_comm {N : ℕ} (i j : Fin N) :
    predictionIndexSet i j = predictionIndexSet j i := by
  ext k
  simp only [predictionIndexSet, Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

lemma switchCij_comm {χ : ℝ → ℝ} (row : ScalesRow) (N : ℕ) (i j : Fin N)
    (Z : Config N) : switchCij χ row N i j Z = switchCij χ row N j i Z := by
  unfold switchCij
  rw [predictionIndexSet_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  ring

lemma backgroundPath_comm {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) :
    ∀ (t : ℕ) (k : Fin N) (u : ℝ) (Z : Config N),
      backgroundPath α χ row Φ n s N i j t k u Z =
        backgroundPath α χ row Φ n s N j i t k u Z := by
  intro t
  induction t with
  | zero =>
      intro k u Z
      rfl
  | succ t ih =>
      intro k u Z
      rw [backgroundPath, backgroundPath]
      by_cases hk : k = i ∨ k = j
      · rcases hk with rfl | rfl <;> simp
      · have hk' : ¬ (k = j ∨ k = i) := by tauto
        simp only [dif_neg hk, dif_neg hk']
        refine integralUpdate_congr rfl ?_
        intro r
        congr 1
        rw [predictionIndexSet_comm]
        refine Finset.sum_congr rfl fun p' hp' => ?_
        rw [ih k r Z, ih p' r Z]

lemma testedPath_comm {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (start : Fin N) :
    ∀ (t : ℕ) (u : ℝ) (Z : Config N),
      testedPath α χ row Φ n s N i j start t u Z =
        testedPath α χ row Φ n s N j i start t u Z := by
  intro t
  induction t with
  | zero =>
      intro u Z
      rfl
  | succ t ih =>
      intro u Z
      rw [testedPath, testedPath]
      refine integralUpdate_congr rfl ?_
      intro r
      congr 1
      rw [predictionIndexSet_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih r Z]
      rw [backgroundPath_comm (f := f) (T := T) χ row Φ n s N i j n k r Z]

lemma predRelPos_swap {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) :
    predRelPos χ row flow n s N j i u Z = - predRelPos χ row flow n s N i j u Z := by
  unfold predRelPos
  by_cases hij : i ≠ j
  · have hji : j ≠ i := Ne.symm hij
    have h1 : predictedPath α χ row flow.Φ n s N j i j u Z =
        predictedPath α χ row flow.Φ n s N i j j u Z := by
      simp [predictedPath, hji, hij]
      exact (testedPath_comm (f := f) (T := T) χ row flow.Φ n s N i j j n u Z).symm
    have h2 : predictedPath α χ row flow.Φ n s N j i i u Z =
        predictedPath α χ row flow.Φ n s N i j i u Z := by
      simp [predictedPath, hji, hij]
      exact (testedPath_comm (f := f) (T := T) χ row flow.Φ n s N i j i n u Z).symm
    rw [h1, h2]
    abel
  · have hij' : i = j := by omega
    subst hij'
    simp [predictedPath, predRelPos]

lemma derivFactor_swap {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (u : ℝ) (Z : Config N) :
    derivFactor row N u (predRelPos χ row flow n s N j i u Z) =
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) := by
  unfold derivFactor truncKernel
  rw [predRelPos_swap, norm_neg]

lemma goodTerm_swap {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} (A : Config N → ℝ) (Z : Config N) :
    goodTerm α T f χ row flow n s N i j u A Z =
      goodTerm α T f χ row flow n s N j i u A Z := by
  unfold goodTerm
  rw [derivFactor_swap, switchCij_comm]

lemma goodTinyTerm_swap {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} (Z : Config N) :
    goodTinyTerm α T f χ row flow n s N i j u Z =
      goodTinyTerm α T f χ row flow n s N j i u Z := by
  unfold goodTinyTerm
  rw [derivFactor_swap]
  ring


lemma integral_goodTerm_swap {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} (A : Config N → ℝ) (hA : Integrable
      (goodTerm α T f χ row flow n s N i j u A) (productLaw f s N)) :
    (∫ Z : Config N, goodTerm α T f χ row flow n s N i j u A Z
        ∂(productLaw f s N)) =
      ∫ Z : Config N, goodTerm α T f χ row flow n s N j i u A Z
        ∂(productLaw f s N) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  exact goodTerm_swap A Z

lemma integral_goodTinyTerm_swap {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} :
    (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z ∂(productLaw f s N)) =
      ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N j i u Z ∂(productLaw f s N) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  exact goodTinyTerm_swap Z

end RieszChaos.ProofsB.S11
