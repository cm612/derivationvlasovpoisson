module

public import RieszChaos.ProofsB.CutTransport.GfinS2
public import RieszChaos.ProofsB.CutBIII.TrialMain
public import RieszChaos.ProofsB.CutBIII.TrialBadInt

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-! ## Part FB, step B0: the off-ball event and its integrand

`fibE D R n s i j u` is the set of configurations where the one-row good event holds
and the ball event (both predicted paths of the pair in the open ball of radius `R`)
fails. The off-ball integrand is the indicator of this set times the switched
integrand of `cut_LT`. -/

/-- The off-ball event for the pair `(i,j)` at time `u`. -/
def fibE (D : CutTrial) (R : ℝ) (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) :
    Set (Config N) :=
  {Z | PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} ∩
    {Z | ¬ gfsBall D R n s i j u Z}

lemma fib_ball_meas (D : CutTrial) (R : ℝ) (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) :
    MeasurableSet {Z : Config N | gfsBall D R n s i j u Z} := by
  have hk : ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z) := fun k =>
    (measurable_predictedPath D.hχ D.row D.flow.measurable n s N i j k).comp
      (measurable_const.prodMk measurable_id)
  exact (measurableSet_lt (hk i).norm measurable_const).inter
    (measurableSet_lt (hk j).norm measurable_const)

lemma fib_meas_E (D : CutTrial) (R : ℝ) (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ)
    (hgood : MeasurableSet {Z : Config N | PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}) :
    MeasurableSet (fibE D R n s i j u) :=
  hgood.inter (fib_ball_meas D R n s i j u).compl

/-- The off-ball integrand is the indicator of the off-ball event times the switched
absolute value of `cut_LT`. -/
lemma fib_offInt_eq (D : CutTrial) (R : ℝ) (b : ℝ → Phase → Pos) (n : ℕ) (s : ℝ) {N : ℕ}
    (i j : Fin N) (u : ℝ) (Z : Config N) :
    gfsOffIntegrand D R b n s i j u Z =
      (fibE D R n s i j u).indicator (fun Z : Config N =>
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow b D.χ D.row n s i j u Z|) Z := by
  classical
  by_cases hb : gfsBall D R n s i j u Z
  · have hnot : Z ∉ fibE D R n s i j u := fun h => h.2 hb
    rw [Set.indicator_of_notMem hnot]
    unfold gfsOffIntegrand
    rw [if_pos hb]
  · by_cases hg : PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z
    · have hmem : Z ∈ fibE D R n s i j u := ⟨hg, hb⟩
      rw [Set.indicator_of_mem hmem]
      unfold gfsOffIntegrand gfsGoodIntegrand
      rw [if_neg hb, goodIndRow_eq_one_of_mem hg]
      ring
    · have hnot : Z ∉ fibE D R n s i j u := fun h => hg h.1
      rw [Set.indicator_of_notMem hnot]
      unfold gfsOffIntegrand gfsGoodIntegrand
      rw [if_neg hb, goodIndRow_eq_zero_of_not_mem hg]
      ring

end RieszChaos.ProofsB.GfsSplit
