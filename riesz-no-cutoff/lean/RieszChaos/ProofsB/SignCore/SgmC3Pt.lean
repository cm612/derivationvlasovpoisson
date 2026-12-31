module

public import RieszChaos.ProofsB.SignCore.Sgt4CMain
public import RieszChaos.ProofsB.SignCore.SgmB2
public import RieszChaos.ProofsB.Cut.TrpSymm
public import RieszChaos.ProofsB.Cut.TreePair
public import RieszChaos.ProofsB.SignCore.SgmCDefs

/-! # Pointwise symmetries of the edge values

The link weight, the switch and the predicted relative position do not depend on the
orientation of their edge; the potential is even. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The independent relative multiplier is odd in its two arguments, so an even function
of the velocity and of the norm of the position. -/
theorem sgmc3_mAt_swap (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s u : ℝ) (z z' : Phase) :
    predictionMAt row N lval Φ s u z' z = predictionMAt row N lval Φ s u z z' := by
  have hrel : independentRel Φ s u z' z = -independentRel Φ s u z z' := by
    unfold independentRel
    abel
  unfold predictionMAt predictionM predictionRadius predictionRho
  rw [hrel]
  simp [position, velocity, norm_neg]

/-- The predicted mean of the link weight does not depend on the order of the labels. -/
theorem sgmc3_predictionH_swap (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionH row N lval Φ s i k Z = predictionH row N lval Φ s k i Z := by
  unfold predictionH
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [sgmc3_mAt_swap]

/-- The link weight is symmetric in its two labels. -/
theorem sgmc3_linkWeight_swap (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) (i k : Fin N) :
    G.linkWeight row N Φ s Z i k = G.linkWeight row N Φ s Z k i := by
  unfold G.linkWeight G.linkH G.linkHPrime
  rw [sgmc3_predictionH_swap row N (signB row N) Φ s i k Z,
    sgmc3_predictionH_swap row N (signBPrime row N) Φ s i k Z]

/-- The predicted relative position is antisymmetric in the labels. -/
theorem sgmc3_tree_swap (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) :
    cut_tree_position D n N s j i u Z = -cut_tree_position D n N s i j u Z := by
  have h1 := cut_triple_predicted_symm D n N s j i j u Z
  have h2 := cut_triple_predicted_symm D n N s j i i u Z
  unfold cut_tree_position
  rw [h1, h2, neg_sub]

/-- The potential of a relative position depends on its norm only. -/
theorem sgmc3_predictionPotential_neg (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (Y : Pos) :
    predictionPotential α χ row N (-Y) = predictionPotential α χ row N Y := by
  unfold predictionPotential
  rw [norm_neg]

/-- The potential factor of a block is bounded by the potential at the predicted relative
position of its two labels. -/
theorem sgmc3_pot_bound (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N) (s : ℝ) (i j : Fin N) (u : ℝ)
    (Z : Config N) (hpot : ∀ z, |sgmPot D N z| ≤
        |predictionPotential D.α D.χ D.row N (signBPrime D.row N • position z)|) :
    |sgmPot D N (scalePhase (signBPrime D.row N) (signH D.row N)
        (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z -
          predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z))| ≤
      |predictionPotential D.α D.χ D.row N (cut_tree_position D n N s i j u Z)| := by
  have hb : signBPrime D.row N ≠ 0 := by
    unfold signBPrime lengthScale
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    exact (Real.rpow_pos_of_pos this _).ne'
  refine le_trans (hpot _) (le_of_eq ?_)
  congr 1
  have hpos : signBPrime D.row N • position (scalePhase (signBPrime D.row N) (signH D.row N)
      (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z -
        predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z)) =
      -cut_tree_position D n N s i j u Z := by
    unfold scalePhase cut_tree_position position
    simp only [Prod.fst_sub]
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
    abel
  rw [hpos, sgmc3_predictionPotential_neg]

end RieszChaos.ProofsB
