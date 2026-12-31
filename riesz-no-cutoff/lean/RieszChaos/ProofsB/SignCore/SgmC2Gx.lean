module

public import RieszChaos.ProofsB.SignCore.SgmC2A

/-! C2.3 and C2.4: the block values and the potentials at the end points. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

variable {N : ℕ}

theorem sgmc2x_block_gen (D : CutTrial) (n : ℕ) (b : SignBlock N) (s u : ℝ) (Z : Config N) :
    cut_block_value D n b s u Z = b.multiplierApply Z *
      cut_raw D n N s (sgaLeft b) (sgaRight b) u Z := by
  cases b with
  | pair i j hij => simp [cut_block_value, SignBlock.multiplierApply, sgaLeft, sgaRight]
  | triple i j k hij hik hjk Θ =>
    simp [cut_block_value, SignBlock.multiplierApply, sgaLeft, sgaRight]

/-- C2.3 The block values: constant multipliers times the raw kernels. -/
theorem sgmc2_X {D : CutTrial} {r N₀ n : ℕ} (p : SgmPar D r N₀) (x : SgmX r) :
    sgmcX D n p.blocks p.s p.u (sgmZ p x) = (∏ e, (p.blocks e).multiplierApply p.Z) *
      ∏ e, cut_raw D n p.N p.s (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) (p.u e) (sgmZ p x) ∧
    sgmcT p.blocks (sgmZ p x) = |∏ e, (p.blocks e).multiplierApply p.Z| := by
  have hm : ∀ e, (p.blocks e).multiplierApply (sgmZ p x) = (p.blocks e).multiplierApply p.Z :=
    fun e => sgmc2_mult_config D.row p.blocks p.disj p.Z (sgmPt x) e
  constructor
  · unfold sgmcX
    rw [Finset.prod_congr rfl fun e _ => sgmc2x_block_gen D n (p.blocks e) p.s (p.u e) (sgmZ p x)]
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun e _ => hm e
  · unfold sgmcT
    rw [Finset.abs_prod]
    exact Finset.prod_congr rfl fun e _ => by rw [hm e]

/-- The end points of the varied marks are the predicted end points. -/
theorem sgmc2g_point {D : CutTrial} {r N₀ n : ℕ} (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r) :
    sgmPt (sgmY n p x) e = sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z (sgmPt x) e := by
  have h := phaseBasis.sum_repr (sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z
    (sgmPt x) e)
  show ∑ a, sgmY n p x (e, a) • phaseBasis a = _
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun a _ => by rw [sgmY, phaseCoordB_apply]

/-- C2.4 The potentials at the end points. -/
theorem sgmc2_G {D : CutTrial} {r N₀ n : ℕ} (p : SgmPar D r N₀) (x : SgmX r) :
    |sgmG D p.N (sgmY n p x)| = sgmcV D n p.blocks p.s p.u (sgmZ p x) := by
  unfold sgmG sgmcV
  rw [Finset.abs_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [sgmc2g_point p x e]
  rfl

end RieszChaos.ProofsB
