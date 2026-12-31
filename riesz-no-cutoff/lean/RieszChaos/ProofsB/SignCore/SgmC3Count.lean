module

public import RieszChaos.ProofsB.SignCore.SgmC3Prod
public import RieszChaos.ProofsB.SignCore.Sgt4CMain
public import RieszChaos.ProofsB.SignCore.SgmB2

/-! # Helper lemmas for the hypothesis of the counting lemma -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- A potential kind of an edge comes from one block, with its offset. -/
theorem sgmc3_kind_pot_inv {r : ℕ} (D : CutTrial) (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (x : Sym2 (Fin N)) (t : ℝ) (S : Pos → ℝ≥0∞)
    (h : sgmc3_kind D blocks u x = SgtKind.potential t S) :
    ∃ e, t = u e ∧ S = sgmc3_S D N := by
  classical
  unfold sgmc3_kind at h
  split_ifs at h with h1 h2
  · simp only [SgtKind.potential.injEq] at h
    exact ⟨h1.choose, h.1.symm, h.2.symm⟩
  all_goals cases h

theorem sgmc3_S_measurable (D : CutTrial) (hN : 1 ≤ N) : Measurable (sgmc3_S D N) := by
  unfold sgmc3_S
  have hc : Continuous (predictionPotential D.α D.χ D.row N) :=
    continuous_iff_continuousAt.2 fun Y =>
      (hasFDerivAt_predictionPotential D.hα D.hχ D.hrow hN Y).continuousAt
  exact hc.abs.measurable.ennreal_ofReal

/-- The link values of the edges outside the seed. -/
theorem sgmc3_link_fact {r : ℕ} (D : CutTrial) (n : ℕ) (s κ : ℝ) (blocks : Fin r → SignBlock N)
    (u : Fin r → ℝ) (Z : Config N) (x : Sym2 (Fin N)) (hx : x ∉ sgmc3_seed blocks) :
    ENNReal.ofReal (sgmLink D N s κ Z x) = ENNReal.ofReal (2 * (N : ℝ) ^ κ) *
      sgmc3_val D n s blocks u Z x := by
  revert hx
  refine Sym2.ind (fun a b => ?_) x
  intro hx
  rw [sgmc3_val_link D n s blocks u Z a b hx]
  rw [show sgmLink D N s κ Z s(a, b) = (N : ℝ) ^ κ *
      (G.linkWeight D.row N D.flow.Φ s Z a b + G.linkWeight D.row N D.flow.Φ s Z b a) from rfl]
  rw [sgmc3_linkWeight_swap D.row N D.flow.Φ s Z b a, ← ENNReal.ofReal_mul
    (show (0 : ℝ) ≤ 2 * (N : ℝ) ^ κ by positivity)]
  congr 1
  ring

/-- The seed has at most two edges per block. -/
theorem sgmc3_seed_card {r : ℕ} (blocks : Fin r → SignBlock N) :
    (sgmc3_seed blocks).card ≤ 2 * r := by
  classical
  have hb : ∀ e : Fin r, (sgmc3_blockEdges (blocks e)).card ≤ 2 := by
    intro e
    cases blocks e with
    | pair i j _ => simp [sgmc3_blockEdges]
    | triple i j k _ _ _ _ => exact Finset.card_le_two
  calc (sgmc3_seed blocks).card ≤ ∑ e, (sgmc3_blockEdges (blocks e)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e : Fin r, 2 := Finset.sum_le_sum fun e _ => hb e
    _ = 2 * r := by simp [mul_comm]

/-- The multiplier of one block is bounded by its switch between the two labels. -/
theorem sgmc3_mult_bound (B : SignBlock N) (Z : Config N) (D : CutTrial)
    (hB : ∀ z w, |B.multiplier z w| ≤ if B.isTriple then switchS D.row N z w else 1) :
    |B.multiplierApply Z| ≤
      if B.isTriple then switchS D.row N (Z (sgaLeft B)) (Z (sgmc3_third B)) else 1 := by
  cases B with
  | pair i j hij => simp [SignBlock.multiplierApply, SignBlock.isTriple]
  | triple i j k hij hik hjk Θ =>
    have := hB (Z i) (Z k)
    simpa [SignBlock.multiplierApply, SignBlock.multiplier, SignBlock.isTriple, sgaLeft,
      sgmc3_third] using this

theorem sgmc3_switch_nonneg (D : CutTrial) (z w : Phase) : 0 ≤ switchS D.row N z w := by
  unfold switchS
  split_ifs <;> norm_num

/-- The pointwise bound of the integrand on the set `sgmcSet` by the seed product. -/
theorem sgmc3_seed_bound {r : ℕ} (D : CutTrial) (n : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (blocks : Fin r → SignBlock N) (u : Fin r → ℝ) (Z : Config N)
    (hd : SignBlocksDisjoint blocks) (hM : SgmcMult D blocks) :
    ENNReal.ofReal (sgmcT blocks Z * sgmcV D n blocks s u Z) ≤
      ∏ x ∈ sgmc3_seed blocks, sgmc3_val D n s blocks u Z x := by
  have hpotN := (sgm_potential D).2.2
  obtain ⟨C, hC, hpotN⟩ := hpotN
  rw [sgmc3_seed_prod D n s blocks u Z hd]
  unfold sgmcT sgmcV
  rw [← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg (fun e _ => by positivity)]
  apply Finset.prod_le_prod'
  intro e _
  have hmul := sgmc3_mult_bound (blocks e) Z D (fun z w => hM.2 e z w)
  have hpot := sgmc3_pot_bound D n N hN s (sgaLeft (blocks e)) (sgaRight (blocks e)) (u e) Z
    ((hpotN N hN).1)
  calc ENNReal.ofReal (|(blocks e).multiplierApply Z| *
        |sgmPot D N (scalePhase (signBPrime D.row N) (signH D.row N)
          (predictedPath D.α D.χ D.row D.flow.Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
              (sgaRight (blocks e)) (u e) Z -
            predictedPath D.α D.χ D.row D.flow.Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
              (sgaLeft (blocks e)) (u e) Z))|)
      ≤ ENNReal.ofReal ((if (blocks e).isTriple then
          switchS D.row N (Z (sgaLeft (blocks e))) (Z (sgmc3_third (blocks e))) else 1) *
          |predictionPotential D.α D.χ D.row N
            (cut_tree_position D n N s (sgaLeft (blocks e)) (sgaRight (blocks e)) (u e) Z)|) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul hmul hpot (abs_nonneg _) ?_)
        exact le_trans (abs_nonneg _) hmul
    _ = ENNReal.ofReal |predictionPotential D.α D.χ D.row N
            (cut_tree_position D n N s (sgaLeft (blocks e)) (sgaRight (blocks e)) (u e) Z)| *
          (if (blocks e).isTriple then
            ENNReal.ofReal (switchS D.row N (Z (sgaLeft (blocks e))) (Z (sgmc3_third (blocks e))))
            else 1) := by
        by_cases hB : (blocks e).isTriple = true
        · rw [if_pos hB, if_pos hB, ENNReal.ofReal_mul (sgmc3_switch_nonneg D _ _), mul_comm]
        · rw [if_neg hB, if_neg hB, one_mul, mul_one]

end RieszChaos.ProofsB
