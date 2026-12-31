module

public import RieszChaos.ProofsB.CutM1.MixFacts
public import RieszChaos.ProofsB.S11.GoodComplement.Crude7

/-!
# Polynomial weight on configurations for the crude `cut_LT` bound
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11

/-- The polynomial weight multiplying the crude majorant when the symbol
has polynomial growth of degree `exp` in the phase variable. -/
noncomputable def cutCrudeWeight (exp : ℕ) {N : ℕ} (Z : Config N) : ℝ :=
  1 + ∑ l : Fin N, japaneseBracket (Z l) ^ exp

lemma cutCrudeWeight_nonneg (exp : ℕ) {N : ℕ} (Z : Config N) :
    0 ≤ cutCrudeWeight exp Z := by
  unfold cutCrudeWeight
  have h : 0 ≤ ∑ l : Fin N, japaneseBracket (Z l) ^ exp :=
    Finset.sum_nonneg fun l _ => pow_nonneg
      (by linarith [RieszChaos.Proofs.pr_jb_one_le (Z l)]) _
  linarith

lemma one_le_cutCrudeWeight (exp : ℕ) {N : ℕ} (Z : Config N) :
    1 ≤ cutCrudeWeight exp Z := by
  unfold cutCrudeWeight
  have h : 0 ≤ ∑ l : Fin N, japaneseBracket (Z l) ^ exp :=
    Finset.sum_nonneg fun l _ => pow_nonneg
      (by linarith [RieszChaos.Proofs.pr_jb_one_le (Z l)]) _
  linarith

lemma measurable_cutCrudeWeight (exp : ℕ) {N : ℕ} :
    Measurable (fun Z : Config N => cutCrudeWeight exp Z) := by
  unfold cutCrudeWeight
  have hjb : ∀ l : Fin N,
      Measurable (fun Z : Config N => japaneseBracket (Z l)) := by
    intro l
    have hcont : Continuous (fun z : Phase => japaneseBracket z) := by
      unfold japaneseBracket phaseNormSq
      fun_prop
    exact hcont.measurable.comp (measurable_pi_apply l)
  refine measurable_const.add (Finset.measurable_sum _ fun l _ => ?_)
  exact (hjb l).pow_const exp

end RieszChaos.ProofsB.CutM1
