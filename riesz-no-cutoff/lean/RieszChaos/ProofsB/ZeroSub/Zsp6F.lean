module

public import RieszChaos.ProofsB.ZeroSub.Zsp6E
public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.Proofs.BeIdentityC

/-! # zsp_6, part F: the sums over pairs and the algebra of the velocity-gradient terms. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Distribution of the ordered pair sum over five summands. -/
theorem zsp6_sum5 {N : ℕ} (Q1 Q2 Q3 Q4 Q5 : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then
        (-Q1 i j + Q2 i j + Q3 i j + Q4 i j + Q5 i j) else 0)
      = -(∑ i : Fin N, ∑ j : Fin N, if i < j then Q1 i j else 0)
        + (∑ i : Fin N, ∑ j : Fin N, if i < j then Q2 i j else 0)
        + (∑ i : Fin N, ∑ j : Fin N, if i < j then Q3 i j else 0)
        + (∑ i : Fin N, ∑ j : Fin N, if i < j then Q4 i j else 0)
        + (∑ i : Fin N, ∑ j : Fin N, if i < j then Q5 i j else 0) := by
  simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- The static algebra: the pair sum of the composition and the gradient pairings equals the
static error `beErr` of the kernel, up to the pairing constant. This is the final algebra of
`bi_identity`, with the field of `g` in place of `f`. -/
theorem zsp6_alg {α : ℝ} {g : ℝ → Phase → ℝ} {s : ℝ} {P0 : Phase → Phase → ℝ}
    (hsym : ∀ x y, P0 x y = P0 y x) {N : ℕ} (Z : Config N) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, (if i < j then
        (biPL α g s P0 (Z i) (Z j) + biPL α g s P0 (Z j) (Z i)) +
          (biF α g s P0 Z i j + biF α g s P0 Z j i) else 0))
      + ∫ p : Phase × Phase, P0 p.1 p.2 * linearisedKernel α g s p.1 p.2
          ∂((vlasovMeasure g s).prod (vlasovMeasure g s))
    = beErr α g s P0 N Z := by
  set P := P0 with hPdef
  have hsumP : ∀ i j : Fin N, (if i < j then (biPL α g s P (Z i) (Z j) + biPL α g s P (Z j) (Z i)) +
      (biF α g s P Z i j + biF α g s P Z j i) else 0)
      = (if i < j then (biPL α g s P (Z i) (Z j) + biPL α g s P (Z j) (Z i)) else 0)
        + (if i < j then (biF α g s P Z i j + biF α g s P Z j i) else 0) := by
    intro i j; split_ifs <;> ring
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (if i < j then (biPL α g s P (Z i) (Z j) +
        biPL α g s P (Z j) (Z i)) + (biF α g s P Z i j + biF α g s P Z j i) else 0)
      = (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then biPL α g s P (Z i) (Z j) else 0)
        + ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then biF α g s P Z i j else 0 := by
    simp only [hsumP, Finset.sum_add_distrib]
    rw [bi_sum_pair (fun i j => biPL α g s P (Z i) (Z j)),
      bi_sum_pair (fun i j => biF α g s P Z i j)]
  have hF : (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then biF α g s P Z i j else 0) =
      (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
        ((N : ℝ)⁻¹ * ∑ k : Fin N, (if k ≠ i then
          inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1)) else 0)
          - inner ℝ (beG P (Z i) (Z j)) (rieszField α g s (Z i).1)) else 0) := by
    simp only [bi_F_eq]
  have hAlg := bi_alg (N := N)
    (fun i j k => inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1)))
    (fun i j => inner ℝ (beG P (Z i) (Z j)) (rieszField α g s (Z i).1))
  beta_reduce at hAlg
  have hE : beErr α g s P N Z =
      ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N, if i ≠ j then
          inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z j).1))
            - 2 * inner ℝ (beG P (Z i) (Z j)) (rieszField α g s (Z i).1) else 0)
        + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          inner ℝ (beG P (Z i) (Z j)) (rieszKernel α ((Z i).1 - (Z k).1))
            - inner ℝ (beG P (Z i) (Z j)) (rieszField α g s (Z i).1) else 0))
      + ∫ p : Phase × Phase, P p.1 p.2 * linearisedKernel α g s p.1 p.2
          ∂((vlasovMeasure g s).prod (vlasovMeasure g s))
      + (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then
          biPL α g s P (Z j) (Z k) else 0) := by
    unfold beErr biPL
    simp only [inner_sub_right, real_inner_smul_right]
  rw [hsum, hE]
  linear_combination hF + hAlg

end RieszChaos.ProofsB
