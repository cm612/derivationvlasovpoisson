module

public import ChaosF.Section7.Proofs.OutAllowance

/-! The auxiliary allowances are bounded by the allowance of their outer step. -/

@[expose] public section

namespace ChaosF.Proofs

open S7

private lemma out_long_budget_partition {ι : Type*} (S : Finset ι) (n : ℕ) (k : ι → ℕ)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    (∑ j ∈ Finset.range n, ∑ i ∈ S.filter (fun i => k i = j), f i) ≤ ∑ i ∈ S, f i := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact hf i hi

theorem out_long_budget {N : ℕ} (hN : 2 ≤ N) (R : Run N) (E : Env) (Z : ℝ → Config N)
    (te : ℝ) (jo n : ℕ) (J : ℕ → Finset (Fin N)) (hn : (n : ℝ) * scHm N ≤ 4 * sch1 N) :
    ∑ k ∈ Finset.range n, (auxStep R E Z te (J k) jo k).P ≤
      4 * (outStep R E Z te ∅ jo).P := by
  let S := (Finset.range (nSteps (innerLen E.T N) te)).filter (fun i => i / nInner E.T N = jo)
  let f (i : ℕ) := (R.inner E Z te i).P
  let k (i : ℕ) := (i % nInner E.T N) / nAux E.T N
  have hH : 0 < scH N := powScale_pos _ (by omega)
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hf (i : ℕ) : 0 ≤ f i := by
    change 0 ≤ likelihoodScale N + (((R.inner E Z te i).touched Z).card : ℝ)
    exact add_nonneg hp (Nat.cast_nonneg _)
  have hsum := out_long_budget_partition S n k f (fun i _ => hf i)
  have hfix : (n : ℝ) * (likelihoodScale N * (scHm N / scH N)) ≤
      4 * (likelihoodScale N * (sch1 N / scH N)) := by
    calc
      _ = likelihoodScale N / scH N * ((n : ℝ) * scHm N) := by ring
      _ ≤ likelihoodScale N / scH N * (4 * sch1 N) :=
        mul_le_mul_of_nonneg_left hn (div_nonneg hp hH.le)
      _ = _ := by ring
  have heq (j : ℕ) : (auxStep R E Z te (J j) jo j).P =
      likelihoodScale N * (scHm N / scH N) + ∑ i ∈ S.filter (fun i => k i = j), f i := by
    simp only [auxStep, S, k, f, Finset.filter_filter]
  simp_rw [heq]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  change _ ≤ 4 * (likelihoodScale N * (sch1 N / scH N) + ∑ i ∈ S, f i)
  refine (add_le_add hfix hsum).trans ?_
  linarith [Finset.sum_nonneg (s := S) fun i _ => hf i]

end ChaosF.Proofs
