module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Directional derivatives of a two-input update -/
@[expose] public section

open Function Finset

namespace RieszChaos.ProofsB

variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Faà di Bruno bound retains the direction tuple in each factor,
so bounds for a factor only need the labels assigned to its part. -/
theorem sge_step_chain {n : ℕ} {f h : E → X} {g : X × X → Y} {x : E}
    (hf : ContDiffAt ℝ n f x) (hh : ContDiffAt ℝ n h x)
    (hg : ContDiffAt ℝ n g (f x, h x)) (v : Fin n → E) :
    ‖iteratedFDeriv ℝ n (fun z => g (f z, h z)) x v‖ ≤
      ∑ c : OrderedFinpartition n, ‖iteratedFDeriv ℝ c.length g (f x, h x)‖ *
        ∏ j : Fin c.length,
          (‖iteratedFDeriv ℝ (c.partSize j) f x (v ∘ c.emb j)‖ +
            ‖iteratedFDeriv ℝ (c.partSize j) h x (v ∘ c.emb j)‖) := by
  have he := iteratedFDeriv_comp (f := fun z : E => (f z, h z)) hg (hf.prodMk hh) (i := n) le_rfl
  change iteratedFDeriv ℝ n (fun z => g (f z, h z)) x = _ at he
  rw [he, FormalMultilinearSeries.taylorComp, _root_.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  apply ContinuousMultilinearMap.le_opNorm_mul_prod_of_le
  intro j
  change ‖iteratedFDeriv ℝ (c.partSize j) (fun z => (f z, h z)) x (v ∘ c.emb j)‖ ≤ _
  rw [iteratedFDeriv_prodMk hf hh (by exact_mod_cast c.partSize_le j)]
  change max ‖iteratedFDeriv ℝ (c.partSize j) f x (v ∘ c.emb j)‖
    ‖iteratedFDeriv ℝ (c.partSize j) h x (v ∘ c.emb j)‖ ≤ _
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- Directional derivatives of a summation are estimated by summing the
individual directional derivative bounds. -/
theorem sge_step_sum {ι : Type*} {u : Finset ι} {n : ℕ} {f : ι → E → X} {x : E}
    (hf : ∀ i ∈ u, ContDiffAt ℝ n (f i) x) (v : Fin n → E) :
    ‖iteratedFDeriv ℝ n (fun z => ∑ i ∈ u, f i z) x v‖ ≤
      ∑ i ∈ u, ‖iteratedFDeriv ℝ n (f i) x v‖ := by
  rw [iteratedFDeriv_fun_sum_apply hf, _root_.sum_apply]
  exact norm_sum_le _ _

#print axioms sge_step_chain
#print axioms sge_step_sum

end RieszChaos.ProofsB
