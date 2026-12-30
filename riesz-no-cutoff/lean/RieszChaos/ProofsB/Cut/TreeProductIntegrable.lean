module

public import RieszChaos.ProofsB.Cut.TreeHighTail

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- For a finite product of nonnegative factors, the corresponding
single-factor moments also provide joint integrability. -/
theorem cut_tree_product_integrable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} (P : ι → Ω → ℝ)
    (hm : ∀ i, Measurable (P i)) (hn : ∀ i z, 0 ≤ P i z)
    (hi : ∀ i, Integrable (fun z => P i z ^ Fintype.card ι) μ) :
    Integrable (fun z => ∏ i, P i z) μ := by
  classical
  let c := Fintype.card ι
  have hc : 1 ≤ c := Fintype.card_pos
  have hI : Integrable (fun z => ∑ i, P i z^c) μ :=
    integrable_finsetSum _ fun i _ => hi i
  refine (hI.const_mul ((c:ℝ)^(c-1))).mono'
    (Finset.measurable_fun_prod _ (fun i _ => hm i)).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hn i z)]
  calc
    _ ≤ ∏ _i : ι, ∑ j, P j z := Finset.prod_le_prod₀ (fun i _ => hn i z)
      (fun i _ => Finset.single_le_sum (fun j _ => hn j z) (Finset.mem_univ i))
    _ = (∑ j, P j z)^c := by simp [c]
    _ ≤ _ := by
      have H := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset ι))
        (f := fun i => P i z) (fun i _ => hn i z) (c-1)
      rw [Nat.sub_add_cancel hc,Finset.card_univ] at H
      exact H

end RieszChaos.ProofsB
