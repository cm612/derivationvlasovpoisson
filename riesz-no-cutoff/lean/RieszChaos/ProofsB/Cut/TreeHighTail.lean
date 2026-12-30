module

public import RieszChaos.ProofsB.Cut.RepPolyTail
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

/-- A product on the exceptional set is controlled by the equal-order
moments of its individual factors. No independence is needed on this set. -/
theorem cut_tree_product_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {μ : Measure Ω} {E : Set Ω} (P : ι → Ω → ℝ)
    (hP : ∀ i z, 0 ≤ P i z)
    (hi : ∀ i, IntegrableOn (fun z => P i z ^ Fintype.card ι) E μ)
    {B : ℝ} (hB : ∀ i, (∫ z in E, P i z ^ Fintype.card ι ∂μ) ≤ B) :
    (∫ z in E, ∏ i, P i z ∂μ) ≤ (Fintype.card ι:ℝ)^Fintype.card ι * B := by
  classical
  let c := Fintype.card ι
  have hc : 1 ≤ c := Fintype.card_pos
  have hd (z : Ω) : (∏ i, P i z) ≤ (c:ℝ)^(c-1) * ∑ i, P i z^c := by
    calc
      _ ≤ ∏ _i : ι, ∑ j, P j z := Finset.prod_le_prod₀ (fun i _ => hP i z)
        (fun i _ => Finset.single_le_sum (fun j _ => hP j z) (Finset.mem_univ i))
      _ = (∑ j, P j z)^c := by simp [c]
      _ ≤ _ := by
        have H := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset ι))
          (f := fun i => P i z) (fun i _ => hP i z) (c-1)
        rw [Nat.sub_add_cancel hc,Finset.card_univ] at H
        exact H
  have hI : Integrable (fun z => ∑ i, P i z^c) (μ.restrict E) :=
    integrable_finsetSum _ fun i _ => hi i
  calc
    _ ≤ ∫ z in E, (c:ℝ)^(c-1) * ∑ i, P i z^c ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => hP i z)
        (hI.const_mul _) (ae_of_all _ hd)
    _ = (c:ℝ)^(c-1) * ∑ i, ∫ z in E, P i z^c ∂μ := by
      rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
    _ ≤ (c:ℝ)^(c-1) * ∑ _i : ι, B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hB i) (by positivity)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc, ← pow_succ,
        Nat.sub_add_cancel hc]

end RieszChaos.ProofsB
