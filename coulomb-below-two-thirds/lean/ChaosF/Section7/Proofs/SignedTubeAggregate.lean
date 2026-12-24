module

public import ChaosF.Section7.Proofs.SignedTubeEnvelope

@[expose] public section
namespace ChaosF.S7
open MeasureTheory

/-- Subadditivity of the positive clipped near-field envelope over
dyadic source classes. -/
theorem signed_min_sum_le {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    (T : ℝ) (hT : 0 ≤ T) (hx : ∀ i∈I, 0 ≤ x i) :
    min T (∑ i∈I, x i) ≤ ∑ i∈I, min T (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [min_eq_right hT]
  | insert i J hIJ ih =>
    have hxi : 0 ≤ x i := hx i (Finset.mem_insert_self _ _)
    have hJ : ∀ j∈J, 0 ≤ x j := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j∈J, x j := Finset.sum_nonneg hJ
    rw [Finset.sum_insert hIJ,Finset.sum_insert hIJ]
    refine le_trans ?_ (add_le_add le_rfl (ih hJ))
    rcases le_total T (x i) with hi | hi
    · rw [min_eq_left hi]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min hT hs))
    · rw [min_eq_right hi]
      rcases le_total T (∑ j∈J, x j) with hj | hj
      · rw [min_eq_left hj]
        exact (min_le_left _ _).trans (le_add_of_nonneg_left hxi)
      · rw [min_eq_right hj]
        exact min_le_right _ _

/-- Logarithmically many dyadic classes retain the radius powers of
the single-class estimates. The extra class count comes only from
Cauchy–Schwarz across their sum. -/
theorem signed_tube_aggregate {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (I : Finset ι)
    (D : ι → Ω → ℝ) (hD : ∀ j∈I, Measurable (D j)) (N S V : ℝ)
    (hN : 0 ≤ N) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hbox : ∀ j∈I, ∀ z, 0 ≤ D j z ∧ D j z ≤ S)
    (hvar : ∀ j∈I, N*(∫ z, D j z^2 ∂μ) ≤ V) :
    (∀ z, (∑ j∈I, D j z) ≤ (I.card:ℝ)*S) ∧
      N*(∫ z, (∑ j∈I, D j z)^2 ∂μ) ≤ (I.card:ℝ)^2*V := by
  classical
  have hb (z) : (∑ j∈I, D j z) ≤ (I.card:ℝ)*S :=
    (Finset.sum_le_sum fun j hj => (hbox j hj z).2).trans_eq (by simp [nsmul_eq_mul])
  have hi (j) (hj : j∈I) : Integrable (fun z => D j z^2) μ :=
    Integrable.of_bound ((hD j hj).pow_const 2).aestronglyMeasurable (S^2)
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hbox j hj z).1 (hbox j hj z).2 2)
  have hpoint (z) : (∑ j∈I, D j z)^2 ≤ (I.card:ℝ)*∑ j∈I, D j z^2 := by
    simpa [nsmul_eq_mul] using Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun j => D j z)
  have hh : ∫ z, (∑ j∈I, D j z)^2 ∂μ ≤ (I.card:ℝ)*∑ j∈I, ∫ z, D j z^2 ∂μ := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_finsetSum I hi).const_mul _) (ae_of_all _ hpoint)).trans_eq ?_
    rw [integral_const_mul,integral_finsetSum I hi]
  refine ⟨hb,?_⟩
  calc
    _ ≤ N*((I.card:ℝ)*∑ j∈I, ∫ z, D j z^2 ∂μ) := mul_le_mul_of_nonneg_left hh hN
    _ = (I.card:ℝ)*∑ j∈I, N*(∫ z, D j z^2 ∂μ) := by rw [←Finset.mul_sum]; ring
    _ ≤ (I.card:ℝ)*∑ _j∈I, V := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hvar) (Nat.cast_nonneg _)
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]

end ChaosF.S7
