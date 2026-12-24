module
public import ChaosF.Section3.Proofs.GroupOmit
public import RepulsiveChaos.Infra.Product.P1

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

noncomputable def coarseTupleValue {α : Type*} {N d : ℕ} (f : (Fin d → α) → ℝ)
    (t : Fin d → Fin N) (Z : Fin N → α) : ℝ :=
  if Function.Injective t then f (fun i => Z (t i)) else 0

/-- Generic disjoint tuple test with a measurable bounded kernel on an
injective tuple of d coordinates. The adaptive coefficients may depend
on the entire sample, provided the incident weighted sums are bounded. -/
theorem coarse_tuple_test {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (f : (Fin d → α) → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hcap : ∀ z, 0 ≤ f z ∧ f z ≤ B)
    (M : ℝ) (hM : 0 ≤ M) (hm : (∫ z, f z ∂(Measure.pi fun _ : Fin d => μ)) ≤ M) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ w : (Fin d → Fin N) → ℝ, (∀ t, 0 ≤ w t ∧ w t ≤ 1) →
        ∀ J : ℝ, 0 ≤ J →
          (∀ i, ∑ t ∈ Finset.univ.filter (fun t : Fin d → Fin N => i ∈ Finset.univ.image t), w t*coarseTupleValue f t Z ≤ J) →
          (∑ t, w t*coarseTupleValue f t Z) ≤ 2*Real.exp 1*((N:ℝ)^d*M)+2*(n:ℝ)*d*J := by
  classical
  let S := fun t : Fin d → Fin N => Finset.univ.image t
  let T := coarseTupleValue (N:=N) f
  have hS (t : Fin d → Fin N) : (S t).card ≤ d := by
    exact Finset.card_image_le.trans_eq (by simp)
  have hTm (t : Fin d → Fin N) : Measurable (T t) := by
    unfold T coarseTupleValue
    split_ifs with ht
    · exact hf.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
    · exact measurable_const
  have hT (t : Fin d → Fin N) (Z : Fin N → α) : 0 ≤ T t Z ∧ T t Z ≤ B := by
    unfold T coarseTupleValue
    split_ifs
    · exact hcap _
    · exact ⟨le_rfl,hB⟩
  have hInt (t : Fin d → Fin N) : Integrable (T t) (Measure.pi fun _ : Fin N => μ) :=
    Integrable.of_bound (hTm t).aestronglyMeasurable B (Filter.Eventually.of_forall fun Z => by
      rw [Real.norm_of_nonneg (hT t Z).1]; exact (hT t Z).2)
  have hdep (t : Fin d → Fin N) (Z Z' : Fin N → α) (h : ∀ i ∈ S t, Z i = Z' i) : T t Z = T t Z' := by
    unfold T coarseTupleValue
    have he : (fun j => Z (t j)) = fun j => Z' (t j) := funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [he]
  have hmean (t : Fin d → Fin N) : ∫ Z, T t Z ∂(Measure.pi fun _ : Fin N => μ) ≤ M := by
    unfold T coarseTupleValue
    by_cases ht : Function.Injective t
    · simp only [if_pos ht]
      let e := fun Z : Fin N → α => fun j => Z (t j)
      have he : Measurable e := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
      have hmap : Measure.map e (Measure.pi fun _ : Fin N => μ) = Measure.pi fun _ : Fin d => μ := by
        apply Measure.ext
        intro A hA
        rw [Measure.map_apply he hA]
        exact go_marginal μ t ht A hA
      have hi := integral_map he.aemeasurable (f:=f) (by rw [hmap]; exact hf.aestronglyMeasurable)
      rw [hmap] at hi
      exact hi.symm.le.trans hm
    · simp only [if_neg ht,integral_zero]
      exact hM
  obtain ⟨G,hG,hP,hG'⟩ := RepulsiveChaos.disjoint_tuple_test_proof μ (N:=N) (d:=d) (n:=n) hd hn S hS T hTm (fun t Z => (hT t Z).1) hInt hdep
  refine ⟨G,hG,hP,?_⟩
  intro Z hZ w hw J hJ hinc
  have hh := hG' Z hZ w hw J hJ hinc
  have hsum : ∑ t, ∫ Z, T t Z ∂(Measure.pi fun _ : Fin N => μ) ≤ (N:ℝ)^d*M := by
    calc
      _ ≤ ∑ _t : Fin d → Fin N, M := Finset.sum_le_sum fun t _ => hmean t
      _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*Real.exp 1 by positivity)) le_rfl)
end ChaosF.Proofs
