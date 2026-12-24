module

public import RieszChaos.Proofs.BeStaticTrip
public import RieszChaos.Proofs.BeStaticEst

/-!
# Integrability of the pair and triple sums on the i.i.d. sample (FILE 3)

Integrability of `∑_{i≠j} m(ω_i, ω_j)` and of `∑_{i,j,k distinct} G(ω_i, ω_j, ω_k)` and of their
squares, for `μ^{⊗N}` (`Measure.pi`).
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem bs_integrable_pair_sum {N : ℕ} {m : X → X → ℝ}
    (hm : Measurable (fun p : X × X => m p.1 p.2)) (hI : Integrable (fun p : X × X => m p.1 p.2) (μ.prod μ)) :
    Integrable (fun ω : Fin N → X => ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then m (ω i) (ω j) else 0)
      (Measure.pi fun _ : Fin N => μ) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  by_cases hij : i ≠ j
  · simp only [if_pos hij]
    exact be_integrable_pair (μ := μ) hij (G := fun p : X × X => m p.1 p.2) hm hI
  · simp only [if_neg hij]
    exact integrable_const 0

theorem bs_integrable_triple_sum {N : ℕ} {G : X × (X × X) → ℝ} (hG : Measurable G)
    (hGI : Integrable G (μ.prod (μ.prod μ))) :
    Integrable (fun ω : Fin N → X => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then G (ω i, (ω j, ω k)) else 0)
      (Measure.pi fun _ : Fin N => μ) := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · simp only [if_pos h]
    exact bs_integrable_triple_pi hG hGI h.1 h.2.1 h.2.2
  · simp only [if_neg h]
    exact integrable_const 0

theorem bs_integrable_triple_sum_sq {N : ℕ} {G : X × (X × X) → ℝ} (hG : Measurable G)
    (hG2 : Integrable (fun q => G q ^ 2) (μ.prod (μ.prod μ))) :
    Integrable (fun ω : Fin N → X => (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then G (ω i, (ω j, ω k)) else 0) ^ 2)
      (Measure.pi fun _ : Fin N => μ) := by
  set f : Fin N × (Fin N × Fin N) → (Fin N → X) → ℝ := fun p ω =>
    if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then G (ω p.1, (ω p.2.1, ω p.2.2)) else 0 with hf
  have hsum : ∀ ω : Fin N → X, (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then G (ω i, (ω j, ω k)) else 0) = ∑ p, f p ω := by
    intro ω
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
  simp_rw [hsum]
  have hmeasG : ∀ p : Fin N × (Fin N × Fin N),
      Measurable (fun ω : Fin N → X => G (ω p.1, (ω p.2.1, ω p.2.2))) := fun p =>
    hG.comp ((measurable_pi_apply p.1).prodMk ((measurable_pi_apply p.2.1).prodMk (measurable_pi_apply p.2.2)))
  have hmeas : ∀ p, AEStronglyMeasurable (f p) (Measure.pi fun _ : Fin N => μ) := by
    intro p
    by_cases h : p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
    · simp only [hf, if_pos h]
      exact (hmeasG p).aestronglyMeasurable
    · simp only [hf, if_neg h]
      exact aestronglyMeasurable_const
  have hsq : ∀ p, Integrable (fun ω => f p ω ^ 2) (Measure.pi fun _ : Fin N => μ) := by
    intro p
    by_cases h : p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
    · have := bs_integrable_triple_pi (G := fun q => G q ^ 2) (hG.pow_const 2) hG2 h.1 h.2.1 h.2.2
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp [hf, h]
    · simpa [hf, h] using (integrable_const (0 : ℝ))
  exact bs_sum_sq_integrable (f := f) hmeas hsq

end RieszChaos.Proofs
