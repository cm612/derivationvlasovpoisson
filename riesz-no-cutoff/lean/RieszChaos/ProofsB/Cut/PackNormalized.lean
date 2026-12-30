module

public import RieszChaos.ProofsB.Cut.PackIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset

/-- Normalize each block by N⁻¹ and use the count of available blocks
to obtain the power of N for either pairs or triples. -/
theorem cut_pack_normalized {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype ι] {N r : ℕ} (hN : 1 ≤ N) (p : ι → X → ℝ) (B : ι → Finset (Fin N))
    {C D K : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hk : (Fintype.card ι : ℝ) ≤ K * N)
    (hs : ∀ f : Fin r → ι, Pairwise (fun i j => Disjoint (B (f i)) (B (f j))) →
      Integrable (fun x => ∏ i, p (f i) x) μ ∧ |∫ x, (∏ i, p (f i) x) ∂μ| ≤ C * D ^ r) :
    let P := fun x => cut_pack (fun e => (N:ℝ)⁻¹ * p e x) B r univ
    Integrable P μ ∧ |∫ x, P x ∂μ| ≤ C * (K * D)^r := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have h (f : Fin r → ι) (hf : Pairwise (fun i j => Disjoint (B (f i)) (B (f j)))) :
      Integrable (fun x => ∏ i, (N:ℝ)⁻¹ * p (f i) x) μ ∧
      |∫ x, (∏ i, (N:ℝ)⁻¹ * p (f i) x) ∂μ| ≤ (N:ℝ)⁻¹ ^ r * (C * D ^ r) := by
    simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    refine ⟨(hs f hf).1.const_mul _, ?_⟩
    rw [integral_const_mul, abs_mul, abs_of_nonneg (show 0 ≤ (N:ℝ)⁻¹^r by positivity)]
    exact mul_le_mul_of_nonneg_left (hs f hf).2 (by positivity)
  obtain ⟨hi,hb⟩ := cut_pack_integral_conditional (μ := μ) (r := r)
    (fun e x => (N:ℝ)⁻¹ * p e x) B (C := (N:ℝ)⁻¹^r * (C*D^r)) (by positivity) h
  refine ⟨hi, hb.trans ?_⟩
  calc
    _ ≤ (K * N)^r * ((N:ℝ)⁻¹^r * (C*D^r)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hk _) (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ hn.ne', mul_pow]; ring

end RieszChaos.ProofsB
