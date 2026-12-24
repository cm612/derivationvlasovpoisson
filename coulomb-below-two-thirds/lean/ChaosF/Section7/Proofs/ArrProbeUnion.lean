module

public import ChaosF.MathlibImports

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

/-- Uniform bounds on the per-tuple grids bound the number of joint time choices. -/
theorem arr_probe_grid_card {k : ℕ} (G : Fin k → Finset ℝ) (D : ℝ)
    (hcard : ∀ i, ((G i).card : ℝ) ≤ D) :
    ((Fintype.piFinset G).card : ℝ) ≤ D ^ k := by
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Fin.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hcard i)

/-- A finite union over all time choices trades one power of `z / R`
per tuple for the number of grid points. -/
theorem arr_probe_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k : ℕ} {R z C : ℝ} (hR : 0 < R) (hz : 0 < z) (hC : 0 ≤ C)
    (G : Fin k → Finset ℝ) (hcard : ∀ i, ((G i).card : ℝ) ≤ 202 * R / z)
    (A : (Fin k → ℝ) → Set Ω) (B : Set Ω)
    (hcover : ∀ x ∈ B, ∃ t : Fin k → ℝ, (∀ i, t i ∈ G i) ∧ x ∈ A t)
    (hvol : ∀ t, (∀ i, t i ∈ G i) → μ (A t) ≤ ENNReal.ofReal ((C * (z / R) ^ 3) ^ k)) :
    μ B ≤ ENNReal.ofReal ((202 * C * (z / R) ^ 2) ^ k) := by
  let J := Fintype.piFinset G
  let D := 202 * R / z
  let p := C * (z / R) ^ 3
  have hp : 0 ≤ p := by
    dsimp [p]
    positivity
  have hJ : (J.card : ℝ) ≤ D ^ k := arr_probe_grid_card G D hcard
  have hsub : B ⊆ ⋃ t ∈ J, A t := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := hcover x hx
    exact mem_iUnion₂.mpr ⟨t, Fintype.mem_piFinset.mpr ht, hxt⟩
  have hfactor : D * p = 202 * C * (z / R) ^ 2 := by
    dsimp only [D, p]
    field_simp [hR.ne', hz.ne']
  calc
    μ B ≤ μ (⋃ t ∈ J, A t) := measure_mono hsub
    _ ≤ ∑ t ∈ J, μ (A t) := measure_biUnion_finset_le J A
    _ ≤ ∑ _t ∈ J, ENNReal.ofReal (p ^ k) :=
      Finset.sum_le_sum fun t ht => hvol t (Fintype.mem_piFinset.mp ht)
    _ = ENNReal.ofReal ((J.card : ℝ) * p ^ k) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (D ^ k * p ^ k) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hJ (pow_nonneg hp _))
    _ = _ := by rw [← mul_pow, hfactor]

end ChaosF.Proofs
