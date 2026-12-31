module

public import RieszChaos.ProofsB.DenseData.DexMain
public import RieszChaos.ProofsB.VarCor.VarCorDenseMain

/-! # `cor:dense` with its data

`corollary_dense_law` holds for every family of data on `[0,T_A]` with the prescribed initial densities.
Such a family exists (`dense_data_exists`), so the corollary has a form without this assumption. -/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace RieszChaos

open RieszChaos.ProofsB

/-- `cor:dense` for the global solutions with initial densities `normalizedExpDensity u`, one law of the
perturbation for all `u`. The family `X` is chosen before the ranks, the radii and the set of times. -/
theorem corollary_dense_law_data :
    ∀ A : ℝ, 0 < A → ∃ T_A : ℝ, 0 < T_A ∧ ∃ X : CbSmoothProfile → FixedDatumRaw,
      (∀ u, fixedDatumInitial (X u) = normalizedExpDensity u ∧ IsSmoothFixedDatum T_A (X u)) ∧
      ∀ (k : ℕ → ℕ) (r : ℕ → ℝ), (∀ N : ℕ, k N ≤ N) →
        Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
        (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
        Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
        ∀ (D : Set ℝ), IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) → D.Countable →
          CorDenseDenseGdelta T_A k r D X A ∧ CorDensePerturbationLaw T_A k r D X A := by
  intro A hA
  obtain ⟨T, hT, h⟩ := corollary_dense_law A hA
  obtain ⟨X, hX⟩ := dense_data_exists T hT
  exact ⟨T, hT, X, hX, fun k r hk hf hr hrat D hD hDc =>
    h k r hk hf hr hrat D hD hDc X (fun u _ => (hX u).1) (fun u _ => (hX u).2)⟩

end RieszChaos
