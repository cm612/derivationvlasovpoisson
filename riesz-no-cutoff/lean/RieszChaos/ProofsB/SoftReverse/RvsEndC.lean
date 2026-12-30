module

public import RieszChaos.ProofsB.SoftReverse.RvsWirExt
public import RieszChaos.ProofsB.SoftReverse.RvsEndA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- One-index data for every `j`: kernels `r j` chosen from the input `K`, and the
features, operators `h j`, `d j` from `rvs_wir_ext` with `δ = 1/φ j`. -/
theorem rvsEnd_wir {σ T C : ℝ} {β : ℝ → ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (hσ0 : 0 ≤ σ) (hC : 0 < C) (hCT : C * T ≤ 1 / 9)
    (N₀ : ℕ) (K : (N : ℕ) → (t : ℝ) →
      Option (RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N)
        (C * (N : ℝ) ^ σ) C (C * t)))
    (hKex : ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T, ∃ r, K N t = some r)
    (φ : ℕ → ℕ) (t : ℕ → ℝ) (hφ100 : ∀ j, 100 ≤ φ j) (hφN : ∀ j, N₀ ≤ φ j)
    (ht : ∀ j, t j ∈ softTimeInterval T)
    (hF : ∀ j, IsProbabilityMeasure (vlasovMeasure (fd (φ j)) (t j))) :
    ∃ r : (j : ℕ) → RvsRevKernel (vlasovMeasure (fd (φ j)) (t j)) (softLogScale σ (φ j))
        (C * (φ j : ℝ) ^ σ) C (C * t j),
      (∀ j, K (φ j) (t j) = some (r j)) ∧
      ∃ (m : ℕ → ℕ) (F : ∀ j, RvsFeat (vlasovMeasure (fd (φ j)) (t j)) (m j))
        (h d : ∀ j, RvsV (m j) →L[ℝ] RvsV (m j)),
        ∀ j,
          (h j).toLinearMap.IsSymmetric ∧ (d j).toLinearMap.IsSymmetric ∧
          (1 + h j) * (1 + d j) = 1 ∧ (1 + d j) * (1 + h j) = 1 ∧
          (∀ x, ‖h j x‖ ≤ 1 / 8 * ‖x‖) ∧ ‖h j‖ ≤ max (C * t j) 0 + 1 / (φ j : ℝ) ∧
          (∀ z, ‖h j ((F j).e z)‖ ≤ Real.sqrt (C * softLogScale σ (φ j))) ∧
          (∀ z w, |inner ℝ ((F j).e z) (h j ((F j).e w))| ≤ C * (φ j : ℝ) ^ σ) ∧
          (∫ p, ((r j).H p.1 p.2 - inner ℝ ((F j).e p.1) (h j ((F j).e p.2))) ^ 2
              ∂((vlasovMeasure (fd (φ j)) (t j)).prod (vlasovMeasure (fd (φ j)) (t j)))
            ≤ (1 / (φ j : ℝ)) ^ 2) ∧
          |rvsM (h j) - RieszChaos.m (r j).𝒞| ≤ 1 / (φ j : ℝ) ∧
          |Real.sqrt (rvsHS (d j)) - hsNorm (r j).D (r j).hsD| ≤ 1 / (φ j : ℝ) ∧
          Real.sqrt (rvsHS (h j)) ≤ 2 * hsNorm (r j).D (r j).hsD + 1 / (φ j : ℝ) ∧
          (∀ N : ℕ, 0 < N → ∫ Z : Config N,
              (pairKernelAverage (r j).H Z - rvsForm (h j) Finset.univ
                (fun i => (F j).e (Z i))) ^ 2
                ∂(Measure.pi fun _ : Fin N => vlasovMeasure (fd (φ j)) (t j))
              ≤ (1 / (φ j : ℝ)) ^ 2) := by
  have hex : ∀ j, ∃ r, K (φ j) (t j) = some r := fun j => hKex (φ j) (hφN j) (t j) (ht j)
  choose r hr using hex
  have hφpos : ∀ j, (1 : ℝ) ≤ (φ j : ℝ) := fun j =>
    by exact_mod_cast (show 1 ≤ φ j by have := hφ100 j; omega)
  have hwir : ∀ j, ∃ (m : ℕ) (F : RvsFeat (vlasovMeasure (fd (φ j)) (t j)) m)
      (h d : RvsV m →L[ℝ] RvsV m),
      (h.toLinearMap.IsSymmetric ∧ d.toLinearMap.IsSymmetric ∧
      (1 + h) * (1 + d) = 1 ∧ (1 + d) * (1 + h) = 1 ∧
      (∀ x, ‖h x‖ ≤ 1 / 8 * ‖x‖) ∧ ‖h‖ ≤ max (C * t j) 0 + 1 / (φ j : ℝ) ∧
      (∀ z, ‖h ((F).e z)‖ ≤ Real.sqrt (C * softLogScale σ (φ j))) ∧
      (∀ z w, |inner ℝ ((F).e z) (h ((F).e w))| ≤ C * (φ j : ℝ) ^ σ) ∧
      (∫ p, ((r j).H p.1 p.2 - inner ℝ ((F).e p.1) (h ((F).e p.2))) ^ 2
          ∂((vlasovMeasure (fd (φ j)) (t j)).prod (vlasovMeasure (fd (φ j)) (t j)))
        ≤ (1 / (φ j : ℝ)) ^ 2) ∧
      |rvsM h - RieszChaos.m (r j).𝒞| ≤ 1 / (φ j : ℝ) ∧
      |Real.sqrt (rvsHS d) - hsNorm (r j).D (r j).hsD| ≤ 1 / (φ j : ℝ) ∧
      Real.sqrt (rvsHS h) ≤ 2 * hsNorm (r j).D (r j).hsD + 1 / (φ j : ℝ) ∧
      (∀ N : ℕ, 0 < N → ∫ Z : Config N,
          (pairKernelAverage (r j).H Z - rvsForm h Finset.univ
            (fun i => (F).e (Z i))) ^ 2
            ∂(Measure.pi fun _ : Fin N => vlasovMeasure (fd (φ j)) (t j))
          ≤ (1 / (φ j : ℝ)) ^ 2)) := by
    intro j
    haveI := hF j
    have hpos : (0 : ℝ) < φ j := by linarith [hφpos j]
    have hδ : (0 : ℝ) < 1 / (φ j : ℝ) := one_div_pos.mpr hpos
    have hδ1 : 1 / (φ j : ℝ) ≤ 1 / 100 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hφ100 j)
    have ht0 : 0 ≤ t j := (ht j).1
    have htT : t j ≤ T := (ht j).2
    have hθ : C * t j ≤ 1 / 9 :=
      le_trans (mul_le_mul_of_nonneg_left htT hC.le) hCT
    have hR : 0 ≤ C * softLogScale σ (φ j) := by
      rw [rvsEnd_softLogScale σ (show 1 ≤ φ j by have := hφ100 j; omega)]
      apply mul_nonneg hC.le
      apply mul_nonneg hσ0
      exact Real.log_nonneg (hφpos j)
    obtain ⟨m, F, h, d, hw⟩ := rvs_wir_ext (r j) hθ
      (mul_nonneg hC.le (Real.rpow_nonneg (by linarith [hφpos j]) _)) hR hδ hδ1
    exact ⟨m, F, h, d, hw⟩
  choose m F h d hw using hwir
  exact ⟨r, fun j => hr j, m, F, h, d, hw⟩

end RieszChaos.ProofsB
