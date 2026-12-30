module

public import RieszChaos.ProofsB.SoftReverse.RvsEndOps
public import RieszChaos.ProofsB.SoftReverse.RvsEndMom
public import RieszChaos.ProofsB.SoftReverse.RvsEndFin
public import RieszChaos.ProofsB.SoftReverse.RvsValMain
public import RieszChaos.ProofsB.SoftReverse.RvsVal2C
public import RieszChaos.ProofsB.SoftReverse.RvsWirRepl

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- The replacement hypothesis of `rvs_val_fin` for the asm sequence `A`, from `rvs_wir_repl`. -/
theorem rvsEnd_repl_asm (A : rvsAsmSeq) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hφ1 : ∀ j, 1 ≤ φ j) (hkl : ∀ j, (A.k j : ℝ) + (A.l j : ℝ) = (φ j : ℝ))
    (hkφ : ∀ j, A.k j ≤ φ j)
    (hkN : ∀ j, (φ j : ℝ) / Real.log (φ j) ≤ (A.k j : ℝ)) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ 3 ψ → (∃ K : ℝ, ∀ i : ℕ, i ≤ 3 → ∀ x : ℝ,
        ‖iteratedFDeriv ℝ i ψ x‖ ≤ K) →
      Tendsto (fun j => ∫ x, ψ (rvsForm (A.hp j) Finset.univ x)
          ∂(Measure.pi fun _ : Fin (A.k j) => A.P j)
        - ∫ y, ψ (rvsQuad (A.hp j) y) ∂(rvsGamma (A.m j))) atTop (𝓝 0) := by
  intro ψ hψ hψb
  obtain ⟨K0, hK0⟩ := hψb
  choose Kb hKb using A.hbdd
  have hc1 : 0 ≤ 4 * A.C₁ + 1 := by linarith [A.hC₁]
  have hRnn : ∀ j, 0 ≤ (4 * A.C₁ + 1) * Real.log ((A.k j : ℝ) + (A.l j : ℝ)) :=
    fun j => mul_nonneg hc1 (rvsAsm_log_nonneg A j)
  have hconv := rvsEnd_repl_conv (4 * A.C₁ + 1) A.C₂ A.σ hc1 A.hC₂ A.hσ0
    (by linarith [A.hσ]) φ A.k hφ hφ1 hkφ hkN
  refine rvs_wir_repl A.m A.k A.P A.hk A.hp (fun j => (A.hp_spec j).1) Kb
    (fun j => Real.sqrt ((4 * A.C₁ + 1) * Real.log ((A.k j : ℝ) + (A.l j : ℝ))))
    (fun j => A.C₂ * ((A.k j : ℝ) + (A.l j : ℝ)) ^ A.σ
      + (4 * A.C₁ + 1) * Real.log ((A.k j : ℝ) + (A.l j : ℝ)))
    (fun j => A.hcent j) (fun j => A.hcov j) (fun j => hKb j)
    (fun j => Real.sqrt_nonneg _) (fun j => (A.hp_spec j).2.2.1)
    (fun j => (A.hp_spec j).2.2.2.1) ?_ ?_ ?_ ψ hψ K0 hK0
  · intro j
    rw [Real.sq_sqrt (hRnn j)]
    exact (A.hp_spec j).2.2.2.2
  · refine Tendsto.congr (fun j => ?_) hconv.1
    simp only [hkl j]
  · refine Tendsto.congr (fun j => ?_) hconv.2
    simp only [hkl j]

/-- Finite case: `∫ max(1 - ·, 0) → 2Φ(a/√2) - 1`, from `rvs_val_fin`. -/
theorem rvsEnd_fin_val (A : rvsAsmSeq) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hφ1 : ∀ j, 1 ≤ φ j) (hkl : ∀ j, (A.k j : ℝ) + (A.l j : ℝ) = (φ j : ℝ))
    (hkφ : ∀ j, A.k j ≤ φ j)
    (hkN : ∀ j, (φ j : ℝ) / Real.log (φ j) ≤ (A.k j : ℝ))
    (a : ℝ) (ha : 0 ≤ a)
    (hHS : Tendsto (fun j => rvsHS (A.hp j)) atTop (𝓝 (4 * a ^ 2)))
    (hop : Tendsto (fun j => ‖A.hp j‖) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x : Fin (A.k j) → RvsV (A.m j),
        max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (A.hp j) - rvsForm (A.hp j) Finset.univ x)) 0
        ∂(Measure.pi fun _ : Fin (A.k j) => A.P j)) atTop
      (𝓝 (2 * RieszChaos.Concentration.standardNormalCDF (a / Real.sqrt 2) - 1)) := by
  have hφR : Tendsto (fun j => ((φ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ
  refine rvs_val_fin A.m A.k A.P A.hk A.hp (fun j x y => ((A.hp_spec j).1 x y).symm)
    (fun j => (φ j : ℝ) ^ (1 / 20 : ℝ)) ?_ ?_ a ha hop hHS
    (rvsEnd_repl_asm A φ hφ hφ1 hkl hkφ hkN)
  · intro j
    exact Real.one_le_rpow (by exact_mod_cast hφ1 j) (by norm_num)
  · exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hφR

/-- Infinite case: `∫ max(1 - ·, 0) → 1`, from `rvs_val_inf`. -/
theorem rvsEnd_inf_val (A : rvsAsmSeq) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hφ1 : ∀ j, 1 ≤ φ j) (hkφ : ∀ j, A.k j ≤ φ j)
    (hmom : ∀ j, RvsMom (A.P j))
    (hb : ∀ j (x : RvsV (A.m j)), ‖A.hp j x‖ ≤ (1 / 4) * ‖x‖)
    (hHS : Tendsto (fun j => rvsHS (A.hp j)) atTop atTop) :
    Tendsto (fun j => ∫ x : Fin (A.k j) → RvsV (A.m j),
        max (1 - rvsTruncGA ((φ j : ℝ) ^ (1 / 20 : ℝ))
          (-rvsM (A.hp j) - rvsForm (A.hp j) Finset.univ x)) 0
        ∂(Measure.pi fun _ : Fin (A.k j) => A.P j)) atTop (𝓝 1) := by
  have hφR : Tendsto (fun j => ((φ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ
  refine rvs_val_inf A.m A.k A.P A.hk A.hp (fun j x y => ((A.hp_spec j).1 x y).symm) hb
    (fun j => (φ j : ℝ) ^ (1 / 20 : ℝ)) ?_ hHS hmom ?_
  · intro j
    exact Real.one_le_rpow (by exact_mod_cast hφ1 j) (by norm_num)
  · intro j
    obtain ⟨K, hK⟩ := A.hbdd j
    exact ⟨max K 0, le_max_right _ _, hK.mono fun x hx => hx.trans (le_max_left _ _)⟩

end RieszChaos.ProofsB
