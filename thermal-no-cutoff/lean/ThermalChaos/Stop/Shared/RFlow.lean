module
public import ThermalChaos.Stop.Shared.Positions
public import ThermalChaos.Stop.Shared.Path
public import ThermalChaos.Stop.Defs

/-! Gate E2b, ST-7.  Proof of the frozen statement `R_lipschitz_flow` (Stop/Loss.lean): Lipschitz bound of `R` along
the live flow in terms of the integrated speeds.  Route: `R_lipschitz_positions` (positions) and `path_length`
(per-particle displacement `≤ ∫ ‖V_i‖`), then integral-sum exchange. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set

theorem R_lipschitz_flow_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (Z : Config g N) (t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ ≤ t₂ → survives g s t₂ Z →
        |Rval g a (configPos (liveFlow g s t₂ Z)) - Rval g a (configPos (liveFlow g s t₁ Z))| ≤
          C * (N:ℝ)^2 * ∫ u in Icc t₁ t₂, ∑ i, ‖(liveFlow g s u Z i).2‖ := by
  obtain ⟨C, hC, hpos⟩ := R_lipschitz_positions g hg
  refine ⟨C, hC, fun a ha ha' => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hpos a ha ha'
  refine ⟨N₀, fun N hN hN2 Z t₁ t₂ h1 h12 hs => ?_⟩
  rcases eq_or_lt_of_le h12 with heq | hlt
  · subst heq
    rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc (fun u _ => Finset.sum_nonneg fun i _ => norm_nonneg _))
  have ht2 : 0 < t₂ := lt_of_le_of_lt h1 hlt
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z t₂ ht2 hs
  have hint : ∀ i : Fin N, IntegrableOn (fun u => ‖(liveFlow g s u Z i).2‖) (Icc t₁ t₂) := by
    intro i
    have hc : ContinuousOn (fun u => ‖(liveFlow g s u Z i).2‖) (Icc t₁ t₂) :=
      ((traj_vel_continuousOn g s (FlowProofs.liftConfig g Z) t₂ (fun t => liveLift g s t Z) hT i).norm).mono
        (Icc_subset_Icc h1 le_rfl)
    exact hc.integrableOn_Icc
  have hsum : ∑ i, distance g (configPos (liveFlow g s t₂ Z) i).val (configPos (liveFlow g s t₁ Z) i).val ≤
      ∫ u in Icc t₁ t₂, ∑ i, ‖(liveFlow g s u Z i).2‖ := by
    rw [integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_le_sum (fun i _ => path_length g hg s hN2 Z t₁ t₂ h1 h12 hs i)
  have hR := hN₀ N hN hN2 (configPos (liveFlow g s t₂ Z)) (configPos (liveFlow g s t₁ Z))
  refine hR.trans ?_
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end ThermalChaos.StopProofs
