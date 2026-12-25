module

public import ChaosF.Final.Proofs.SmcA

/-! # Part F, `main_smooth_core` by coupling: L1 (`smc_flow_eq`).

On `[0,T]`, a core trajectory keeps all pairs `>= r_N` apart, so it solves the ODE of the force `K` there; the two solutions
of the `K`-system from the same datum agree on `[0,T]` by Lipschitz uniqueness on a compact convex ball. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The particle field of a `C^1` pair force is `C^1` on the configuration space. -/
theorem smc_field_contDiff {N : ℕ} (K : Pos → Pos) (hK : ContDiff ℝ 1 K) :
    ContDiff ℝ 1 (fun Z : Config N => CoulombCutoff.particleField K Z) := by
  unfold CoulombCutoff.particleField CoulombCutoff.particleForce
  fun_prop

/-- The particle field of a `C^1` pair force is Lipschitz on each ball of the configuration space. -/
theorem smc_field_lip {N : ℕ} (K : Pos → Pos) (hK : ContDiff ℝ 1 K) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L (fun Z : Config N => CoulombCutoff.particleField K Z)
      (Metric.closedBall (0 : Config N) R) :=
  ((smc_field_contDiff K hK).contDiffOn (s := Metric.closedBall (0 : Config N) R)).exists_lipschitzOnWith one_ne_zero
    (convex_closedBall _ _) (isCompact_closedBall _ _)

/-- On configurations whose pairs are all `>= r_N` apart, the `K`-field is the core field. -/
theorem smc_field_eq_newton {ζ : ℝ → ℝ} {β C₁ : ℝ} {N : ℕ} {K : Pos → Pos} (hK : smc_Core ζ β C₁ N K)
    (Z : Config N) (hZ : ∀ i j : Fin N, i ≠ j → smc_r N ≤ ‖(Z i).1 - (Z j).1‖) :
    CoulombCutoff.particleField K Z = newtonField ζ β Z := by
  unfold newtonField CoulombCutoff.particleField CoulombCutoff.particleForce
  funext i
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  exact hK.eq_core _ (hZ i j (Finset.ne_of_mem_erase hj).symm)

/-- Uniqueness on `[0, τ]` for two solutions of the `K`-system which stay in a ball, the second one only needing the
`K`-equation on `[0,T]`. -/
theorem smc_ode_unique {N : ℕ} (K : Pos → Pos) (hK : ContDiff ℝ 1 K) (γ δ : ℝ → Config N) (T τ : ℝ)
    (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t)
    (hδ : ∀ t ∈ Icc 0 T, HasDerivAt δ (CoulombCutoff.particleField K (δ t)) t) (h0 : γ 0 = δ 0) :
    γ τ = δ τ := by
  have hγc : ContinuousOn γ (Icc 0 T) := fun t _ => (hγ t).continuousAt.continuousWithinAt
  have hδc : ContinuousOn δ (Icc 0 T) := fun t ht => (hδ t ht).continuousAt.continuousWithinAt
  obtain ⟨R1, hR1⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hγc
  obtain ⟨R2, hR2⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn hδc
  obtain ⟨L, hL⟩ := smc_field_lip (N := N) K hK (max R1 R2)
  have hIcc : ∀ t ∈ Icc 0 τ, t ∈ Icc 0 T := fun t ht => ⟨ht.1, ht.2.trans hτT⟩
  have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ => fun Z : Config N => CoulombCutoff.particleField K Z)
    (s := fun _ => Metric.closedBall (0 : Config N) (max R1 R2)) (K := L) (f := γ) (g := δ) (a := 0) (b := τ)
    (fun _ _ => hL)
    (fun t _ => (hγ t).continuousAt.continuousWithinAt)
    (fun t _ => (hγ t).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.2 ((hR1 t (hIcc t (Ico_subset_Icc_self ht))).trans (le_max_left _ _)))
    (fun t ht => (hδ t (hIcc t ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hδ t (hIcc t (Ico_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht => mem_closedBall_zero_iff.2 ((hR2 t (hIcc t (Ico_subset_Icc_self ht))).trans (le_max_right _ _)))
    h0
  exact key ⟨hτ, le_rfl⟩

/-- L1 (`smc_flow_eq`): on `[0,T]` the `K`-flow and the core flow of a datum in `smc_G` coincide. -/
theorem smc_flow_eq (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β C₁ T : ℝ) (N : ℕ) (hN : 1 ≤ N) (K : Pos → Pos)
    (hK : smc_Core ζ β C₁ N K) (Z : Config N) (hZ : Z ∈ smc_G ζ β T K) :
    ∀ t ∈ Icc 0 T, General.flow K t Z = particleFlow ζ β t Z := by
  obtain ⟨⟨hCh, hpairs⟩, hKh⟩ := hZ
  intro τ hτ
  have hKs : ContDiff ℝ 1 K := hK.smooth.of_le (by exact_mod_cast le_top)
  have hflowK : General.flow K τ Z = Classical.choose hKh τ := by
    unfold General.flow
    rw [dif_pos hKh]
  have hpf : ∀ t, particleFlow ζ β t Z = Classical.choose hCh t := fun t => by
    unfold particleFlow
    rw [dif_pos hCh]
  rw [hflowK, hpf τ]
  obtain ⟨hK0, -, hKd⟩ := Classical.choose_spec hKh
  obtain ⟨hC0, -, hCd⟩ := Classical.choose_spec hCh
  have hdC : ∀ t ∈ Icc 0 T, HasDerivAt (Classical.choose hCh) (CoulombCutoff.particleField K (Classical.choose hCh t)) t := by
    intro t ht
    have e := smc_field_eq_newton hK (Classical.choose hCh t) (fun i j hij => by
      have := hpairs i j hij t ht
      rwa [hpf t] at this)
    rw [e]
    exact hCd t
  exact smc_ode_unique K hKs (Classical.choose hKh) (Classical.choose hCh) T τ hτ.1 hτ.2 hKd hdC
    (hK0.trans hC0.symm)

end ChaosF
