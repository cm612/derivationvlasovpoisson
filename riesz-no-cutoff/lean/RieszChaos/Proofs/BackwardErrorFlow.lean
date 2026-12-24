module

public import RieszChaos.Proofs.RegKernelFlow
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Uniform Lipschitz bound for the backward Vlasov characteristic `Φ 0 s`

`Proofs/RegKernelFlow.lean` proves the uniform Lipschitz bound for the forward
characteristic `z ↦ Φ t 0 z`.  This file proves the analogous bound for the
backward characteristic `z ↦ Φ 0 s z`, `s ∈ [0,T+1]`, by Gronwall in the reversed
time `τ = s - r`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.Proofs

/-- Gronwall in reversed time: `z ↦ Φ 0 s z` is uniformly Lipschitz on `[0,T+1]`. -/
theorem bf_back_dist_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ z z' : Phase,
      dist (Φ 0 s z) (Φ 0 s z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hCo : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ max 1 (2 * L) * ‖z - z'‖ :=
    fun t ht z z' => rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  have hvLip : ∀ t ∈ profileTimeInterval T,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (fun p => -vlasovField α f t p) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    show dist (-vlasovField α f t x) (-vlasovField α f t y) ≤ _
    rw [hK, dist_eq_norm, dist_eq_norm,
      show -vlasovField α f t x - -vlasovField α f t y =
        -(vlasovField α f t x - vlasovField α f t y) by abel, norm_neg]
    exact hCo t ht x y
  have hI : ∀ w : Phase, ∀ r ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
      ContinuousWithinAt (fun r => Φ r s w) (profileTimeInterval T) r := fun w r hr s hs =>
    (hframe.characteristics.deriv r hr s hs w).continuousWithinAt
  refine ⟨Real.exp (max 1 (2 * L) * (T + 1)), Real.exp_nonneg _, ?_⟩
  intro s hs x y
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hsI : s ∈ profileTimeInterval T := ⟨hs0, by linarith [hbase.hT]⟩
  have hsI' : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  -- the reversed trajectories `τ ↦ Φ (s - τ) s w`
  have hcont : ∀ w : Phase, ContinuousOn (fun τ : ℝ => Φ (s - τ) s w) (Icc 0 s) := by
    intro w
    have hc : ContinuousOn (fun r => Φ r s w) (profileTimeInterval T) :=
      fun r hr => hI w r hr s hsI
    refine hc.comp (f := fun τ : ℝ => s - τ) (by fun_prop) ?_
    intro τ hτ
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hder : ∀ w : Phase, ∀ τ ∈ Ico (0 : ℝ) s,
      HasDerivWithinAt (fun τ : ℝ => Φ (s - τ) s w)
        (-vlasovField α f (s - τ) (Φ (s - τ) s w)) (Ici τ) τ := by
    intro w τ hτ
    have hr1 : 0 < s - τ := by linarith [hτ.2]
    have hr2 : s - τ < T + 1 := by linarith [hτ.1, hbase.hT]
    have hrI : s - τ ∈ profileTimeInterval T := ⟨hr1.le, hr2.le⟩
    have hd := hframe.characteristics.deriv (s - τ) hrI s hsI w
    have hnhds : profileTimeInterval T ∈ 𝓝 (s - τ) := by
      unfold profileTimeInterval; exact Icc_mem_nhds (by linarith) hr2
    have hd' := hd.hasDerivAt hnhds
    have hlin : HasDerivAt (fun τ : ℝ => s - τ) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub s
    have hc := hd'.scomp τ hlin
    have he : (-1 : ℝ) • vlasovField α f (s - τ) (Φ (s - τ) s w) =
        -vlasovField α f (s - τ) (Φ (s - τ) s w) := by simp
    rw [he] at hc
    exact hc.hasDerivWithinAt
  have hv : ∀ τ ∈ Ico (0 : ℝ) s, LipschitzOnWith (max 1 (2 * L)).toNNReal
      (fun p => -vlasovField α f (s - τ) p) univ := fun τ hτ =>
    hvLip (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have ha : dist (Φ (s - 0) s x) (Φ (s - 0) s y) ≤ dist x y := by
    rw [sub_zero, hframe.characteristics.identity s hsI x,
      hframe.characteristics.identity s hsI y]
  have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
    (v := fun τ p => -vlasovField α f (s - τ) p) (K := (max 1 (2 * L)).toNNReal)
    (a := 0) (b := s) (f := fun τ => Φ (s - τ) s x) (g := fun τ => Φ (s - τ) s y)
    (δ := dist x y) hv (hcont x) (hder x) (fun _ _ => mem_univ _)
    (hcont y) (hder y) (fun _ _ => mem_univ _) ha
  have hgs := hg s ⟨hs0, le_rfl⟩
  simp only [sub_self] at hgs
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hexp : Real.exp ((max 1 (2 * L)).toNNReal * (s - 0)) ≤
      Real.exp (max 1 (2 * L) * (T + 1)) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    nlinarith [hsT, hC0]
  calc dist (Φ 0 s x) (Φ 0 s y) ≤ dist x y * Real.exp ((max 1 (2 * L)).toNNReal * (s - 0)) := hgs
    _ ≤ dist x y * Real.exp (max 1 (2 * L) * (T + 1)) := mul_le_mul_of_nonneg_left hexp hd0
    _ = Real.exp (max 1 (2 * L) * (T + 1)) * dist x y := by ring

end RieszChaos.Proofs
