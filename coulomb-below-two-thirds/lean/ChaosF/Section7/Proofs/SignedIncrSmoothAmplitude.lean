module

public import ChaosF.Section7.Proofs.SignedIncrAmplitudeJets
public import ChaosF.Section7.Proofs.SignedIncrQuarterCover
public import ChaosF.Section6.Proofs.FrozenMeanLocalInverse
public import ChaosF.Section6.Proofs.FrozenMeanMapGeometry

@[expose] public section
namespace ChaosF.S7
open Set Metric S6
open CoulombCutoff (Pos)
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- The smooth reference push of an operator amplitude supported in
the unit offset ball extends globally with its two derivative bounds. -/
theorem signed_incr_smooth_amplitude (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : Pos → Pos) (B : Pos → Pos →L[ℝ] Pos) (D : ℝ),
      0 ≤ D → ψ 0=0 →
      ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) →
      ContDiffOn ℝ 2 B (ball (0:Pos) 3) →
      (∀ x, 1<‖x‖ → B x=0) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x ∈ ball (0:Pos) 3, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) →
      (∀ x ∈ ball (0:Pos) 3, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j B x‖ ≤ D) →
      let g := Function.invFunOn ψ (ball (0:Pos) 3)
      let T := (ball (0:Pos) 2).indicator (fun y => frozenRecipJacobian (fderiv ℝ ψ (g y)) • B (g y))
      ContDiff ℝ 2 T ∧ (∀ x, ‖T x‖ ≤ C*D) ∧
      (∀ x, ‖iteratedFDeriv ℝ 2 T x‖ ≤ C*D) := by
  obtain ⟨C,hC,hT⟩ := signed_incr_transported_operator_jets M hM
  refine ⟨C,hC,?_⟩
  intro ψ B D hD hψ₀ hψ hB hB₀ hψn hψD hBD
  let U := ball (0:Pos) 3
  let V := ball (0:Pos) 2
  let g := Function.invFunOn ψ U
  let t := fun y => frozenRecipJacobian (fderiv ℝ ψ (g y)) • B (g y)
  have hd (x : Pos) (hx : x ∈ U) : DifferentiableAt ℝ ψ x :=
    (hψ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hA := frozen_map_approx_id ψ U (convex_ball _ _) hd hψn
  have h₀ : dist (ψ 0) 0 ≤ 1/8 := by simp [hψ₀]
  have hv : V ⊆ ψ '' U := frozen_map_covers_inner_ball ψ 0 hA h₀
  have hinj : InjOn ψ U := fun x hx y hy he => by
    have hh := frozen_map_anti_id ψ U hA x hx y hy
    rw [he,dist_self,mul_zero,dist_le_zero] at hh
    exact hh
  have hmap (y : Pos) (hy : y ∈ V) : g y ∈ U ∧ ψ (g y)=y := by
    obtain ⟨x,hx,rfl⟩ := hv hy
    unfold g
    rw [hinj.leftInvOn_invFunOn hx]
    exact ⟨hx,rfl⟩
  have hInv (y : Pos) (hy : y ∈ V) :
      ContDiffAt ℝ ∞ₛ g y ∧ fderiv ℝ g y=ContinuousLinearMap.inverse (fderiv ℝ ψ (g y)) := by
    have hh := frozen_invFunOn_contDiffAt (by simp : ∞ₛ ≠ 0) ψ U isOpen_ball hinj (g y) (hmap y hy).1
      (hψ.contDiffAt (isOpen_ball.mem_nhds (hmap y hy).1)) ((hψn (g y) (hmap y hy).1).trans (by norm_num))
    rwa [(hmap y hy).2] at hh
  have ht := hT ψ g B U V isOpen_ball isOpen_ball hψ
    (fun y hy => (hInv y hy).1.contDiffWithinAt) hB (fun y hy => (hmap y hy).1)
    (fun y hy => (hψn (g y) (hmap y hy).1).trans (by norm_num))
    (fun y hy => (hInv y hy).2) hψD D hD hBD
  have hsmall := frozen_map_small_support ψ 0 hA h₀
  have hzero (y : Pos) (hy : y ∈ V) (hy' : y ∉ ball (0:Pos) (3/2)) : t y=0 := by
    have hs : 1<‖g y‖ := by
      by_contra! hn
      have hh := hsmall (mem_image_of_mem ψ (show g y ∈ closedBall 0 1 by
        simpa [mem_closedBall,dist_zero_right] using hn))
      rw [(hmap y hy).2] at hh
      exact hy' (ball_subset_ball (by norm_num) hh)
    unfold t
    rw [hB₀ (g y) hs]
    exact (smul_zero (frozenRecipJacobian (fderiv ℝ ψ (g y))) : _ • (0 : Pos →L[ℝ] Pos)=0)
  have hreg := signed_incr_collar_extension 0 t 2 (C*D) (mul_nonneg hC hD) ht.1 hzero
    (fun y hy => ht.2 y hy 2 (by norm_num))
  refine ⟨hreg.1,fun y => ?_,hreg.2⟩
  by_cases hy : y ∈ V
  · simpa only [V,t,indicator_of_mem hy,norm_iteratedFDeriv_zero] using ht.2 y hy 0 (by norm_num)
  · simpa only [V,t,indicator_of_notMem hy,norm_zero] using mul_nonneg hC hD

end ChaosF.S7
