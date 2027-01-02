module

public import VPFPChaos.Tracking.Core.Flow.ExistOde

/-!
# Differentiability of the endpoint map of a Lipschitz ODE

For a field `G r y` with derivative `Dg r y` in the phase, bounded by `L` and Lipschitz with
constant `K₂`, the endpoint map `z ↦ γ_z t` of integral solutions is differentiable, and its
derivative at `z` is the value at `t` of the solution of the linearized equation along `γ_z`.
The linearized solutions are obtained by a basis expansion, which also gives linearity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open MeasureTheory Set Metric Filter Topology

set_option linter.unusedSectionVars false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Clamp of the time variable into `[s,t]`. -/
def trkCF_clamp (s t r : ℝ) : ℝ := max s (min r t)

/-- Taylor estimate: `‖G y' - G y - Dg y (y' - y)‖ ≤ K₂ ‖y' - y‖²`. -/
theorem trkCF_taylor {G : V → V} {Dg : V → V →L[ℝ] V} {K₂ : ℝ}
    (hd : ∀ y, HasFDerivAt G (Dg y) y) (hDl : ∀ y y', ‖Dg y - Dg y'‖ ≤ K₂ * ‖y - y'‖)
    (hK₂ : 0 ≤ K₂) (y y' : V) :
    ‖G y' - G y - Dg y (y' - y)‖ ≤ K₂ * ‖y' - y‖ ^ 2 := by
  set ρ := ‖y' - y‖ with hρ
  set g : V → V := fun x => G x - Dg y (x - y) with hg
  have hgd : ∀ x ∈ closedBall y ρ, HasFDerivWithinAt g (Dg x - Dg y) (closedBall y ρ) x := by
    intro x _
    have h1 : HasFDerivAt (fun x => Dg y (x - y)) (Dg y) x := by
      have hs : HasFDerivAt (fun x : V => x - y) (ContinuousLinearMap.id ℝ V) x :=
        (hasFDerivAt_id x).sub_const y
      exact (Dg y).hasFDerivAt.comp x hs
    exact ((hd x).sub h1).hasFDerivWithinAt
  have hbound : ∀ x ∈ closedBall y ρ, ‖Dg x - Dg y‖ ≤ K₂ * ρ := by
    intro x hx
    have := hDl x y
    have hxy : ‖x - y‖ ≤ ρ := by simpa [dist_eq_norm] using hx
    calc ‖Dg x - Dg y‖ ≤ K₂ * ‖x - y‖ := hDl x y
      _ ≤ K₂ * ρ := mul_le_mul_of_nonneg_left hxy hK₂
  have hconv : Convex ℝ (closedBall y ρ) := convex_closedBall y ρ
  have hy : y ∈ closedBall y ρ := mem_closedBall_self (norm_nonneg _)
  have hy' : y' ∈ closedBall y ρ := by
    simp [hρ, dist_eq_norm]
  have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hgd hbound hy hy'
  have hgy : g y = G y := by simp [hg]
  have hgy' : g y' = G y' - Dg y (y' - y) := rfl
  have h2 : ‖G y' - G y - Dg y (y' - y)‖ = ‖g y' - g y‖ := by
    rw [hgy', hgy]; congr 1; abel
  rw [h2]
  calc ‖g y' - g y‖ ≤ K₂ * ρ * ‖y' - y‖ := by simpa using this
    _ = K₂ * ‖y' - y‖ ^ 2 := by rw [hρ]; ring

/-- A linearized solution along `γ` on `[s,t]` with initial value `h`. -/
def trkCF_linSol (Dg : ℝ → V → V →L[ℝ] V) (γ : ℝ → V) (s t : ℝ) (η : ℝ → V) (h : V) : Prop :=
  trkCF_IsSol (fun r v => Dg r (γ (trkCF_clamp s t r)) v) s t η ∧ η s = h

section Linear

variable {T s t : ℝ} {A : ℝ → V →L[ℝ] V}

/-- The zero function solves the linear equation with initial value `0`. -/
lemma trkCF_lin_zero : trkCF_IsSol (fun r v => A r v) s t (fun _ => 0) := by
  refine ⟨continuousOn_const, fun u _ => ?_⟩
  simp

/-- Integrability of `r ↦ A r (η r)` on `[s,u] ⊆ [0,T]` for a continuous coefficient. -/
lemma trkCF_lin_intervalIntegrable (hA : ContinuousOn (fun p : ℝ × V => A p.1 p.2) (Icc 0 T ×ˢ univ))
    (hsub : Icc s t ⊆ Icc 0 T) {η : ℝ → V} (hη : trkCF_IsSol (fun r v => A r v) s t η)
    {u : ℝ} (hu : u ∈ Icc s t) :
    IntervalIntegrable (fun r => A r (η r)) volume s u := by
  have hsub' : Icc s u ⊆ Icc 0 T := fun r hr => hsub ⟨hr.1, hr.2.trans hu.2⟩
  have hc : ContinuousOn η (Icc s u) := hη.1.mono (Icc_subset_Icc le_rfl hu.2)
  exact (trkCF_integrand_continuousOn hA hsub' hc).intervalIntegrable_of_Icc hu.1

/-- Sums of two linear solutions are linear solutions. -/
lemma trkCF_lin_add (hA : ContinuousOn (fun p : ℝ × V => A p.1 p.2) (Icc 0 T ×ˢ univ))
    (hsub : Icc s t ⊆ Icc 0 T) {η₁ η₂ : ℝ → V}
    (h₁ : trkCF_IsSol (fun r v => A r v) s t η₁) (h₂ : trkCF_IsSol (fun r v => A r v) s t η₂) :
    trkCF_IsSol (fun r v => A r v) s t (fun u => η₁ u + η₂ u) := by
  refine ⟨h₁.1.add h₂.1, fun u hu => ?_⟩
  have hI1 := trkCF_lin_intervalIntegrable hA hsub h₁ hu
  have hI2 := trkCF_lin_intervalIntegrable hA hsub h₂ hu
  have hsum : ∫ r in s..u, A r (η₁ r + η₂ r) =
      (∫ r in s..u, A r (η₁ r)) + ∫ r in s..u, A r (η₂ r) := by
    rw [← intervalIntegral.integral_add hI1 hI2]
    congr 1
    funext r
    rw [map_add]
  show η₁ u + η₂ u = (η₁ s + η₂ s) + ∫ r in s..u, A r (η₁ r + η₂ r)
  rw [hsum, h₁.2 u hu, h₂.2 u hu]
  dsimp only
  abel

/-- Scalar multiples of linear solutions are linear solutions. -/
lemma trkCF_lin_smul (hA : ContinuousOn (fun p : ℝ × V => A p.1 p.2) (Icc 0 T ×ˢ univ))
    (hsub : Icc s t ⊆ Icc 0 T) (c : ℝ) {η : ℝ → V}
    (h : trkCF_IsSol (fun r v => A r v) s t η) :
    trkCF_IsSol (fun r v => A r v) s t (fun u => c • η u) := by
  refine ⟨h.1.const_smul c, fun u hu => ?_⟩
  have hI := trkCF_lin_intervalIntegrable hA hsub h hu
  have hsm : ∫ r in s..u, A r (c • η r) = c • ∫ r in s..u, A r (η r) := by
    rw [← intervalIntegral.integral_smul]
    congr 1
    funext r
    rw [map_smul]
  show c • η u = c • η s + ∫ r in s..u, A r (c • η r)
  rw [hsm, h.2 u hu, smul_add]

/-- Finite linear combinations of linear solutions are linear solutions. -/
lemma trkCF_lin_sum {ι : Type*} (hA : ContinuousOn (fun p : ℝ × V => A p.1 p.2) (Icc 0 T ×ˢ univ))
    (hsub : Icc s t ⊆ Icc 0 T) (S : Finset ι) (c : ι → ℝ) (η : ι → ℝ → V)
    (h : ∀ i ∈ S, trkCF_IsSol (fun r v => A r v) s t (η i)) :
    trkCF_IsSol (fun r v => A r v) s t (fun u => ∑ i ∈ S, c i • η i u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (trkCF_lin_zero (A := A) (s := s) (t := t))
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, trkCF_IsSol (fun r v => A r v) s t (η i) :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h1 := trkCF_lin_smul (c := c j) hA hsub (h j (Finset.mem_insert_self j S))
    have h2 := trkCF_lin_add hA hsub h1 (ih hS)
    simpa [Finset.sum_insert hj, add_comm] using h2

end Linear

end VPFPChaos.Tracking.Core.Flow
