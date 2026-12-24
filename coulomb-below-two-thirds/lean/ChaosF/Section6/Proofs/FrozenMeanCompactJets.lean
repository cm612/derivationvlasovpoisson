module
public import ChaosF.Section6.Proofs.FrozenMeanDeterminant
public import ChaosF.Section6.Proofs.FrozenMeanLocalInverse
public import Mathlib.Analysis.Calculus.Deriv.Abs

@[expose] public section
namespace ChaosF.S6
open Set Metric

/-- A fixed finite set of derivatives of a smooth map is uniformly
bounded on a compact set. This does not require the set to be open. -/
theorem frozen_uniform_jet_on_compact
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (S : Set X) (hS : IsCompact S)
    (N : WithTop ENat) (n : ℕ) (hn : (n : WithTop ENat) ≤ N)
    (hf : ∀ x ∈ S, ContDiffAt ℝ N f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  classical
  have hb (j : ℕ) (hj : j ≤ n) : ∃ K : ℝ, ∀ x ∈ S, ‖iteratedFDeriv ℝ j f x‖ ≤ K := by
    have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f x‖) S := by
      intro x hx
      exact ((hf x hx).continuousAt_iteratedFDeriv ((by exact_mod_cast hj : (j : WithTop ENat) ≤ n).trans hn)).norm.continuousWithinAt
    obtain ⟨K,hK⟩ := (hS.image_of_continuousOn hc).bddAbove
    exact ⟨K,fun x hx => hK ⟨x,hx,rfl⟩⟩
  let K (j : ℕ) := if hj : j ≤ n then Classical.choose (hb j hj) else 0
  let C : ℝ := ∑ j ∈ Finset.range (n+1), max 0 (K j)
  refine ⟨C,Finset.sum_nonneg fun j _ => le_max_left _ _,?_⟩
  intro x hx j hj
  have hb' : ‖iteratedFDeriv ℝ j f x‖ ≤ K j := by
    unfold K
    rw [dif_pos hj]
    exact Classical.choose_spec (hb j hj) x hx
  exact hb'.trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_left 0 (K k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

local notation "X" => EuclideanSpace ℝ (Fin 3)
local notation "T" => X →L[ℝ] X

noncomputable def frozenRecipJacobian (A : T) : ℝ := |A.det|⁻¹

theorem frozen_recip_jacobian_contDiffAt {A : T} {n : ENat} (hA : A.det ≠ 0) :
    ContDiffAt ℝ (n : WithTop ENat) frozenRecipJacobian A := by
  have h : ContDiffAt ℝ (n : WithTop ENat) (fun B : T => B.det) A :=
    (frozen_det_contDiff.of_le le_top).contDiffAt
  exact (h.abs hA).inv (abs_ne_zero.mpr hA)

theorem frozen_det_ne_zero_on_half_ball (A : T)
    (hA : ‖A-ContinuousLinearMap.id ℝ X‖ ≤ 1/2) : A.det ≠ 0 := by
  obtain ⟨e,he,_⟩ := frozen_near_id_linear_inverse A hA
  rw [←he,ContinuousLinearMap.det]
  exact e.toLinearEquiv.isUnit_det'.ne_zero

/-- The reciprocal absolute determinant, and every derivative up to
a fixed order, is bounded on the half-ball of allowed derivatives. -/
theorem frozen_recip_jacobian_jet_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : T),
      ‖A-ContinuousLinearMap.id ℝ X‖ ≤ 1/2 →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j frozenRecipJacobian A‖ ≤ C := by
  let S := closedBall (ContinuousLinearMap.id ℝ X) (1/2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hc (A : T) (hA : A ∈ S) : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) frozenRecipJacobian A :=
    frozen_recip_jacobian_contDiffAt (frozen_det_ne_zero_on_half_ball A
      (by simpa only [S,mem_closedBall,dist_eq_norm] using hA))
  obtain ⟨C,hC,hb⟩ := frozen_uniform_jet_on_compact frozenRecipJacobian S hS ((⊤ : ENat) : WithTop ENat) n (by simp) hc
  exact ⟨C,hC,fun A hA => hb A (by simpa only [S,mem_closedBall,dist_eq_norm] using hA)⟩

end ChaosF.S6
