module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

namespace RieszChaos.ProofsB

open scoped ContDiff

/-- Include the velocity of the selected mark in the pair of velocities. -/
noncomputable def mthree_marked_velocity_inclusion (sourceJ : Bool) : Pos →L[ℝ] Pos × Pos :=
  if sourceJ then ContinuousLinearMap.inr ℝ Pos Pos else ContinuousLinearMap.inl ℝ Pos Pos

theorem mthree_marked_velocity_inclusion_norm (sourceJ : Bool) (v : Pos) :
    ‖mthree_marked_velocity_inclusion sourceJ v‖ = ‖v‖ := by
  cases sourceJ <;> simp [mthree_marked_velocity_inclusion, Prod.norm_def]

/-- Restrict a velocity covector to the selected mark. -/
noncomputable def mthree_marked_velocity_restriction (sourceJ : Bool) :
    ((Pos × Pos) →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Pos (Pos × Pos) ℝ).flip
    (mthree_marked_velocity_inclusion sourceJ)

theorem mthree_marked_velocity_restriction_norm (sourceJ : Bool) :
    ‖mthree_marked_velocity_restriction sourceJ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro D
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D)
  intro a
  change ‖D (mthree_marked_velocity_inclusion sourceJ a)‖ ≤ _
  simpa only [mthree_marked_velocity_inclusion_norm] using
    D.le_opNorm (mthree_marked_velocity_inclusion sourceJ a)

/-- The derivative in either of the two velocity variables is the restriction
of the derivative in the pair of velocities. -/
theorem mthree_marked_velocity_fderiv
    {q : Pos × Pos → ℝ} (hq : Differentiable ℝ q) (sourceJ : Bool) (v w : Pos) :
    (if sourceJ then fderiv ℝ (fun b => q (v,b)) w else fderiv ℝ (fun a => q (a,w)) v) =
      mthree_marked_velocity_restriction sourceJ (fderiv ℝ q (v,w)) := by
  cases sourceJ
  · have hs : HasFDerivAt (fun a : Pos => (a,w))
        (ContinuousLinearMap.inl ℝ Pos Pos) v := by
      simpa using ((ContinuousLinearMap.inl ℝ Pos Pos).hasFDerivAt (x := v)).add_const
        ((0 : Pos), w)
    exact ((hq (v,w)).hasFDerivAt.comp v hs).fderiv
  · have hs : HasFDerivAt (fun b : Pos => (v,b))
        (ContinuousLinearMap.inr ℝ Pos Pos) w := by
      simpa using ((ContinuousLinearMap.inr ℝ Pos Pos).hasFDerivAt (x := w)).add_const
        (v, (0 : Pos))
    exact ((hq (v,w)).hasFDerivAt.comp w hs).fderiv

/-- A fixed second velocity slice preserves regularity and restricts the
iterated derivatives with operator norm at most one. -/
theorem mthree_velocity_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Pos × Pos → E} {m : ℕ} (hQ : ContDiff ℝ m Q) (w : Pos) :
    ContDiff ℝ m (fun a => Q (a,w)) ∧
    ∀ k ≤ m, ∀ v, ‖iteratedFDeriv ℝ k (fun a => Q (a,w)) v‖ ≤
      ‖iteratedFDeriv ℝ k Q (v,w)‖ := by
  refine ⟨hQ.comp (contDiff_id.prodMk contDiff_const), ?_⟩
  intro k hk v
  let L := mthree_marked_velocity_inclusion false
  let G := fun y : Pos × Pos => Q (y + (0,w))
  have hG : ContDiff ℝ m G := hQ.comp (contDiff_id.add contDiff_const)
  have heq : (fun a => Q (a,w)) = G ∘ L := by
    funext a
    simp [G, L, mthree_marked_velocity_inclusion]
  rw [heq, L.iteratedFDeriv_comp_right hG v (by exact_mod_cast hk)]
  have htranslate : iteratedFDeriv ℝ k G (L v) = iteratedFDeriv ℝ k Q (v,w) := by
    simpa [G, L, mthree_marked_velocity_inclusion] using
      (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := Q) k (0,w) (L v))
  rw [htranslate]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    simp [L, mthree_marked_velocity_inclusion_norm]
  have hprod : (∏ _ : Fin k, ‖L‖) ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg L) hL (n := k)
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

/-- For a (C^3) function of two velocities, either marked gradient is
(C^2) along the first velocity. Each jet is bounded by the corresponding
one-order-higher jet of the original function. -/
theorem mthree_marked_velocity_jets
    {q : Pos × Pos → ℝ} (hq : ContDiff ℝ 3 q) (sourceJ : Bool) (w : Pos) :
    let g := fun v => if sourceJ then fderiv ℝ (fun b => q (v,b)) w
                                else fderiv ℝ (fun a => q (a,w)) v
    ContDiff ℝ 2 g ∧ ∀ k ≤ (2 : ℕ), ∀ v,
      ‖iteratedFDeriv ℝ k g v‖ ≤ ‖iteratedFDeriv ℝ (k+1) q (v,w)‖ := by
  let R := mthree_marked_velocity_restriction sourceJ
  have hq' : ContDiff ℝ 2 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
  have hr : ContDiff ℝ (2 : ℕ) (R ∘ fderiv ℝ q) := R.contDiff.comp hq'
  have heq : (fun v => if sourceJ then fderiv ℝ (fun b => q (v,b)) w
                         else fderiv ℝ (fun a => q (a,w)) v) =
      fun v => (R ∘ fderiv ℝ q) (v,w) :=
    funext fun v => mthree_marked_velocity_fderiv (hq.differentiable (by norm_num)) sourceJ v w
  dsimp only
  rw [heq]
  obtain ⟨hC, hb⟩ := mthree_velocity_slice hr w
  refine ⟨hC, fun k hk v => (hb k hk v).trans ?_⟩
  calc
    _ ≤ ‖R‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ q) (v,w)‖ :=
      R.norm_iteratedFDeriv_comp_left hq'.contDiffAt (by exact_mod_cast hk)
    _ ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ q) (v,w)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (mthree_marked_velocity_restriction_norm sourceJ)
    _ = ‖iteratedFDeriv ℝ (k+1) q (v,w)‖ := norm_iteratedFDeriv_fderiv

end RieszChaos.ProofsB
