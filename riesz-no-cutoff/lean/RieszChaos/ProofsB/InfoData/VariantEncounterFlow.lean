module

public import RieszChaos.ProofsB.InfoData.VariantLinearisedKernel
public import CoulombCutoff.Infra.VP.Characteristics

/-! # Separate relative position and absolute velocity tolerances -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff

/-- From small position and velocity errors at the crossing time and a
bounded field, obtain the normalized straight-line error and the two
velocity-coordinate errors that feed the oscillatory score estimate. -/
theorem w1_variant_encounter_flow_two_tolerances {T : ℝ} {E : ℝ→Pos→Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsTimeDepFlow (CoulombCutoff.vlasovField E) Φ)
    {CE δ δx θ t r σ : ℝ} (hCE₀ : 0 ≤ CE)
    (hCE : ∀ s ∈ fixedTimeInterval T, ∀ x : Pos, ‖E s x‖ ≤ CE)
    (ht : t ≤ T) (hσ : σ ∈ Icc 0 t) (hr : 0 ≤ r) (hδθ : δx ≤ θ)
    (htol : 2*δ+2*CE*t ≤ θ)
    (z z' : Phase) (v v' e : Pos)
    (hv : ‖(Φ σ 0 z).2 - v‖ ≤ δ) (hv' : ‖(Φ σ 0 z').2-v'‖ ≤ δ)
    (hY : ‖(Φ σ 0 z).1-(Φ σ 0 z').1-r • e‖ ≤ δx*r)
    (s : ℝ) (hs : s ∈ Icc 0 t) :
    ‖(Φ s 0 z).1-(Φ s 0 z').1-(r • e+(s-σ) • (v-v'))‖ ≤ θ*(r+|s-σ|) ∧
    |(Φ s 0 z).2 0 - v 0| ≤ CE*t+δ ∧ |(Φ s 0 z').2 0 - v' 0| ≤ CE*t+δ := by
  have hsub : Icc 0 t⊆fixedTimeInterval T := Icc_subset_Icc_right ht
  have hposD (z : Phase) (u : ℝ) (hu : u∈Icc 0 t) :
      HasDerivWithinAt (fun u=>(Φ u 0 z).1) (Φ u 0 z).2 (Icc 0 t) u :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (hΦ.deriv 0 z u).hasDerivWithinAt
  have hvel (z : Phase) (u : ℝ) (hu : u∈Icc 0 t) :
      ‖(Φ u 0 z).2-(Φ σ 0 z).2‖≤CE*‖u-σ‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f':=fun u=>E u (Φ u 0 z).1) _ (fun r hr=>hCE r (hsub hr) _) (convex_Icc 0 t) hσ hu
    intro r hr
    exact (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r (hΦ.deriv 0 z r).hasDerivWithinAt
  have habs (u : ℝ) (hu : u∈Icc 0 t) : ‖u-σ‖≤t := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hu.1,hu.2,hσ.1,hσ.2]
  let y₀ := (Φ σ 0 z).1-(Φ σ 0 z').1
  -- Remove the initial contribution exactly in the mean-value step.
  have hG : ∀ u ∈ Icc 0 t, HasDerivWithinAt
      (fun u => (Φ u 0 z).1-(Φ u 0 z').1-(u-σ) • (v-v'))
      ((Φ u 0 z).2-(Φ u 0 z').2-(v-v')) (Icc 0 t) u := by
    intro u hu
    have hv₁ := hposD z u hu
    have hv₂ := hposD z' u hu
    have hv₃ : HasDerivWithinAt (fun x : ℝ => (x-σ) • (v-v')) (v-v') (Icc 0 t) u := by
      simpa using ((hasDerivWithinAt_id u (Icc 0 t)).sub_const σ).smul_const (v-v')
    exact (hv₁.sub hv₂).sub hv₃
  have hbd (u : ℝ) (hu : u ∈ Icc 0 t) :
      ‖(Φ u 0 z).2-(Φ u 0 z').2-(v-v')‖ ≤ 2*δ+2*CE*t := by
    have hv₁ := (hvel z u hu).trans
      (mul_le_mul_of_nonneg_left (habs u hu) hCE₀)
    have hv₂ := (hvel z' u hu).trans
      (mul_le_mul_of_nonneg_left (habs u hu) hCE₀)
    rw [show (Φ u 0 z).2-(Φ u 0 z').2-(v-v') =
      (((Φ u 0 z).2-(Φ σ 0 z).2)+((Φ σ 0 z).2-v))-
      (((Φ u 0 z').2-(Φ σ 0 z').2)+((Φ σ 0 z').2-v')) by abel]
    have h₁ := norm_add_le ((Φ u 0 z).2-(Φ σ 0 z).2) ((Φ σ 0 z).2-v)
    have h₂ := norm_add_le ((Φ u 0 z').2-(Φ σ 0 z').2) ((Φ σ 0 z').2-v')
    exact (norm_sub_le _ _).trans (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hG hbd (convex_Icc 0 t) hσ hs
  simp only [sub_self,zero_smul,sub_zero,Real.norm_eq_abs] at hmv
  have h : ‖(Φ s 0 z).1-(Φ s 0 z').1-(r • e+(s-σ) • (v-v'))‖ ≤
      δx*r + (2*δ+2*CE*t)*|s-σ| := by
    rw [show (Φ s 0 z).1-(Φ s 0 z').1-(r • e+(s-σ) • (v-v')) =
      ((Φ s 0 z).1-(Φ s 0 z').1-(s-σ) • (v-v')-y₀)+(y₀-r • e) by abel]
    exact (norm_add_le _ _).trans (by dsimp only [y₀]; linarith)
  refine ⟨h.trans ?_,?_⟩
  · rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hδθ hr)
      (mul_le_mul_of_nonneg_right htol (abs_nonneg _))
  have hvcoord (q : Phase) (u : Pos) (hq : ‖(Φ σ 0 q).2-u‖ ≤ δ) :
      |(Φ s 0 q).2 0 - u 0| ≤ CE*t+δ := by
    have hvtem := (hvel q s hs).trans
      (mul_le_mul_of_nonneg_left (habs s hs) hCE₀)
    have hm := norm_sub_le ((Φ s 0 q).2-(Φ σ 0 q).2) (u-(Φ σ 0 q).2)
    rw [norm_sub_rev u] at hm
    have heq : (Φ s 0 q).2-u = ((Φ s 0 q).2-(Φ σ 0 q).2)-(u-(Φ σ 0 q).2) := by abel
    have hc := PiLp.norm_apply_le ((Φ s 0 q).2-u) 0
    change |(Φ s 0 q).2 0 - u 0| ≤ ‖(Φ s 0 q).2-u‖ at hc
    exact by rw [heq] at hc; linarith
  exact ⟨hvcoord z v hv,hvcoord z' v' hv'⟩

end RieszChaos.ProofsB
