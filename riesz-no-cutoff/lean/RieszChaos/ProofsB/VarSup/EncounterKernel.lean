module

public import RieszChaos.ProofsB.VarSup.EncounterPoint
public import RieszChaos.ProofsB.VarSup.EncounterIntegral
public import RieszChaos.Setting.Linearised

/-! # A signed lower bound for the integrated physical kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

variable {α t σ r θ L E S : ℝ} {f : ℝ → Phase → ℝ}
  {Φ : ℝ → ℝ → Phase → Phase}

/-- The two field terms cost at most a constant. The velocity score in
the singular part is normalized by the frequency of the oscillation. -/
theorem varSup_encounter_field (s : ℝ) (p q : Phase)
    (hL : 0 < L) (hE : 0 ≤ E)
    (hp : ‖velocityScore f s p‖ ≤ S) (hq : ‖velocityScore f s q‖ ≤ S)
    (hF : ∀ x, ‖rieszField α f s x‖ ≤ E) :
    inner ℝ (L⁻¹ • (velocityScore f s p - velocityScore f s q))
        (rieszKernel α (p.1 - q.1)) ≤
      (symmetrisedKernel (linearisedKernel α f s) p q + 2*S*E) / L := by
  have h₁ := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hp (hF p.1) (norm_nonneg _) ((norm_nonneg _).trans hp)))
  have h₂ := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hq (hF q.1) (norm_nonneg _) ((norm_nonneg _).trans hq)))
  rw [real_inner_smul_left, ← div_eq_inv_mul, inner_sub_left]
  apply div_le_div_of_nonneg_right _ hL.le
  unfold symmetrisedKernel transposedKernel linearisedKernel linearisedForceKernel position
  rw [← neg_sub p.1 q.1, rieszKernel_neg, inner_sub_right, inner_sub_right, inner_neg_right]
  linarith

/-- A transverse encounter with a nearly constant normalized score
difference has a positive integrated kernel. The crossing need not be
centred in the time interval. -/
theorem varSup_encounter_kernel (hα : 2 < α ∧ α < 3)
    (hr : 0 < r) (ha : r ≤ σ) (hb : r ≤ t-σ)
    (hθ : 0 ≤ θ) (ht : θ ≤ 1/100000000) (hL : 0 < L) (hE : 0 ≤ E)
    (hsmall : t * (2*S*E) ≤ L * r^(1-α) / 8192)
    (e w : Pos) (he : ‖e‖ = 1) (hw : ‖w‖ = 2) (hor : inner ℝ e w = 0)
    (z z' : Phase)
    (hF : ∀ s ∈ Icc 0 t, ∀ x, ‖rieszField α f s x‖ ≤ E)
    (hS : ∀ s ∈ Icc 0 t, ∀ p, ‖velocityScore f s p‖ ≤ S)
    (hc : ContinuousOn (fun s => bKernel (pulledBackKernel α f Φ) s z z') (Icc 0 t))
    (hA : ∀ s ∈ Icc 0 t,
      ‖L⁻¹ • (velocityScore f s (Φ s 0 z) - velocityScore f s (Φ s 0 z')) - (2:ℝ) • e‖ ≤ θ)
    (hY : ∀ s ∈ Icc 0 t,
      ‖(Φ s 0 z).1 - (Φ s 0 z').1 - (r • e + (s-σ) • w)‖ ≤ θ * (r + |s-σ|)) :
    L * r^(1-α) / 8192 ≤ J_kernel (pulledBackKernel α f Φ) t z z' := by
  let B := fun s => bKernel (pulledBackKernel α f Φ) s z z'
  let F := fun s => (B s + 2*S*E) / L
  have htime : 0 ≤ t := by linarith
  have hshift : MapsTo (fun u => u+σ) (Icc (-σ) (t-σ)) (Icc 0 t) := by
    intro u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hFc : ContinuousOn F (Icc 0 t) :=
    (hc.add continuousOn_const).div_const _
  have hmain := varSup_encounter_integral hα hr ha hb hθ ht (fun u => F (u+σ))
    (hFc.comp (continuous_id'.add continuous_const).continuousOn hshift) (by
      intro u hu
      have hs := hshift hu
      have hy := hY _ hs
      change ‖(Φ (u+σ) 0 z).1 - (Φ (u+σ) 0 z').1 -
          (r • e + (u+σ-σ) • w)‖ ≤ θ * (r + |u+σ-σ|) at hy
      rw [add_sub_cancel_right] at hy
      refine (varSup_encounter_point hα hr hθ (by linarith) e w _ _ he hw hor
        (hA _ hs) hy).2.trans ?_
      exact varSup_encounter_field _ _ _ hL hE (hS _ hs _) (hS _ hs _) (hF _ hs))
  rw [intervalIntegral.integral_comp_add_right F σ, neg_add_cancel,
    sub_add_cancel] at hmain
  have hBi : IntervalIntegrable B volume 0 t :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le htime]; exact hc)
  unfold F at hmain
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hBi intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmain
  change L * r^(1-α) / 8192 ≤ ∫ s in (0:ℝ)..t, B s
  linarith [(le_div_iff₀ hL).mp hmain]

end RieszChaos.ProofsB
