module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Tactic.Linarith

/-! # The second derivative at an upper contact -/

@[expose] public section

namespace ChaosF.Proofs

open Filter Set
open scoped Topology

/-- The derivative of a local derivative is nonpositive at a local maximum. -/
theorem out_affine_max {f f' : ℝ → ℝ} {x a : ℝ} (hl : IsLocalMax f x)
    (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (h2 : HasDerivAt f' a x) :
    a ≤ 0 := by
  by_contra! ha
  have hdx : HasDerivAt f (f' x) x := mem_of_mem_nhds hd
  have hz : f' x = 0 := hl.hasDerivAt_eq_zero hdx
  have hap : 0 < deriv f' x := by rwa [h2.deriv]
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hap hz
  have hmax : ∀ᶠ t in 𝓝 x, f t ≤ f x := hl
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff_ball.mp (hmax.and (hd.and hsign))
  let b := x + δ / 2
  have hxb : x < b := by dsimp [b]; linarith
  have hb (t : ℝ) (ht : t ∈ Icc x b) : t ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    dsimp [b] at ht
    linarith [ht.2]
  have hc : ContinuousOn f (Icc x b) := fun t ht =>
    (hnear t (hb t ht)).2.1.continuousAt.continuousWithinAt
  obtain ⟨c, hcI, hslope⟩ :=
    exists_hasDerivAt_eq_slope f f' hxb hc (fun t ht =>
      (hnear t (hb t ⟨ht.1.le, ht.2.le⟩)).2.1)
  have hcsign := (hnear c (hb c ⟨hcI.1.le, hcI.2.le⟩)).2.2
  rw [sign_pos (sub_pos.mpr hcI.1)] at hcsign
  have hcp : 0 < f' c := sign_eq_one_iff.mp hcsign
  have hfb : f b ≤ f x := (hnear b (hb b ⟨hxb.le, le_rfl⟩)).1
  apply hcp.not_ge
  rw [hslope]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfb) (sub_nonneg.mpr hxb.le)

/-- The same bound applies to a branch touching the locally maximal envelope from below. -/
lemma out_affine_contact {F f f' : ℝ → ℝ} {x a : ℝ} (hl : IsLocalMax F x) (he : f x = F x)
    (hle : ∀ᶠ t in 𝓝 x, f t ≤ F t) (hd : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t)
    (h2 : HasDerivAt f' a x) : a ≤ 0 := by
  have hmax : ∀ᶠ t in 𝓝 x, F t ≤ F x := hl
  have hf : IsLocalMax f x := by
    filter_upwards [hle, hmax] with t ht hFt
    exact ht.trans (he.symm ▸ hFt)
  exact out_affine_max hf hd h2

end ChaosF.Proofs
