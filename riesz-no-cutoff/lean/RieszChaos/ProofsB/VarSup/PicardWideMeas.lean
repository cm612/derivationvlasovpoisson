module

public import RieszChaos.ProofsB.VarSup.PicardProductContinuity
public import RieszChaos.ProofsB.VarSup.PicardLogDistance
public import RieszChaos.ProofsB.VarSup.PicardWide

@[expose] public section

namespace RieszChaos.ProofsB

open Set

private theorem wide_iff {D : ℝ} {p : VarSupParams} :
    VarSupWide D p ↔ ∀ j i, |p j i| ≤ 4 * varSupAmplitude D j := by
  change (∀ j i, |(((4 : ℝ)⁻¹ • p) j) i| ≤ varSupAmplitude D j) ↔ _
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)⁻¹)]
  simp only [← div_eq_inv_mul, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm _ (4 : ℝ)]

theorem varSup_wide_measurableSet (D : ℝ) : MeasurableSet {p : VarSupParams | VarSupWide D p} := by
  have he : {p : VarSupParams | VarSupWide D p} =
      ⋂ j, ⋂ i : Fin (varSupEll j), {p | |p j i| ≤ 4 * varSupAmplitude D j} := by
    ext p
    simp [wide_iff]
  rw [he]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i => ?_
  have hcoord : Measurable (fun p : VarSupParams => p j i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (varSupEll j) => ℝ) i).measurable.comp
      (measurable_pi_apply j)
  exact measurableSet_le (continuous_abs.measurable.comp hcoord) measurable_const

theorem varSup_prior_wide {D : ℝ} {p : VarSupParams} (hp : VarSupBox varSupEll D p) :
    VarSupWide D p := by
  refine wide_iff.mpr fun j i => (hp j i).trans ?_
  linarith [(varSup_amplitude_pos D j).le]

theorem varSup_update_wide {D : ℝ} {p : VarSupParams} (hp : VarSupBox varSupEll D p)
    (j : ℕ) {η : ParameterSpace (varSupEll j)}
    (hη : η ∈ doubledParameterBox (2 * varSupAmplitude D j) (varSupEll j)) :
    VarSupWide D (Function.update p j η) := by
  refine wide_iff.mpr fun k i => ?_
  by_cases hk : k = j
  · subst k
    rw [Function.update_self]
    exact (hη i).trans_eq (by ring)
  · rw [Function.update_of_ne hk]
    exact wide_iff.mp (varSup_prior_wide hp) k i

set_option maxHeartbeats 100000 in
/-- Uniform log stability on the enlarged box yields joint measurability for
the profile extended by zero. -/
theorem varSup_wide_meas {D L : ℝ} (f : VarSupParams → Phase → ℝ)
    (hp : ∀ p, VarSupWide D p → ∀ z, 0 < f p z)
    (hc : ∀ p, VarSupWide D p → Continuous (f p))
    (hoff : ∀ p, ¬ VarSupWide D p → f p = 0)
    (hcomp : ∀ p q, VarSupWide D p → VarSupWide D q → ∀ P : ℝ, 0 ≤ P →
      (∀ z, |Real.log (varSupDatum L (varSupSeries p) z) -
        Real.log (varSupDatum L (varSupSeries q) z)| ≤ P) →
      ∀ z, |Real.log (f p z) - Real.log (f q z)| ≤ 2 * P) :
    Measurable (Function.uncurry f) := by
  let Ω := {p : VarSupParams // VarSupWide D p}
  obtain ⟨u, hu, hu_eval⟩ := varSup_series_uniform D
  let scale (p : Ω) : {p : VarSupParams // VarSupBox varSupEll D p} :=
    ⟨(4 : ℝ)⁻¹ • p.val, p.property⟩
  have hscale : Continuous scale := by
    have h : Continuous (fun p : Ω => (4 : ℝ)⁻¹ • p.val) :=
      continuous_subtypeVal.const_smul ((4 : ℝ)⁻¹)
    exact h.subtype_mk (fun p => p.property)
  let w (p : Ω) := (4 : ℝ) • u (scale p)
  have hw : Continuous w := (hu.comp hscale).const_smul (4 : ℝ)
  have hw_eval (p : Ω) : (w p : Phase → ℝ) = varSupSeries p.val := by
    funext z
    have he : (4 : ℝ) • (scale p).val = p.val := by
      change (4 : ℝ) • ((4 : ℝ)⁻¹ • p.val) = p.val
      rw [smul_smul]
      norm_num
    change 4 * u (scale p) z = _
    rw [hu_eval]
    calc
      _ = varSupSeries ((4 : ℝ) • (scale p).val) z :=
        congrFun (varSup_series_scale 4 (scale p).val).symm z
      _ = _ := congrArg (fun q => varSupSeries q z) he
  let g (p : Ω × Phase) := f p.1.val p.2
  have hcont : Continuous g := by
    refine varSup_joint_family_continuity w hw (fun p => f p.val)
      (fun p => hp p.val p.property) (fun p => hc p.val p.property) (C := 4) (by norm_num) ?_
    intro p q z
    have h := hcomp p.val q.val p.property q.property (2 * ‖w p - w q‖) (by positivity)
      (fun y => by rw [← hw_eval p, ← hw_eval q]; exact varSup_log_distance L (w p) (w q) y) z
    simpa only [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h
  let emb : Ω × Phase → VarSupParams × Phase := Prod.map Subtype.val id
  have hemb : MeasurableEmbedding emb :=
    (MeasurableEmbedding.subtypeVal (varSup_wide_measurableSet D)).prodMap MeasurableEmbedding.id
  have heq : Function.uncurry f = Function.extend emb g (fun _ => 0) := by
    funext p
    by_cases h : VarSupWide D p.1
    · have he : emb (⟨p.1, h⟩, p.2) = p := rfl
      conv_rhs => rw [← he, hemb.injective.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ (by
        rintro ⟨q, hq⟩
        exact h (hq ▸ q.1.property))]
      exact congrFun (hoff p.1 h) p.2
  rw [heq]
  exact hemb.measurable_extend hcont.measurable measurable_const

end RieszChaos.ProofsB
