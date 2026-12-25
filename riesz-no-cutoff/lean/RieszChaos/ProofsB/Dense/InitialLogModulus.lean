module

public import RieszChaos.ProofsB.Dense.ProfileJets
public import RieszChaos.ProofsB.Dense.InitialDensityContinuity

/-! # Initial logarithmic modulus in the actual profile topology -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set

theorem dense_cb0_controls_values (u : CbSmoothProfile) (z : Phase) :
    |(u:Phase→ℝ) z|  ≤  cbSmoothSeminorm 0 u := by
  have hbd : BddAbove (range fun x : Phase => ‖iteratedFDeriv ℝ 0 (u:Phase→ℝ) x‖) := by
    obtain ⟨B,_,hB⟩ := u.2.2 0
    refine ⟨B,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hB x
  have hz : ‖iteratedFDeriv ℝ 0 (u:Phase→ℝ) z‖  ≤  cbSmoothSeminorm 0 u :=
    le_csSup hbd ⟨z,rfl⟩
  simpa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hz

private theorem dense_part_compare (u v : CbSmoothProfile) (D : ℝ)
    (h : ∀ z : Phase, (u:Phase→ℝ) z-(v:Phase→ℝ) z  ≤  D) :
    expPartition u  ≤  Real.exp D*expPartition v := by
  unfold expPartition
  rw [← integral_const_mul]
  apply integral_mono (integrable_exp_neg_japaneseBracket_add u)
    ((integrable_exp_neg_japaneseBracket_add v).const_mul _)
  intro z
  change Real.exp (-(japaneseBracket z)+(u:Phase→ℝ) z)  ≤ 
    Real.exp D*Real.exp (-(japaneseBracket z)+(v:Phase→ℝ) z)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [h z])

/-- The logarithm of the normalizing partition is order-zero Lipschitz,
and the complete initial log density is twice order-zero Lipschitz. -/
theorem dense_initial_log_modulus (u v : CbSmoothProfile) (z : Phase) :
    |Real.log (normalizedExpDensity u z)-Real.log (normalizedExpDensity v z)|  ≤ 
      2*cbSmoothSeminorm 0 (u-v) := by
  let d := cbSmoothSeminorm 0 (u-v)
  have hdiff (z : Phase) : |(u:Phase→ℝ) z-(v:Phase→ℝ) z|  ≤  d :=
    dense_cb0_controls_values (u-v) z
  have hd (u : CbSmoothProfile) : 0<expPartition u := expPartition_pos u
  have hl (u v : CbSmoothProfile) (h : ∀ z : Phase, (u:Phase→ℝ) z-(v:Phase→ℝ) z ≤ d) :
      Real.log (expPartition u)-Real.log (expPartition v)  ≤  d := by
    have H := Real.log_le_log (hd u) (dense_part_compare u v d h)
    rw [Real.log_mul (Real.exp_pos _).ne' (hd v).ne',Real.log_exp] at H
    linarith
  have hpart : |Real.log (expPartition u)-Real.log (expPartition v)|  ≤  d :=
    abs_le.mpr ⟨by linarith [hl v u (fun z=>by linarith [(abs_le.mp (hdiff z)).1])],
      hl u v (fun z=>(abs_le.mp (hdiff z)).2)⟩
  have he (u : CbSmoothProfile) : Real.log (normalizedExpDensity u z) =
      -(Real.log (expPartition u))-(japaneseBracket z)+(u:Phase→ℝ) z := by
    rw [normalizedExpDensity_apply, Real.log_mul (inv_ne_zero (hd u).ne') (Real.exp_pos _).ne',
      Real.log_inv,Real.log_exp]
    ring
  rw [he,he]
  have heq : -(Real.log (expPartition u))-japaneseBracket z+(u:Phase→ℝ) z -
      (-(Real.log (expPartition v))-japaneseBracket z+(v:Phase→ℝ) z) =
        ((u:Phase→ℝ) z-(v:Phase→ℝ) z) -
        (Real.log (expPartition u)-Real.log (expPartition v)) := by ring
  rw [heq]
  rw [sub_eq_add_neg ((u:Phase→ℝ) z-(v:Phase→ℝ) z)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith only [hdiff z,hpart]

end RieszChaos
