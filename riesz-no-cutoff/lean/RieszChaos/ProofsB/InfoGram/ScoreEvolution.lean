module

public import RieszChaos.Setting.Linearised

/-! # Identification of the pulled-back score with the propagator -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set

/-- A pulled-back score satisfying the differentiated Vlasov equation
in (L^2(f_0)) is the linearised evolution of its initial centred bump.
The differential equation is the exact input to verify for the
parameterised nonlinear profile. -/
theorem infoGram_score_evolution {μ : Measure Phase} {a b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Icc a b) K T U)
    (hT : ContinuousOn T (Icc a b)) (hab : a ≤ b)
    (w : ℝ → Lp ℝ 2 μ) (hw : ContinuousOn w (Icc a b))
    (hder : ∀ r ∈ Ico a b, HasDerivWithinAt w (-(T r) (w r)) (Ici r) r) :
    ∀ t ∈ Icc a b, w t = U t a (w a) := by
  let x := w a
  let u (r : ℝ) := x-∫ s in a..r, T s (U s a x)
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hu (r : ℝ) (hr : r ∈ Icc a b) : u r = U r a x :=
    (hU.integral_eq a ha r hr x).symm
  have huc : ContinuousOn u (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hU.integrable a ha b hb x) Set.left_mem_uIcc
    rw [Set.uIcc_of_le hab] at hprim
    exact continuousOn_const.sub hprim
  have hcomp : ContinuousOn (fun r => T r (U r a x)) (Icc a b) :=
    hT.clm_apply (huc.congr fun r hr => (hu r hr).symm)
  let d (r : ℝ) := w r-u r
  let d' (r : ℝ) := -(T r) (d r)
  have hd : ∀ r ∈ Ico a b, HasDerivWithinAt d (d' r) (Ici r) r := by
    intro r hr
    have hr' := Ico_subset_Icc_self hr
    let _ : Fact (r ∈ Icc a b) := ⟨hr'⟩
    have hdu : HasDerivWithinAt u (-(T r) (U r a x)) (Ici r) r := by
      apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (Icc_mem_nhdsGE_of_mem hr)
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        (hU.integrable a ha r hr' x)
        (hcomp.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r)
        (hcomp.continuousWithinAt hr')).const_sub x
    have H := (hder r hr).sub hdu
    have he : d' r = -(T r) (w r) - (-(T r) (U r a x)) := by
      unfold d' d
      rw [hu r hr',map_sub,neg_sub]
      abel
    rwa [he]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hT
  have hbd (r : ℝ) (hr : r ∈ Ico a b) : ‖d' r‖ ≤ B*‖d r‖ := by
    change ‖-(T r (d r))‖ ≤ _
    rw [norm_neg]
    exact ((T r).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB r (Ico_subset_Icc_self hr)) (norm_nonneg _))
  have hz : d a = 0 := by simp [d,u,x]
  intro t ht
  have H := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := d) (f' := d') (K := B) (hw.sub huc) hd hz hbd t ht
  exact (sub_eq_zero.mp H).trans (hu t ht)

end RieszChaos
