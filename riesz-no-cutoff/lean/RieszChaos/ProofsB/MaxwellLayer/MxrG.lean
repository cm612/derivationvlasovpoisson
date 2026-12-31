module

public import RieszChaos.ProofsB.MaxwellLayer.MxrA
public import RieszChaos.ProofsB.MaxwellLayer.MxtA

/-! # The time integral of the Vlasov equation for the logarithm of a profile

For a classical Vlasov solution, `∂_t log f_t(z)` equals the Vlasov generator applied to
`log f_t`, so `log f_s - log f_0` is the time integral of that generator. The time derivative
is taken in the `fderivWithin` sense on `[0, T+1] × Phase`, which gives the identity at every
time, including the endpoints. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- The joint derivative of a classical solution on the time-space domain at `(r, z)`. -/
noncomputable def mxrTimeDeriv (T : ℝ) (f : ℝ → Phase → ℝ) (r : ℝ) (z : Phase) :
    ℝ × Phase →L[ℝ] ℝ :=
  fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2) (profileTimeInterval T ×ˢ (univ : Set Phase))
    (r, z)

/-- The Vlasov generator of the logarithm equals the joint time derivative divided by `f`. -/
theorem mxr_time_generator_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcl : IsClassicalVlasovOnInterval 2 T f)
    (hpos : ∀ t ∈ profileTimeInterval T, ∀ w : Phase, 0 < f t w)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) (z : Phase) :
    mxtGen f r (fun w => Real.log (f r w)) z = mxrTimeDeriv T f r z (1, 0) / f r z := by
  set S := profileTimeInterval T ×ˢ (univ : Set Phase) with hS
  have hF : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => f p.1 p.2) S (r, z) :=
    (hcl.contDiffOn.differentiableOn (by norm_num)) (r, z) ⟨hr, mem_univ _⟩
  have hsl : HasFDerivWithinAt (fun w : Phase => f r w)
      ((mxrTimeDeriv T f r z).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) univ z := by
    have hin : HasFDerivWithinAt (fun w : Phase => ((r, w) : ℝ × Phase))
        (ContinuousLinearMap.inr ℝ ℝ Phase) univ z :=
      ((hasFDerivAt_const r z).prodMk (hasFDerivAt_id z)).hasFDerivWithinAt
    have hmap : MapsTo (fun w : Phase => ((r, w) : ℝ × Phase)) univ S :=
      fun w _ => ⟨hr, mem_univ _⟩
    exact (hF.hasFDerivWithinAt.comp z hin hmap)
  have hslA : HasFDerivAt (fun w : Phase => f r w)
      ((mxrTimeDeriv T f r z).comp (ContinuousLinearMap.inr ℝ ℝ Phase)) z :=
    hasFDerivWithinAt_univ.mp hsl
  have hne : f r z ≠ 0 := (hpos r hr z).ne'
  have hlog := hslA.log hne
  have heq : mxrTimeDeriv T f r z (1, vlasovField 2 f r z) = 0 := by
    unfold mxrTimeDeriv
    exact hcl.equation r hr z
  have hsplit : mxrTimeDeriv T f r z (1, vlasovField 2 f r z) =
      mxrTimeDeriv T f r z (1, 0) + mxrTimeDeriv T f r z (0, vlasovField 2 f r z) := by
    rw [← map_add]
    congr 1
    exact Prod.ext (by simp) (by simp)
  have h0 : mxrTimeDeriv T f r z (0, vlasovField 2 f r z) = -mxrTimeDeriv T f r z (1, 0) := by
    linarith [heq, hsplit]
  unfold mxtGen
  rw [hlog.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, smul_eq_mul]
  rw [h0]
  ring

/-- The time derivative of `t ↦ log f_t(z)` at an interior time. -/
theorem mxr_time_hasDeriv {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcl : IsClassicalVlasovOnInterval 2 T f)
    (hpos : ∀ t ∈ profileTimeInterval T, ∀ w : Phase, 0 < f t w)
    {r : ℝ} (hr : r ∈ Ioo 0 (T + 1)) (z : Phase) :
    HasDerivAt (fun t => Real.log (f t z)) (mxrTimeDeriv T f r z (1, 0) / f r z) r := by
  have hIo : r ∈ profileTimeInterval T := Ioo_subset_Icc_self hr
  have hnb : profileTimeInterval T ×ˢ (univ : Set Phase) ∈ 𝓝 (r, z) := by
    refine Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩) ?_
    exact prod_mono Ioo_subset_Icc_self subset_rfl
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (r, z) :=
    (hcl.contDiffOn.differentiableOn (by norm_num)).differentiableAt hnb
  have hFD : HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2) (mxrTimeDeriv T f r z) (r, z) := by
    unfold mxrTimeDeriv
    rw [fderivWithin_of_mem_nhds hnb]
    exact hdiff.hasFDerivAt
  have hcurve : HasDerivAt (fun t : ℝ => ((t, z) : ℝ × Phase)) ((1, 0) : ℝ × Phase) r :=
    (hasDerivAt_id' r).prodMk (hasDerivAt_const r z)
  have htime : HasDerivAt ((fun p : ℝ × Phase => f p.1 p.2) ∘ fun t : ℝ => ((t, z) : ℝ × Phase))
      (mxrTimeDeriv T f r z (1, 0)) r :=
    HasFDerivAt.comp_hasDerivAt r hFD hcurve
  exact htime.log (hpos r hIo z).ne'

/-- The Vlasov generator of the logarithm is continuous in time. -/
theorem mxr_time_continuousOn {T : ℝ} {f : ℝ → Phase → ℝ} (hT : 0 < T)
    (hcl : IsClassicalVlasovOnInterval 2 T f)
    (hpos : ∀ t ∈ profileTimeInterval T, ∀ w : Phase, 0 < f t w) (z : Phase) :
    ContinuousOn (fun r => mxrTimeDeriv T f r z (1, 0) / f r z) (profileTimeInterval T) := by
  have hmap : ContinuousOn (fun r : ℝ => ((r, z) : ℝ × Phase)) (profileTimeInterval T) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hmapS : MapsTo (fun r : ℝ => ((r, z) : ℝ × Phase)) (profileTimeInterval T)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hD : ContinuousOn (fun r : ℝ => mxrTimeDeriv T f r z) (profileTimeInterval T) := by
    have hc := (hcl.contDiffOn.continuousOn_fderivWithin
      ((uniqueDiffOn_Icc (by linarith)).prod uniqueDiffOn_univ) (by norm_num)).comp hmap hmapS
    exact hc
  have hv : ContinuousOn (fun r : ℝ => mxrTimeDeriv T f r z (1, 0)) (profileTimeInterval T) :=
    hD.clm_apply continuousOn_const
  have hF : ContinuousOn (fun r : ℝ => f r z) (profileTimeInterval T) :=
    (hcl.contDiffOn.continuousOn.comp hmap hmapS)
  exact hv.div hF (fun r hr => (hpos r hr z).ne')

/-- The logarithm of a classical Vlasov profile moves by the time integral of the Vlasov generator. -/
theorem mxr_time : MxrTime := by
  intro β T ρ₀ f h s hs z
  have hT : 0 < T := h.hT
  have hcl := h.classical
  have hpos := mxt_positive h
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T + 1 := hs.2
  have hsub : Icc 0 s ⊆ profileTimeInterval T := Icc_subset_Icc le_rfl hsT
  have hcont : ContinuousOn (fun t => Real.log (f t z)) (Icc 0 s) := by
    have hmap : ContinuousOn (fun t : ℝ => ((t, z) : ℝ × Phase)) (Icc 0 s) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hF : ContinuousOn (fun t : ℝ => f t z) (Icc 0 s) :=
      hcl.contDiffOn.continuousOn.comp hmap (fun t ht => ⟨hsub ht, mem_univ _⟩)
    exact hF.log (fun t ht => (hpos t (hsub ht) z).ne')
  have hderiv : ∀ x ∈ Ioo 0 s,
      HasDerivAt (fun t => Real.log (f t z)) (mxtGen f x (fun w => Real.log (f x w)) z) x := by
    intro x hx
    rw [mxr_time_generator_eq hcl hpos (hsub (Ioo_subset_Icc_self hx)) z]
    exact mxr_time_hasDeriv hcl hpos ⟨hx.1, lt_of_lt_of_le hx.2 hsT⟩ z
  have hint : IntervalIntegrable (fun r => mxtGen f r (fun w => Real.log (f r w)) z)
      volume 0 s := by
    have hc : ContinuousOn (fun r => mxrTimeDeriv T f r z (1, 0) / f r z) (Icc 0 s) :=
      (mxr_time_continuousOn hT hcl hpos z).mono hsub
    have hc' : ContinuousOn (fun r => mxtGen f r (fun w => Real.log (f r w)) z) (uIcc 0 s) := by
      rw [uIcc_of_le hs0]
      refine hc.congr (fun r hr => ?_)
      exact mxr_time_generator_eq hcl hpos (hsub hr) z
    exact hc'.intervalIntegrable
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0 hcont hderiv hint
  exact key.symm

end RieszChaos.ProofsB.Mxw
