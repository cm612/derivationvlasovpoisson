module

public import RieszChaos.ProofsB.MaxwellLayer.MxrH1

/-! # The Taylor remainder of the logarithm of a Vlasov profile

The remainder `log f_s - log f_0 - s V_0 log f_0` is the time integral of the difference
`V_r log f_r - V_0 log f_0`, which splits into a term with the logarithm increment and a term
with the field increment. Both have one power of time, so the integral is a jet of order two. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped Real BigOperators ContDiff InnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB.Mxw

open RieszChaos.ProofsB

/-- A jet changes only where the family changes on the time interval. -/
theorem mxr_jet_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {j : ℕ}
    {G G' : ℝ → Phase → F} (hG : MxrJet T j G)
    (heq : ∀ s ∈ profileTimeInterval T, G s = G' s) : MxrJet T j G' := by
  refine ⟨fun s hs => ?_, fun n => ?_, fun n => ?_⟩
  · rw [← heq s hs]
    exact hG.smooth s hs
  · refine (hG.cont n).congr ?_
    rintro ⟨s, z⟩ hp
    show iteratedFDeriv ℝ n (G' s) z = iteratedFDeriv ℝ n (G s) z
    rw [heq s hp.1]
  · obtain ⟨k, C, hC0, hC⟩ := hG.bound n
    refine ⟨k, C, hC0, fun s hs z => ?_⟩
    rw [← heq s hs]
    exact hC s hs z

/-- The value at time zero of a zeroth-order jet, as a family constant in time. -/
theorem mxr_jet_at_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ}
    {G : ℝ → Phase → F} (hT : 0 < T) (hG : MxrJet T 0 G) :
    MxrJet T 0 (fun (_ : ℝ) (z : Phase) => G 0 z) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  refine ⟨fun _ _ => hG.smooth 0 h0, fun n => ?_, fun n => ?_⟩
  · have hc : ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ n (G 0) p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
      have hmap : ContinuousOn (fun p : ℝ × Phase => ((0 : ℝ), p.2))
          (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
        (continuous_const.prodMk continuous_snd).continuousOn
      exact (hG.cont n).comp hmap (fun p hp => ⟨h0, mem_univ _⟩)
    exact hc
  · obtain ⟨k, C, hC0, hC⟩ := hG.bound n
    refine ⟨k, C, hC0, fun s _ z => ?_⟩
    simpa using hC 0 h0 z

/-- The field of a density difference is the difference of the fields, at each time. -/
theorem mxr_field_sub {T : ℝ} {f : ℝ → Phase → ℝ}
    (hcl : IsClassicalVlasovOnInterval 2 T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (ht0 : (0 : ℝ) ∈ profileTimeInterval T) (x : Pos) :
    rieszField 2 (fun s z => f s z - f 0 z) t x = rieszField 2 f t x - rieszField 2 f 0 x := by
  have hρ : ∀ y : Pos, spatialDensity (fun s z => f s z - f 0 z) t y =
      spatialDensity f t y - spatialDensity f 0 y := by
    intro y
    unfold spatialDensity
    rw [← integral_sub (hcl.spatialDensity_integrable t ht y)
      (hcl.spatialDensity_integrable 0 ht0 y)]
  unfold rieszField
  simp only [hρ, sub_smul]
  rw [integral_sub (hcl.field_integrable t ht x) (hcl.field_integrable 0 ht0 x)]

/-- The negated evaluation of a covector on a phase vector, as a continuous bilinear map. -/
noncomputable def mxrBneg : (Phase →L[ℝ] ℝ) →L[ℝ] Phase →L[ℝ] ℝ :=
  -((ContinuousLinearMap.apply ℝ ℝ (E' := Phase)).flip)

/-- The negated evaluation of `mxrBneg` is the negative of the covector applied to the vector. -/
theorem mxrBneg_apply (L : Phase →L[ℝ] ℝ) (w : Phase) : mxrBneg L w = -(L w) := by
  simp [mxrBneg]

/-- The pointwise identity behind the remainder: the Vlasov increment splits into the
logarithm increment and the field increment. -/
theorem mxr_rem_pointwise {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (hlf : MxrJet T 0 (fun s z => Real.log (f s z)))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    mxrBneg (fderiv ℝ (fun w => ∫ u in (0 : ℝ)..s, mxtGen f u (fun v => Real.log (f u v)) w) z)
        (vlasovField 2 f 0 z) +
      mxrBneg (fderiv ℝ (fun w => Real.log (f s w)) z)
        (ContinuousLinearMap.inr ℝ Pos Pos
          (rieszField 2 (fun s z => f s z - f 0 z) s (position z))) =
    mxtGen f s (fun w => Real.log (f s w)) z - mxtGen f 0 (fun w => Real.log (f 0 w)) z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hdiff : ∀ r ∈ profileTimeInterval T,
      DifferentiableAt ℝ (fun w => Real.log (f r w)) z := fun r hr =>
    ((hlf.smooth r hr).differentiable (by norm_num)) z
  have hfun : (fun w => ∫ u in (0 : ℝ)..s, mxtGen f u (fun v => Real.log (f u v)) w) =
      fun w => Real.log (f s w) - Real.log (f 0 w) :=
    funext fun w => (mxr_time h s hs w).symm
  have hD : fderiv ℝ (fun w => ∫ u in (0 : ℝ)..s, mxtGen f u (fun v => Real.log (f u v)) w) z =
      fderiv ℝ (fun w => Real.log (f s w)) z - fderiv ℝ (fun w => Real.log (f 0 w)) z := by
    rw [hfun]
    exact fderiv_sub (hdiff s hs) (hdiff 0 h0)
  have hP := mxr_field_sub h.classical hs h0 (position z)
  have hV : vlasovField 2 f s z = vlasovField 2 f 0 z +
      ContinuousLinearMap.inr ℝ Pos Pos (rieszField 2 (fun s z => f s z - f 0 z) s (position z)) := by
    rw [hP]
    refine Prod.ext ?_ ?_ <;> simp [vlasovField, velocity]
  have hR : mxtGen f s (fun w => Real.log (f s w)) z =
      -(fderiv ℝ (fun w => Real.log (f s w)) z (vlasovField 2 f s z)) := rfl
  have hR0 : mxtGen f 0 (fun w => Real.log (f 0 w)) z =
      -(fderiv ℝ (fun w => Real.log (f 0 w)) z (vlasovField 2 f 0 z)) := rfl
  rw [hR, hR0, mxrBneg_apply, mxrBneg_apply, hD, hV, map_add]
  simp only [sub_apply]
  ring

/-- The Taylor remainder of the logarithm is a jet of order two. -/
theorem mxr_rem (hlog : MxrLog) (hden : MxrDensity) : MxrRem := by
  intro β T ρ₀ f h
  have hT : 0 < T := h.hT
  have hlf : MxrJet T 0 (fun s z => Real.log (f s z)) := hlog h
  have hfD : MxrDecay T 0 f := hden h
  have hV : MxrJet T 0 (fun s z => vlasovField 2 f s z) := mxr_vlasov_jet hT (mxr_field hT hfD)
  have hDL : MxrJet T 0 (fun s z => fderiv ℝ (fun w => Real.log (f s w)) z) := mxr_deriv hlf
  have hA : MxrJet T 0 (fun s z =>
      mxrBneg (fderiv ℝ (fun w => Real.log (f s w)) z) (vlasovField 2 f s z)) :=
    mxr_bilin mxrBneg hT hDL hV
  have hA' : MxrJet T 0 (fun s z => mxtGen f s (fun w => Real.log (f s w)) z) :=
    mxr_jet_congr hA (fun s _ => funext fun z => by simp [mxtGen, mxrBneg_apply])
  have hΔ : MxrJet T (0 + 1) (fun s z => ∫ r in (0 : ℝ)..s,
      mxtGen f r (fun w => Real.log (f r w)) z) := mxr_int hT hA'
  have hDΔ := mxr_deriv hΔ
  have hP : MxrJet T 1 (fun s z => rieszField 2 (fun s z => f s z - f 0 z) s (position z)) :=
    mxr_field hT (mxr_density_diff hden h)
  have hQ : MxrJet T 1 (fun s z => ContinuousLinearMap.inr ℝ Pos Pos
      (rieszField 2 (fun s z => f s z - f 0 z) s (position z))) :=
    mxr_jet_clm_value hT (ContinuousLinearMap.inr ℝ Pos Pos) hP
  have hW : MxrJet T 0 (fun (_ : ℝ) (z : Phase) => vlasovField 2 f 0 z) :=
    mxr_jet_at_zero hT hV
  have hT1 := mxr_bilin mxrBneg hT hDΔ hW
  have hT2 := mxr_bilin mxrBneg hT hDL hQ
  have hH := mxr_add hT hT1 hT2
  have hI := mxr_int hT hH
  refine mxr_jet_congr hI (fun s hs => funext fun z => ?_)
  have hs0 : 0 ≤ s := hs.1
  have hsub : Icc 0 s ⊆ profileTimeInterval T := Icc_subset_Icc le_rfl hs.2
  have hint : ∫ r in (0 : ℝ)..s, (mxrBneg (fderiv ℝ (fun w => ∫ u in (0 : ℝ)..r,
        mxtGen f u (fun v => Real.log (f u v)) w) z) (vlasovField 2 f 0 z) +
      mxrBneg (fderiv ℝ (fun w => Real.log (f r w)) z)
        (ContinuousLinearMap.inr ℝ Pos Pos
          (rieszField 2 (fun s z => f s z - f 0 z) r (position z)))) =
      ∫ r in (0 : ℝ)..s, (mxtGen f r (fun w => Real.log (f r w)) z -
        mxtGen f 0 (fun w => Real.log (f 0 w)) z) :=
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le hs0] at hr
      exact mxr_rem_pointwise h hlf (hsub hr) z
  have hAint : IntervalIntegrable (fun r => mxtGen f r (fun w => Real.log (f r w)) z) volume 0 s := by
    have hG0 : ContinuousOn (fun p : ℝ × Phase => mxtGen f p.1 (fun w => Real.log (f p.1 w)) p.2)
        (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
      (mxr_cont_zero_iff (T := T) (G := fun r z => mxtGen f r (fun w => Real.log (f r w)) z)).mp
        (hA'.cont 0)
    have hmap : ContinuousOn (fun r : ℝ => ((r, z) : ℝ × Phase)) (Icc 0 s) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hc : ContinuousOn (fun r => mxtGen f r (fun w => Real.log (f r w)) z) (uIcc 0 s) := by
      rw [uIcc_of_le hs0]
      exact hG0.comp hmap (fun r hr => ⟨hsub hr, mem_univ _⟩)
    exact hc.intervalIntegrable
  rw [hint, intervalIntegral.integral_sub hAint intervalIntegrable_const,
    intervalIntegral.integral_const, ← mxr_time h s hs z]
  unfold mxtRem
  simp only [smul_eq_mul, sub_zero]

end RieszChaos.ProofsB.Mxw
