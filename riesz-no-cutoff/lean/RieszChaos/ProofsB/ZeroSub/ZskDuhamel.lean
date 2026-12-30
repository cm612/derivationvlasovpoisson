module

public import RieszChaos.ProofsB.VarSup.ProcessHSIntegral
public import RieszChaos.ProofsB.SchattenReduction

/-! # Hilbert–Schmidt control of the propagator comparison -/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A product of two propagators has a Hilbert–Schmidt increment if the
difference of their generators has a uniform Hilbert–Schmidt bound. -/
theorem zsk_duhamel_hs {a b M δ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    {V W G H : ℝ → E →L[ℝ] E}
    (hV : ∀ r ∈ Icc a b, HasDerivWithinAt V (V r * G r) (Icc a b) r)
    (hW : ∀ r ∈ Icc a b, HasDerivWithinAt W (-(H r * W r)) (Icc a b) r)
    (hGc : ContinuousOn G (Icc a b)) (hHc : ContinuousOn H (Icc a b))
    (hVb : ∀ r ∈ Icc a b, ‖V r‖ ≤ M) (hWb : ∀ r ∈ Icc a b, ‖W r‖ ≤ M)
    (hD : ∀ r ∈ Icc a b, ∃ h : IsHilbertSchmidt (G r - H r), hsNorm _ h ≤ δ) :
    ∃ h : IsHilbertSchmidt (V b * W b - V a * W a),
      hsNorm _ h ≤ (b - a) * (M ^ 2 * δ) := by
  let f := fun r => V r * (G r - H r) * W r
  have hVc : ContinuousOn V (Icc a b) := fun r hr => (hV r hr).continuousWithinAt
  have hWc : ContinuousOn W (Icc a b) := fun r hr => (hW r hr).continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := (hVc.mul (hGc.sub hHc)).mul hWc
  have hderiv (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivWithinAt (fun r => V r * W r) (f r) (Ioi r) r := by
    have h := ((hV r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).mul
      ((hW r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    convert h.hasDerivWithinAt using 1
    dsimp [f]
    noncomm_ring
  have heq : (∫ r in a..b, f r) = V b * W b - V a * W a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab (hVc.mul hWc) hderiv
      (hfc.intervalIntegrable_of_Icc hab)
  have htranslate (r : ℝ) (hr : r ∈ Icc 0 (b - a)) : r + a ∈ Icc a b :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc : ContinuousOn (fun r => f (r + a)) (Icc 0 (b - a)) :=
    hfc.comp (continuous_id.add continuous_const).continuousOn htranslate
  have hb (r : ℝ) (hr : r ∈ Icc 0 (b - a)) :
      ∃ h : IsHilbertSchmidt (f (r + a)), hsNorm _ h ≤ M ^ 2 * δ := by
    let u := r + a
    have hu : u ∈ Icc a b := htranslate r hr
    obtain ⟨hHS, hb⟩ := hD u hu
    obtain ⟨hL, hLb⟩ := isHilbertSchmidt_comp_bounded_left (V u) _ hHS
    obtain ⟨hR, hRb⟩ := isHilbertSchmidt_comp_bounded_right _ (W u) hL
    exact ⟨hR, (hRb hR).trans (by
      calc
        ‖W u‖ * hsNorm _ hL ≤ ‖W u‖ * (‖V u‖ * hsNorm _ hHS) :=
          mul_le_mul_of_nonneg_left (hLb hL) (norm_nonneg _)
        _ ≤ M * (M * δ) :=
          mul_le_mul (hWb u hu) (mul_le_mul (hVb u hu) hb (hsNorm_nonneg _ hHS) hM)
            (mul_nonneg (norm_nonneg _) (hsNorm_nonneg _ hHS)) hM
        _ = M ^ 2 * δ := by ring)⟩
  obtain ⟨h, hh⟩ := varSup_hs_integral (sub_nonneg.mpr hab) (by positivity) _ hc hb
  have htrans : (∫ r in (0 : ℝ)..(b - a), f (r + a)) = V b * W b - V a * W a := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel, heq]
  exact ⟨htrans ▸ h, by simpa only [← htrans] using hh⟩

#print axioms zsk_duhamel_hs

end RieszChaos.ProofsB
