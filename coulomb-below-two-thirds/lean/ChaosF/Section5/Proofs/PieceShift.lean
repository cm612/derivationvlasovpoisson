module
public import ChaosF.Section3.Proofs.VisitOne
public import ChaosF.Section3.Proofs.VisitCountsDisc
public import ChaosF.Section5.Proofs.PieceCentring

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter
open scoped ENNReal
open ChaosF.S3

/-- Co-moving shift: moving the scaled launch mark by at most 2 ell changes
the position by at most 5 r (rather than O(ell), which would be too large)
and the velocity by at most 3 ell. -/
theorem piece_shift_bound {E : Env} {pad C c : ℝ} (hE : E.Good pad C c)
    {t τ h v r ell : ℝ} (ht : t ∈ paddedWindow E.T pad)
    (hwin : ∀ u ∈ Icc 0 τ,t+u ∈ paddedWindow E.T pad)
    (hτ : 0 ≤ τ) (hsm : max 1 C*τ ≤ 1/21)
    (hh : 0 ≤ h) (hhv : h ≤ v) (hvτ : v ≤ τ) (he : 0 ≤ ell) (hvr : v*ell ≤ r)
    (z e : Phase) (hEshift : ‖e‖ ≤ 2*ell) (u : ℝ) (hu : u ∈ Icc 0 v) :
    let z' := z+(h • e.1,e.2)
    ‖(ref E.φ t u z').1-(ref E.φ t u z).1‖ ≤ 5*r ∧
      ‖(ref E.φ t u z').2-(ref E.φ t u z).2‖ ≤ 3*ell := by
  let z' : Phase := z+(h • e.1,e.2)
  have hmax : 1 ≤ max 1 C := le_max_left _ _
  have hmax0 : 0 ≤ max 1 C := by positivity
  have hτ1 : τ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hmax hτ]
  have hh1 : h ≤ 1 := hhv.trans (hvτ.trans hτ1)
  have huτ : u ≤ τ := hu.2.trans hvτ
  have hsmu : max 1 C*(u-0) ≤ 1/21 := by
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left huτ hmax0).trans hsm
  have he1 := (norm_fst_le e).trans hEshift
  have he2 := (norm_snd_le e).trans hEshift
  have hpos0 : ‖(ref E.φ t 0 z').1-(ref E.φ t 0 z).1‖ ≤ 2*h*ell := by
    rw [vc_ref_zero E.T pad E.f E.φ hE.flow t ht z',vc_ref_zero E.T pad E.f E.φ hE.flow t ht z]
    unfold z'
    simp only [Prod.fst_add, add_sub_cancel_left, norm_smul,Real.norm_of_nonneg hh]
    nlinarith [mul_le_mul_of_nonneg_left he1 hh]
  have hvel0 : ‖(ref E.φ t 0 z').2-(ref E.φ t 0 z).2‖ ≤ 2*ell := by
    rw [vc_ref_zero E.T pad E.f E.φ hE.flow t ht z',vc_ref_zero E.T pad E.f E.φ hE.flow t ht z]
    unfold z'
    simpa only [Prod.snd_add, add_sub_cancel_left] using he2
  have hm : max (2*h*ell) (2*ell) = 2*ell := max_eq_right (by nlinarith [mul_le_mul_of_nonneg_right hh1 he])
  obtain ⟨hp,hv⟩ := vp_compare_char E.T pad C c E.f hE.data E.φ hE.flow t ht z' z 0 u
    (2*h*ell) (2*ell) (by positivity) (by positivity) hu.1 hsmu
    (fun w hw=>hwin w ⟨hw.1,hw.2.trans huτ⟩) hpos0 hvel0
  rw [hm,sub_zero] at hp hv
  change ‖(ref E.φ t u z').1-(ref E.φ t u z).1‖ ≤ 5*r ∧
    ‖(ref E.φ t u z').2-(ref E.φ t u z).2‖ ≤ 3*ell
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hhv he
    have h2 := mul_le_mul_of_nonneg_right hu.2 he
    nlinarith
  · have hh' : max 1 C*u ≤ 1/21 := by simpa using hsmu
    have hh'' := mul_le_mul_of_nonneg_right hh' he
    nlinarith

end ChaosF.Proofs
