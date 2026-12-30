module

public import RieszChaos.ProofsB.Zero.ZovFlow
public import RieszChaos.ProofsB.Zero.ZovTV
public import RieszChaos.ProofsB.VarSup.OverlapSteps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

/-- The overlap estimate from the uniform endpoint correction and the microscopic residual
bounds on the observation interval (copy of `varSup_overlap_bound`; the self term is
controlled in mean under the product law, `hv`). -/
theorem zov_overlap_bound {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (hN : 0 < N) {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    (hm : Measurable (Function.uncurry P))
    {s t C A R B : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hp : ∀ r ∈ Icc (0:ℝ) T, IsProbabilityMeasure (productLaw F r N))
    (hv : ∀ r ∈ Icc (0:ℝ) T, Integrable (zovSelf E F (N := N) r) (productLaw F r N) ∧
      (∫ Z, |zovSelf E F (N := N) r Z| ∂productLaw F r N) ≤ B)
    (hb : ∀ r ∈ Icc (0:ℝ) T, ∀ z, |P r z| ≤ C)
    (hi : ∀ r ∈ Icc (0:ℝ) T, Integrable (P r) (productLaw F r N) ∧
      Integrable (varSupResidualAt T F S P r) (productLaw F r N))
    (ha : ∀ r ∈ Icc (0:ℝ) T, (∫ z, |P r z| ∂productLaw F r N) ≤ A)
    (hr : ∀ r ∈ Icc (0:ℝ) T, (∫ z, |varSupResidualAt T F S P r z| ∂productLaw F r N) ≤ R) :
    tvDistPaper (particleLaw S (F s) (t - s)) (productLaw F t N) ≤
      2 * Real.exp C * A + (t - s) * (Real.exp C * (R + B)) := by
  let μ := initialProductLaw (F 0) N
  let L := varSupOverlapWeight F S
  let G := varSupCorrected F S P
  have hprofile {r : ℝ} (hr : r ∈ Icc (0:ℝ) T) : r ∈ profileTimeInterval T :=
    ⟨hr.1, by linarith [hr.2]⟩
  have hend (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
      Integrable (fun z => G r z - L r z) μ ∧
      (∫ z, |G r z - L r z| ∂μ) ≤ Real.exp C * A := by
    let _ := hp r hr
    obtain ⟨hint, herror⟩ := zov_overlap_error hF hS (hprofile hr) (hb r hr) (hi r hr).1
    exact ⟨hint, herror.trans (mul_le_mul_of_nonneg_left (ha r hr) (Real.exp_pos _).le)⟩
  have hder (r : ℝ) (hren : r ∈ Ioo (0:ℝ) T) :
      Integrable (zovCorrectedDeriv T E F S P r) μ ∧
      (∫ z, |zovCorrectedDeriv T E F S P r z| ∂μ) ≤ Real.exp C * (R + B) := by
    have hrc : r ∈ Icc (0:ℝ) T := ⟨hren.1.le, hren.2.le⟩
    let _ := hp r hrc
    have hmeas : Measurable (P r) := hm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hVi, hVint⟩ := hv r hrc
    obtain ⟨hint, hbound⟩ := zov_overlap_residual hF hS (hprofile hrc)
      (hb r hrc) hmeas (hi r hrc).2 hVi
    exact ⟨hint, hbound.trans
      (mul_le_mul_of_nonneg_left (add_le_add (hr r hrc) hVint) (Real.exp_pos _).le)⟩
  have hflow := zov_overlap_flow hF hS hN hP hm hs hst ht
    (mul_nonneg (Real.exp_pos C).le (add_nonneg hR hB)) hder
  have hsi : s ∈ Icc (0:ℝ) T := ⟨hs, hst.trans ht⟩
  have hti : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst, ht⟩
  let _ := hp s hsi
  let _ := hp t hti
  have htv := zov_overlap_tv hF hS (hprofile hsi) (hprofile hti)
  have hsum := varSup_overlap_steps (L s) (L t) (G s) (G t) (hend s hsi) (hend t hti) hflow
  rw [mul_assoc 2]
  exact htv.trans hsum

end RieszChaos.ProofsB
