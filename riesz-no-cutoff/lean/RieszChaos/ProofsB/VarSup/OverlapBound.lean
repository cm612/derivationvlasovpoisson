module

public import RieszChaos.ProofsB.VarSup.OverlapError
public import RieszChaos.ProofsB.VarSup.OverlapFlow
public import RieszChaos.ProofsB.VarSup.OverlapSteps
public import RieszChaos.ProofsB.VarSup.OverlapTV

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

/-- The overlap estimate from uniform endpoint correction and microscopic
residual bounds on the observation interval. -/
theorem varSup_overlap_bound {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) (hN : 0 < N)
    {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    (hm : Measurable (Function.uncurry P))
    {s t C A R B : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hp : ∀ r ∈ Icc (0:ℝ) T, IsProbabilityMeasure (productLaw f r N))
    (hv : ∀ r ∈ Icc (0:ℝ) T, Measurable (varSupSelfField (N:=N) f r) ∧
      ∀ Z : Config N, |varSupSelfField f r Z| ≤ B)
    (hb : ∀ r ∈ Icc (0:ℝ) T, ∀ z, |P r z| ≤ C)
    (hi : ∀ r ∈ Icc (0:ℝ) T, Integrable (P r) (productLaw f r N) ∧
      Integrable (varSupResidualAt T f S P r) (productLaw f r N))
    (ha : ∀ r ∈ Icc (0:ℝ) T, (∫ z, |P r z| ∂productLaw f r N) ≤ A)
    (hr : ∀ r ∈ Icc (0:ℝ) T, (∫ z, |varSupResidualAt T f S P r z| ∂productLaw f r N) ≤ R) :
    tvDistPaper (particleLaw S (f s) (t-s)) (productLaw f t N) ≤
      2 * Real.exp C * A + (t-s)*(Real.exp C * (R+B)) := by
  let μ := initialProductLaw (f 0) N
  let L := varSupOverlapWeight f S
  let F := varSupCorrected f S P
  have hprofile {r : ℝ} (hr : r ∈ Icc (0:ℝ) T) : r ∈ profileTimeInterval T :=
    ⟨hr.1, by linarith [hr.2]⟩
  have hend (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) :
      Integrable (fun z => F r z - L r z) μ ∧
      (∫ z, |F r z - L r z| ∂μ) ≤ Real.exp C * A := by
    let _ := hp r hr
    obtain ⟨hint, herror⟩ := varSup_overlap_error hf hS (hprofile hr) (hb r hr) (hi r hr).1
    exact ⟨hint, herror.trans (mul_le_mul_of_nonneg_left (ha r hr) (Real.exp_pos _).le)⟩
  have hder (r : ℝ) (hren : r ∈ Ioo (0:ℝ) T) :
      Integrable (varSupCorrectedDeriv T f S P r) μ ∧
      (∫ z, |varSupCorrectedDeriv T f S P r z| ∂μ) ≤ Real.exp C * (R+B) := by
    have hrc : r ∈ Icc (0:ℝ) T := ⟨hren.1.le, hren.2.le⟩
    let _ := hp r hrc
    have hmeas : Measurable (P r) := hm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hVm, hVb⟩ := hv r hrc
    have hVi : Integrable (varSupSelfField (N:=N) f r) (productLaw f r N) :=
      (integrable_const B).mono' hVm.aestronglyMeasurable
        (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hVb z)
    have hVint : (∫ z, |varSupSelfField (N:=N) f r z| ∂productLaw f r N) ≤ B := by
      calc
        _ ≤ ∫ _z : Config N, B ∂productLaw f r N :=
          integral_mono hVi.abs (integrable_const B) hVb
        _ = B := by rw [integral_const, probReal_univ, one_smul]
    obtain ⟨hint, hbound⟩ := varSup_overlap_residual hf hS (hprofile hrc)
      (hb r hrc) hmeas (hi r hrc).2 hVi
    exact ⟨hint, hbound.trans
      (mul_le_mul_of_nonneg_left (add_le_add (hr r hrc) hVint) (Real.exp_pos _).le)⟩
  have hflow := varSup_overlap_flow hf hS hN hP hm hs hst ht
    (mul_nonneg (Real.exp_pos C).le (add_nonneg hR hB)) hder
  have hsi : s ∈ Icc (0:ℝ) T := ⟨hs, hst.trans ht⟩
  have hti : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst, ht⟩
  let _ := hp s hsi
  let _ := hp t hti
  have htv := varSup_overlap_tv hf hS (hprofile hsi) (hprofile hti)
  have hsum := varSup_overlap_steps (L s) (L t) (F s) (F t) (hend s hsi) (hend t hti) hflow
  rw [mul_assoc 2]
  exact htv.trans hsum

end RieszChaos.ProofsB
