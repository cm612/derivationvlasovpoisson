module

public import RepulsiveChaos.Infra.Convex.Proximal
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Almost-everywhere regularity of the proximal map at the unique lifted mark. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace

private theorem image_null_of_lip {d : ℕ} {P : Space d → Space d} (hP : LipschitzWith 1 P)
    {s : Set (Space d)} (hs : volume s = 0) : volume (P '' s) = 0 := by
  let a := MeasureTheory.Measure.addHaarScalarFactor (volume : Measure (Space d)) (μH[d])
  have ha : a ≠ 0 := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d
  have hv (t : Set (Space d)) : volume t = a * μH[d] t := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume d,
      Measure.euclideanHausdorffMeasure_def, smul_apply]
    rfl
  have h0 : μH[d] s = 0 := by
    rw [hv] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast ha)
  have hh := hP.hausdorffMeasure_image_le (d := (d : ℝ)) (by positivity) s
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hh
  rw [hv,hh,mul_zero]

/-- At a differentiability point the supporting slope is unique. -/
theorem supportSlopes_singleton_of_differentiableAt {d : ℕ} {φ : Space d → ℝ}
    (hφ : ConvexLip φ) {x : Space d} (hx : DifferentiableAt ℝ φ x) :
    ∃ ξ : Space d, supportSlopes φ x = {ξ} := by
  obtain ⟨ξ,hξ⟩ := (supportSlopes_compact hφ x).1
  have help (ζ : Space d) (hζ : ζ ∈ supportSlopes φ x) :
      fderiv ℝ φ x = innerSL ℝ ζ := by
    let F (y : Space d) := φ y - inner ℝ ζ y
    have hm : IsMinOn F univ x := by
      intro y _
      have h := hζ y
      rw [inner_sub_right] at h
      dsimp [F]
      linarith
    have hf : HasFDerivAt F (fderiv ℝ φ x - innerSL ℝ ζ) x :=
      hx.hasFDerivAt.sub (innerSL ℝ ζ).hasFDerivAt
    exact sub_eq_zero.mp ((hm.isLocalMin univ_mem).hasFDerivAt_eq_zero hf)
  refine ⟨ξ,?_⟩
  ext ζ
  refine ⟨fun hζ => mem_singleton_iff.mpr ?_,fun hζ => (mem_singleton_iff.mp hζ).symm ▸ hξ⟩
  have h : innerSL ℝ ζ = innerSL ℝ ξ := (help ζ hζ).symm.trans (help ξ hξ)
  have hz : innerSL ℝ (ζ-ξ) = 0 := by rw [map_sub,h,sub_self]
  have hn := congrArg norm hz
  rw [innerSL_apply_norm, norm_zero, norm_eq_zero] at hn
  exact sub_eq_zero.mp hn

/-- Bad proximal marks have null spatial images: Rademacher for the first
exception, and the zero-Jacobian image theorem for the second. -/
theorem proximal_regular_ae {d : ℕ} (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (P : Space d → Space d) (hP : LipschitzWith 1 P)
    (hprox : ∀ y, y-P y ∈ supportSlopes φ (P y) ∧
      ∀ x, y-x ∈ supportSlopes φ x → x = P y) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∃ ξ : Space d,
      supportSlopes φ x = {ξ} ∧ DifferentiableAt ℝ P (x+ξ) ∧
      LinearMap.det (fderiv ℝ P (x+ξ)).toLinearMap ≠ 0 := by
  let A := {y : Space d | ¬ DifferentiableAt ℝ P y}
  let B := {y : Space d | DifferentiableAt ℝ P y ∧ LinearMap.det (fderiv ℝ P y).toLinearMap = 0}
  have hA : volume A = 0 := ae_iff.mp (hP.ae_differentiableAt (μ := volume))
  have hAn : ∀ᵐ x ∂(volume : Measure (Space d)), x ∉ P '' A :=
    ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using image_null_of_lip hP hA)
  have hB : volume (P '' B) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume : Measure (Space d))
      (f' := fderiv ℝ P) (fun y hy => hy.1.hasFDerivAt.hasFDerivWithinAt) (fun y hy => hy.2)
  have hBn : ∀ᵐ x ∂(volume : Measure (Space d)), x ∉ P '' B :=
    ae_iff.mpr (by simpa only [not_not, setOf_mem_eq] using hB)
  filter_upwards [hφ.2.ae_differentiableAt (μ := volume),hAn,hBn] with x hx ha hb
  obtain ⟨ξ,hξ⟩ := supportSlopes_singleton_of_differentiableAt hφ hx
  have hh : (x+ξ)-x ∈ supportSlopes φ x := by rw [hξ, add_sub_cancel_left]; exact mem_singleton _
  have hxP : x = P (x+ξ) := (hprox (x+ξ)).2 x hh
  have hd : DifferentiableAt ℝ P (x+ξ) := by
    by_contra hh
    exact ha ⟨x+ξ,hh,hxP.symm⟩
  exact ⟨ξ,hξ,hd,fun hz => hb ⟨x+ξ,⟨hd,hz⟩,hxP.symm⟩⟩

end RepulsiveChaos.ConvexProof
