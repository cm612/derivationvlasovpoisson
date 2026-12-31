module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # Pair marginals of product measures (helper for the pair second moment) -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- For distinct indices `r ≠ s`, the pair `(Z r, Z s)` of a product configuration is distributed
as `μ ⊗ μ`. -/
lemma mxk_pair_mp {μ : Measure Phase} [IsProbabilityMeasure μ] {m : ℕ} {r s : Fin (m + 1)}
    (hrs : r ≠ s) :
    MeasurePreserving (fun Z : Config (m + 1) => (Z r, Z s))
      (Measure.pi fun _ : Fin (m + 1) => μ) (μ.prod μ) := by
  let α : Fin (m + 1) → Type := fun _ => Phase
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  have hψ : MeasurePreserving (Prod.map id (fun p : Fin m → Phase => p s'))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) (μ.prod μ) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval (fun _ : Fin m => μ) s')
  have hcomp : (fun Z : Config (m + 1) => (Z r, Z s)) =
      (Prod.map id (fun p : Fin m → Phase => p s')) ∘ e := by
    funext Z
    simp [e, Fin.removeNth_apply, hs']
  rw [hcomp]
  exact hψ.comp hmp

/-- The integral of `h(Z r, Z s)` under the product law equals the integral of `h` under `μ ⊗ μ`. -/
lemma mxk_pair_integral {μ : Measure Phase} [IsProbabilityMeasure μ] {m : ℕ} {r s : Fin (m + 1)}
    (hrs : r ≠ s) {h : Phase × Phase → ℝ} (hh : AEStronglyMeasurable h (μ.prod μ)) :
    ∫ Z : Config (m + 1), h (Z r, Z s) ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      ∫ p : Phase × Phase, h p ∂(μ.prod μ) := by
  have hmp := mxk_pair_mp (μ := μ) hrs
  calc ∫ Z : Config (m + 1), h (Z r, Z s) ∂(Measure.pi fun _ : Fin (m + 1) => μ)
      = ∫ p : Phase × Phase, h p ∂(Measure.map (fun Z : Config (m + 1) => (Z r, Z s))
          (Measure.pi fun _ : Fin (m + 1) => μ)) := by
        rw [integral_map (hmp.measurable.aemeasurable) ?_]
        rw [hmp.map_eq]
        exact hh
    _ = ∫ p : Phase × Phase, h p ∂(μ.prod μ) := by rw [hmp.map_eq]

/-- Integrability of a product of two functions with square integrable squares, on any measure. -/
lemma mxk_mul_int_gen {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : Integrable (fun x => f x ^ 2) ν) (hg : Integrable (fun x => g x ^ 2) ν)
    (hfm : AEStronglyMeasurable f ν) (hgm : AEStronglyMeasurable g ν) :
    Integrable (fun x => f x * g x) ν := by
  refine Integrable.mono' ((hf.add hg).const_mul (1 / 2)) (hfm.mul hgm) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  have h := two_mul_le_add_sq |f x| |g x|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

end RieszChaos.ProofsB.Mxw
