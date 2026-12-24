module

public import ChaosF.Level1.Proofs.ScalarBernstein
public import Mathlib.Analysis.Convex.Integral

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory CoulombCutoff

/-- A two-sided coordinate replacement envelope gives both a bounded
centered increment and a variance bound in terms of the envelope. -/
theorem signed_replace_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f D : α → ℝ) (hf : Integrable f μ)
    (hD : Measurable D) (b : ℝ) (hb : 0 ≤ b)
    (hbox : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    (hrep : ∀ x y, |f x - f y| ≤ D x + D y) :
    let d := fun z => f z - ∫ z', f z' ∂μ
    (∫ z, d z ∂μ = 0) ∧ (∀ z, |d z| ≤ 2*b) ∧
      ∫ z, (d z)^2 ∂μ ≤ 4 * ∫ z, (D z)^2 ∂μ := by
  let m := ∫ z, f z ∂μ
  let a := ∫ z, D z ∂μ
  let d := fun z => f z - m
  have hDi : Integrable D μ := Integrable.of_bound hD.aestronglyMeasurable b
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hbox z).1]; exact (hbox z).2)
  have hD2 : Integrable (fun z => (D z)^2) μ :=
    Integrable.of_bound (hD.pow_const 2).aestronglyMeasurable (b^2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hbox z).1 (hbox z).2 2)
  have hda (z : α) : |d z| ≤ D z+a := by
    have hi : Integrable (fun z' => f z-f z') μ := (integrable_const _).sub hf
    have hI : d z = ∫ z', f z-f z' ∂μ := by
      rw [integral_sub (integrable_const _) hf]
      simp [d,m]
    rw [hI]
    calc
      _ ≤ ∫ z', |f z-f z'| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z', D z + D z' ∂μ :=
        integral_mono hi.abs ((integrable_const _).add hDi) (hrep z)
      _ = _ := by rw [integral_add (integrable_const _) hDi]; simp [a]
  have ha : a ≤ b := by simpa using integral_mono hDi (integrable_const b) (fun z => (hbox z).2)
  have hd2 (z : α) : |d z| ≤ 2*b := (hda z).trans (by linarith [(hbox z).2])
  have hdi : Integrable d μ := hf.sub (integrable_const _)
  have hds : Integrable (fun z => d z ^ 2) μ :=
    Integrable.of_bound ((hdi.aestronglyMeasurable).pow 2) ((2*b)^2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd2 z) 2)
  have ha2 : a^2 ≤ ∫ z, (D z)^2 ∂μ := by
    have he : (fun z => (D z-a)^2) = fun z => D z^2 - (2*a)*D z + a^2 := by
      funext z
      ring
    have hh := integral_nonneg (μ:=μ) (fun z => sq_nonneg (D z-a))
    rw [he] at hh
    have hi := (hD2.sub (hDi.const_mul (2*a)))
    have he' := integral_add (f := fun z => D z^2 - 2*a*D z) (g := fun _ => a^2)
      hi (integrable_const (a^2))
    rw [he',integral_sub hD2 (hDi.const_mul (2*a)),integral_const_mul] at hh
    simp [Measure.real] at hh
    change 0 ≤ (∫ z, D z^2 ∂μ) - 2*a*a + a^2 at hh
    nlinarith
  have hdv (z) : d z ^ 2 ≤ 2*D z^2+2*a^2 := by
    have hds' := pow_le_pow_left₀ (abs_nonneg _) (hda z) 2
    rw [sq_abs] at hds'
    nlinarith [sq_nonneg (D z-a)]
  refine ⟨?_,hd2,?_⟩
  · change ∫ z, f z-m ∂μ = 0
    rw [integral_sub hf (integrable_const _)]
    simp [m]
  · have hv := integral_mono hds ((hD2.const_mul 2).add (integrable_const (2*a^2))) hdv
    have he' := integral_add (f := fun z => 2*D z^2) (g := fun _ => 2*a^2)
      (hD2.const_mul 2) (integrable_const (2*a^2))
    change (∫ z, d z^2 ∂μ) ≤ ∫ z, 2*D z^2+2*a^2 ∂μ at hv
    rw [he',integral_const_mul] at hv
    simp [Measure.real] at hv
    change (∫ z, d z ^ 2 ∂μ) ≤ 4 * ∫ z, (D z)^2 ∂μ
    linarith

end ChaosF.S7
