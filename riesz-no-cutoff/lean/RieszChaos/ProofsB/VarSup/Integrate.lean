module

public import RieszChaos.Proofs.KernelAdjoint

/-! # Integrating a family of represented operators, including counting measure -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Function Proofs
open scoped ENNReal

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

abbrev VarSupOp (μ : Measure Phase) := Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ

private theorem action_mem {K : Phase → Phase → ℝ}
    (h : IsSchurKernel μ K ∨ IsHilbertSchmidtKernel μ K) (f : Lp ℝ 2 μ) :
    MemLp (fun x => ∫ y, K x y * f y ∂μ) 2 μ := by
  rcases h with h | h
  · obtain ⟨C,hC⟩ := h.row
    obtain ⟨D,hD⟩ := h.column
    exact op_schur_hL2 (K := fun x y => K y x) (h.measurable.comp measurable_swap) D hD C hC f
  · have ht : IsHilbertSchmidtKernel μ (fun x y => K y x) :=
      h.comp_measurePreserving Measure.measurePreserving_swap
    exact op_memLp_transpose_hs ht f

theorem varSup_integral_rep {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (A : Y → VarSupOp μ) (K : Y → Phase → Phase → ℝ)
    (ha : Integrable A ν) (hrep : ∀ᵐ s ∂ν, RepresentsIntegralOperator (K s) (A s))
    (hjoint : ∀ f g : Lp ℝ 2 μ, Integrable (fun p : Y × Phase × Phase =>
      K p.1 p.2.1 p.2.2 * f p.2.2 * g p.2.1) (ν.prod (μ.prod μ)))
    (hint : IsSchurKernel μ (fun x z => ∫ s, K s x z ∂ν) ∨
      IsHilbertSchmidtKernel μ (fun x z => ∫ s, K s x z ∂ν)) :
    RepresentsIntegralOperator (fun x z => ∫ s, K s x z ∂ν) (∫ s, A s ∂ν) := by
  intro f
  let R (x : Phase) := ∫ z, (∫ s, K s x z ∂ν) * f z ∂μ
  have hR : MemLp R 2 μ := action_mem hint f
  suffices (∫ s, A s ∂ν) f = hR.toLp R by
    rw [this]
    exact hR.coeFn_toLp
  apply ext_inner_right ℝ
  intro g
  let H (p : Y × Phase × Phase) := K p.1 p.2.1 p.2.2 * f p.2.2 * g p.2.1
  have hH : Integrable H (ν.prod (μ.prod μ)) := hjoint f g
  let L : VarSupOp μ →L[ℝ] ℝ :=
    (innerSL ℝ g).comp (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f)
  have he (B : VarSupOp μ) : L B = inner ℝ (B f) g := real_inner_comm (B f) g
  have hm (p : Phase × Phase) :
      (∫ s, H (s,p) ∂ν) = (∫ s, K s p.1 p.2 ∂ν) * f p.2 * g p.1 := by
    simp only [H, integral_mul_const]
  calc
    _ = ∫ s, L (A s) ∂ν := by rw [← he, L.integral_comp_comm ha]
    _ = ∫ s, ∫ p, H (s,p) ∂μ.prod μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [hrep,hH.prod_right_ae] with s hs hi
      rw [he]
      exact op_inner_eq_integral hs f g hi
    _ = ∫ p, ∫ s, H (s,p) ∂ν ∂μ.prod μ := integral_integral_swap hH
    _ = ∫ x, R x * g x ∂μ := by
      rw [integral_prod _ hH.integral_prod_right]
      apply integral_congr_ae
      filter_upwards with x
      simp only [hm, R, integral_mul_const]
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hR.coeFn_toLp] with x hx
      simp [hx,mul_comm]

end RieszChaos.ProofsB
