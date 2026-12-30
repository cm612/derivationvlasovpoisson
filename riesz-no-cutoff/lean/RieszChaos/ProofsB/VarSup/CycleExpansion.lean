module

public import RieszChaos.ProofsB.VarSup.Cycle

/-! # Expanding the four cycle kernels in time -/

@[expose] public section

namespace RieszChaos.ProofsB

open Function MeasureTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

/-- Integrating a jointly measurable nonnegative kernel over time gives a measurable kernel. -/
theorem varSupKernel_integral_meas (ν : Measure ℝ) [SFinite ν] (K : ℝ → X → X → ℝ≥0∞)
    (hK : Measurable (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)) :
    Measurable (fun p : X × X => ∫⁻ s, K s p.1 p.2 ∂ν) :=
  hK.lintegral_prod_left'

private theorem varSupCycle_first (μ : Measure X) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (K : ℝ → X → X → ℝ≥0∞) (hK : Measurable (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2))
    (B C D : X → X → ℝ≥0∞) (hB : Measurable (uncurry B)) (hC : Measurable (uncurry C))
    (hD : Measurable (uncurry D)) :
    varSupCycle μ (fun x y => ∫⁻ s, K s x y ∂ν) B C D =
      ∫⁻ s, varSupCycle μ (K s) B C D ∂ν := by
  let E := X × X
  let ρ := μ.prod μ
  let f (q r : E) (s : ℝ) :=
    (K s q.1 r.1 * B r.1 q.2) * (C q.2 r.2 * D r.2 q.1)
  have hf : Measurable (fun p : (E × E) × ℝ => f p.1.1 p.1.2 p.2) := by
    exact ((hK.comp (measurable_snd.prodMk
      (measurable_fst.fst.fst.prodMk measurable_fst.snd.fst))).mul
      (hB.comp (measurable_fst.snd.fst.prodMk measurable_fst.fst.snd))).mul
      ((hC.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd.snd)).mul
      (hD.comp (measurable_fst.snd.snd.prodMk measurable_fst.fst.fst)))
  have htime (q r : E) : Measurable (fun s => K s q.1 r.1) :=
    hK.comp (measurable_id.prodMk (measurable_const (a := (q.1,r.1))))
  calc
    _ = ∫⁻ q, ∫⁻ r, ∫⁻ s, f q r s ∂ν ∂ρ ∂ρ := by
      refine lintegral_congr fun q => lintegral_congr fun r => ?_
      simp only [f, mul_assoc, lintegral_mul_const _ (htime q r)]
    _ = ∫⁻ p : E × E, ∫⁻ s, f p.1 p.2 s ∂ν ∂ρ.prod ρ := by
      exact (lintegral_prod _ hf.lintegral_prod_right'.aemeasurable).symm
    _ = ∫⁻ s, ∫⁻ p : E × E, f p.1 p.2 s ∂ρ.prod ρ ∂ν :=
      lintegral_lintegral_swap hf.aemeasurable
    _ = _ := by
      refine lintegral_congr fun s => ?_
      exact lintegral_prod _ (hf.of_uncurry_right (y := s)).aemeasurable

/-- Expand each of the four time-averaged kernel factors by Tonelli. -/
theorem varSupCycle_expand (μ : Measure X) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (K : ℝ → X → X → ℝ≥0∞) (hK : Measurable (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2)) :
    let P := fun x y => ∫⁻ s, K s x y ∂ν
    varSupCycle μ P P P P = ∫⁻ s, ∫⁻ t, ∫⁻ u, ∫⁻ v,
      varSupCycle μ (K s) (K t) (K u) (K v) ∂ν ∂ν ∂ν ∂ν := by
  intro P
  have hp : Measurable (uncurry P) := varSupKernel_integral_meas ν K hK
  have hk (s : ℝ) : Measurable (uncurry (K s)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  rw [varSupCycle_first μ ν K hK P P P hp hp hp]
  refine lintegral_congr fun s => ?_
  rw [varSupCycle_rotate μ (K s) P P P (hk s) hp hp hp,
    varSupCycle_first μ ν K hK P P (K s) hp hp (hk s)]
  refine lintegral_congr fun t => ?_
  rw [varSupCycle_rotate μ (K t) P P (K s) (hk t) hp hp (hk s),
    varSupCycle_first μ ν K hK P (K s) (K t) hp (hk s) (hk t)]
  refine lintegral_congr fun u => ?_
  rw [varSupCycle_rotate μ (K u) P (K s) (K t) (hk u) hp (hk s) (hk t),
    varSupCycle_first μ ν K hK (K s) (K t) (K u) (hk s) (hk t) (hk u)]
  exact lintegral_congr fun v =>
    varSupCycle_rotate μ (K v) (K s) (K t) (K u) (hk v) (hk s) (hk t) (hk u)

end RieszChaos.ProofsB
