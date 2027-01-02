module

public import VPFPChaos.Tracking.H4.Close.Defs

/-!
# Joint measurability of parametric interval integrals

For a jointly measurable integrand `F(u, ω)`, the map `(s, ω) ↦ ∫_0^{clamp s} F(u, ω) du` is jointly
measurable, where `clamp s = max 0 (min t s)`. The clamp makes the upper limit nonnegative, so the
interval integral is an integral over `Ioc 0 (clamp s)`.

Main declarations: `trkH4d_integral_joint`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Gap 2a: parametric integrals of a jointly measurable integrand, with clamped upper limit. -/
theorem trkH4d_integral_joint {Ω : Type*} [MeasurableSpace Ω] (t : ℝ) (F : ℝ × Ω → ℝ)
    (hF : Measurable F) :
    Measurable (fun p : ℝ × Ω => ∫ u in (0 : ℝ)..max 0 (min t p.1), F (u, p.2)) := by
  set q : ℝ × Ω → ℝ := fun p => max 0 (min t p.1) with hq
  have hqm : Measurable q :=
    measurable_const.max (measurable_const.min (measurable_fst))
  let G : ℝ × Ω → ℝ → ℝ := fun x y => (Ioc 0 (q x)).indicator (fun y => F (y, x.2)) y
  have hset : MeasurableSet {z : (ℝ × Ω) × ℝ | z.2 ∈ Ioc 0 (q z.1)} := by
    have h1 : MeasurableSet {z : (ℝ × Ω) × ℝ | 0 < z.2} :=
      measurableSet_lt measurable_const measurable_snd
    have h2 : MeasurableSet {z : (ℝ × Ω) × ℝ | z.2 ≤ q z.1} :=
      measurableSet_le measurable_snd (hqm.comp measurable_fst)
    have : {z : (ℝ × Ω) × ℝ | z.2 ∈ Ioc 0 (q z.1)} =
        {z : (ℝ × Ω) × ℝ | 0 < z.2} ∩ {z : (ℝ × Ω) × ℝ | z.2 ≤ q z.1} := by
      ext z
      simp [Set.mem_Ioc, and_comm]
    rw [this]
    exact h1.inter h2
  have hfm : Measurable (fun z : (ℝ × Ω) × ℝ => F (z.2, z.1.2)) :=
    hF.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hGm : StronglyMeasurable (Function.uncurry G) := by
    have heq : Function.uncurry G =
        fun z : (ℝ × Ω) × ℝ => Set.indicator {z : (ℝ × Ω) × ℝ | z.2 ∈ Ioc 0 (q z.1)}
          (fun z : (ℝ × Ω) × ℝ => F (z.2, z.1.2)) z := by
      funext z
      simp only [Function.uncurry, G, Set.indicator_apply, Set.mem_setOf_eq]
    rw [heq]
    exact (hfm.indicator hset).stronglyMeasurable
  have hmeas := (hGm.integral_prod_right (ν := volume)).measurable
  convert hmeas using 1
  funext p
  have h0 : 0 ≤ q p := le_max_left _ _
  simp only [G]
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le h0]

end VPFPChaos.Tracking.H4.Close
