module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Volume-preserving shears

Infrastructure I2, node A.I2.1 (PLAN §3). First step of the Liouville theorem (rev4 R4.2.2:
"the vector field of `eq:particles` has zero divergence, so `F_N` is constant along the flow"),
proved without differentiating the flow (the cutoff kernel is only Lipschitz): the two shears
`(x, v) ↦ (x + h v, v)` and `(x, v) ↦ (x, v + h G(x))` preserve Lebesgue measure on
`E × E` for a finite-dimensional real normed space `E` with an additive Haar measure `volume`
(Fubini and translation invariance; `E = E` in the application).

Main declarations: `xShear`, `vShear`, `measurePreserving_xShear`, `measurePreserving_vShear`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- The free-streaming shear `(x, v) ↦ (x + h v, v)` (A.I2.1). -/
def xShear (h : ℝ) (z : E × E) : E × E := (z.1 + h • z.2, z.2)

/-- The kick shear `(x, v) ↦ (x, v + h G(x))` (A.I2.1). -/
def vShear (h : ℝ) (G : E → E) (z : E × E) : E × E := (z.1, z.2 + h • G z.1)

/-- A.I2.1 (I2): free streaming preserves Lebesgue measure on `(E × E)`. -/
theorem measurePreserving_xShear (h : ℝ) : MeasurePreserving (xShear (E := E) h) volume volume := by
  have hk : MeasurePreserving (fun z : (E × E) => (z.1, z.2 + h • z.1))
      (volume : Measure (E × E)) volume := by
    refine MeasurePreserving.skew_product (g := fun v x : E => x + h • v)
      (MeasurePreserving.id _) ?_ ?_
    · fun_prop
    · exact Filter.Eventually.of_forall fun v => map_add_right_eq_self _ _
  have := (Measure.measurePreserving_swap (μ := (volume : Measure E)) (ν := (volume : Measure E))).comp
    (hk.comp (Measure.measurePreserving_swap (μ := (volume : Measure E))
      (ν := (volume : Measure E))))
  exact this

/-- A.I2.1 (I2): a kick by a measurable force field preserves Lebesgue measure on `(E × E)`. -/
theorem measurePreserving_vShear (h : ℝ) {G : E → E} (hG : Measurable G) :
    MeasurePreserving (vShear h G) (volume : Measure (E × E)) volume := by
  refine MeasurePreserving.skew_product (g := fun x v : E => v + h • G x)
    (MeasurePreserving.id _) ?_ ?_
  · exact measurable_snd.add ((hG.comp measurable_fst).const_smul h)
  · exact Filter.Eventually.of_forall fun x => map_add_right_eq_self _ _

end CoulombCutoff
