module

public import ChaosF.Final.Proofs.SgfA

/-! # Part B (sgf), entropy integrals of the density ratio `r = dg/dnu` on an abstract space `X`.
`sgf_ent_gt`: `int_{r > 2} r dnu <= 6 klDiv(g | nu)`; `sgf_ent_le`: `int_{r <= 2} (r-1)^2 dnu <= 6 klDiv(g | nu)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

lemma sgf_ent_gt {ν g : Measure X} [IsFiniteMeasure g] [IsFiniteMeasure ν] (hgν : g ≪ ν)
    {D : ℝ≥0∞} (hKL : klDiv g ν ≤ D) :
    ∫⁻ z in {z | 2 < (g.rnDeriv ν z).toReal}, ENNReal.ofReal (g.rnDeriv ν z).toReal ∂ν ≤ 6 * D := by
  rw [klDiv_eq_lintegral_klFun_of_ac hgν] at hKL
  have hS : MeasurableSet {z | 2 < (g.rnDeriv ν z).toReal} :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv g ν).ennreal_toReal
  calc ∫⁻ z in {z | 2 < (g.rnDeriv ν z).toReal}, ENNReal.ofReal (g.rnDeriv ν z).toReal ∂ν
      ≤ ∫⁻ z in {z | 2 < (g.rnDeriv ν z).toReal}, 6 * ENNReal.ofReal (klFun (g.rnDeriv ν z).toReal) ∂ν := by
        refine setLIntegral_mono' hS (fun z hz => ?_)
        have h2 : (2 : ℝ) < (g.rnDeriv ν z).toReal := hz
        rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (sgf_klFun_ge h2.le)
    _ ≤ ∫⁻ z, 6 * ENNReal.ofReal (klFun (g.rnDeriv ν z).toReal) ∂ν := setLIntegral_le_lintegral _ _
    _ = 6 * ∫⁻ z, ENNReal.ofReal (klFun (g.rnDeriv ν z).toReal) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top
    _ ≤ 6 * D := by gcongr

lemma sgf_ent_le {ν g : Measure X} [IsFiniteMeasure g] [IsFiniteMeasure ν] (hgν : g ≪ ν)
    {D : ℝ≥0∞} (hKL : klDiv g ν ≤ D) :
    ∫⁻ z in {z | (g.rnDeriv ν z).toReal ≤ 2}, ENNReal.ofReal (((g.rnDeriv ν z).toReal - 1) ^ 2) ∂ν
      ≤ 6 * D := by
  rw [klDiv_eq_lintegral_klFun_of_ac hgν] at hKL
  have hS : MeasurableSet {z | (g.rnDeriv ν z).toReal ≤ 2} :=
    measurableSet_le (Measure.measurable_rnDeriv g ν).ennreal_toReal measurable_const
  calc ∫⁻ z in {z | (g.rnDeriv ν z).toReal ≤ 2}, ENNReal.ofReal (((g.rnDeriv ν z).toReal - 1) ^ 2) ∂ν
      ≤ ∫⁻ z in {z | (g.rnDeriv ν z).toReal ≤ 2}, 6 * ENNReal.ofReal (klFun (g.rnDeriv ν z).toReal) ∂ν := by
        refine setLIntegral_mono' hS (fun z hz => ?_)
        have h2 : (g.rnDeriv ν z).toReal ≤ 2 := hz
        have h0 : 0 ≤ (g.rnDeriv ν z).toReal := ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (sgf_sq_le_klFun h0 h2)
    _ ≤ ∫⁻ z, 6 * ENNReal.ofReal (klFun (g.rnDeriv ν z).toReal) ∂ν := setLIntegral_le_lintegral _ _
    _ = 6 * ∫⁻ z, ENNReal.ofReal (klFun (g.rnDeriv ν z).toReal) ∂ν :=
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top
    _ ≤ 6 * D := by gcongr

end ChaosF.Proofs
