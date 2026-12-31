module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.Proofs.Centring
public import RieszChaos.ProofsB.TwoLaw.ProofsMass

/-! Version for two laws of
`RieszChaos.Proofs.Centring`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.Proofs

open MeasureTheory Topology Set
open scoped InnerProduct InnerProductSpace

theorem pr_density_measurable_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (h : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((h.contDiff_two t ht).continuous.measurable).ennreal_ofReal

theorem pr_vlasov_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} (h : GPack α T f lawN lawD)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure lawD t) ↔ Integrable (fun z => lawD t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (pr_density_measurable_law h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (lawD t z)).toReal • g z) = fun z => lawD t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (h.lawD_nonneg ht z)]
  rw [e]

theorem pr_spatialDensity_nonneg_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (h : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (y : Pos) :
    0 ≤ spatialDensity f t y :=
  integral_nonneg fun v => (h.nonnegative t ht (y, v))

theorem pr_riesz_integrable_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (h : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => f t z • rieszKernel α (x - z.1)) (volume : Measure Phase) := by
  have hF : Measurable (fun z : Phase => f t z • rieszKernel α (x - z.1)) :=
    ((h.contDiff_two t ht).continuous.measurable).smul
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst))
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun y =>
      (h.classical.spatialDensity_integrable t ht y).smul_const (rieszKernel α (x - y))
  · have hfield := (h.classical.field_integrable t ht x).norm
    refine hfield.congr (Filter.Eventually.of_forall fun y => ?_)
    have hρ := pr_spatialDensity_nonneg_gen h ht y
    calc ‖spatialDensity f t y • rieszKernel α (x - y)‖
        = spatialDensity f t y * ‖rieszKernel α (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
      _ = ∫ v : Pos, ‖f t (y, v) • rieszKernel α (x - y)‖ := by
          rw [spatialDensity, ← integral_mul_const]
          congr 1
          funext v
          rw [norm_smul, Real.norm_of_nonneg (h.nonnegative t ht (y, v))]

theorem pr_field_measurable_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (h : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun x : Pos => rieszField α f t x) :=
  ((pr_field_continuous_gen h ht).comp
    (continuous_id.prodMk continuous_const : Continuous fun x : Pos => (x, (0 : Pos)))).measurable

end RieszChaos.Proofs
