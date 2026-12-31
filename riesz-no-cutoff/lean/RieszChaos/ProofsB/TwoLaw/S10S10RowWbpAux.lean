module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.S10RowWbpAux
public import RieszChaos.ProofsB.TwoLaw.DensityBounds

/-! Version for two laws of
`RieszChaos.ProofsB.S10.S10RowWbpAux`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- The sampling laws are probability measures at the times of the profile interval. -/
lemma isProbabilityMeasure_vlasovMeasure_of_base_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    {N : ℕ} {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
  hbase.lawN_prob N s hs

lemma exists_uniform_integral_norm_rieszKernel_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫ z : Phase, ‖rieszKernel α (x - position z)‖ ∂(vlasovMeasure lawD s) ≤ C := by
  have hC2 : GPack α T f lawN lawD := hbase
  obtain ⟨Cρ, hCρ0, hdec⟩ :=
    densityPackage_spatialDensity_decay_law hC2
  have hρ0 : ∀ t ∈ profileTimeInterval T, ∀ y : Pos, 0 ≤ spatialDensity lawD t y :=
    fun t ht y => densityPackage_spatialDensity_nonneg_law hC2 ht y
  have hρdec : ∀ t ∈ profileTimeInterval T, ∀ y : Pos,
      spatialDensity lawD t y ≤ (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
    intro t ht y
    have h1 := hdec t ht y
    rw [abs_of_nonneg (hρ0 t ht y)] at h1
    have hpow := one_add_norm_sq_rpow_neg_two_le y
    calc spatialDensity lawD t y ≤ Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := h1
      _ ≤ Cρ * (4 * (1 + ‖y‖) ^ (-(4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hCρ0
      _ = (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ)) := by ring
  let w0 : Pos → ℝ := fun y => (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ))
  have hw0_nonneg : ∀ y : Pos, 0 ≤ w0 y := by
    intro y
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hw0_meas : AEStronglyMeasurable w0 volume := by
    have hmeas : Measurable (fun y : Pos => (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ))) :=
      measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)
    exact hmeas.aestronglyMeasurable
  have hw0_bound : ∀ y : Pos, w0 y ≤ (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ)) :=
    fun _ => le_rfl
  obtain ⟨J, hJ0, hJ⟩ := RieszChaos.SwarmM10.weighted_riesz_potential_le
    (α := α) (Cw := 4 * Cρ) hα.one_lt hα2 (by positivity) hw0_nonneg hw0_meas hw0_bound
  refine ⟨J, hJ0, fun s hs x => ?_⟩
  have hvol_int : Integrable (fun z : Phase =>
      lawD s z * ‖rieszKernel α (x - position z)‖) volume := by
    have h1 := (pr_riesz_integrable_law hα hC2 hs x).norm
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    change ‖lawD s z • rieszKernel α (x - z.1)‖ =
      lawD s z * ‖rieszKernel α (x - position z)‖
    rw [norm_smul, Real.norm_of_nonneg (hC2.lawD_nonneg hs z)]
    rfl
  have hEq : (∫ z : Phase, ‖rieszKernel α (x - position z)‖ ∂(vlasovMeasure lawD s))
      = ∫ y : Pos, spatialDensity lawD s y * ‖rieszKernel α (x - y)‖ := by
    rw [RieszChaos.ProofsB.densityPackage_vlasov_integral_gen hC2 hs
      (fun z : Phase => ‖rieszKernel α (x - position z)‖)]
    have hcongr : (fun z : Phase => lawD s z • ‖rieszKernel α (x - position z)‖) =
        fun z : Phase => lawD s z * ‖rieszKernel α (x - position z)‖ := by
      funext z
      rw [smul_eq_mul]
    rw [hcongr, Measure.volume_eq_prod,
      integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hvol_int)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [position]
    rw [integral_mul_const]
    rfl
  rw [hEq]
  have hsp_int : Integrable (fun y : Pos =>
      spatialDensity lawD s y * ‖rieszKernel α (x - y)‖) volume := by
    have hvol_prod : Integrable (fun q : Pos × Pos =>
        lawD s q * ‖rieszKernel α (x - position q)‖) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hvol_int
    have h := hvol_prod.integral_prod_left
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [spatialDensity, position]
    rw [integral_mul_const]
  have hLHS_int : Integrable (fun y : Pos =>
      ‖y - x‖ ^ (-α) * spatialDensity lawD s y) volume := by
    refine hsp_int.congr (Filter.Eventually.of_forall fun y => ?_)
    change spatialDensity lawD s y * ‖rieszKernel α (x - y)‖ =
      ‖y - x‖ ^ (-α) * spatialDensity lawD s y
    rw [RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) (x - y),
      norm_sub_rev]
    ring
  have hLHS_eq : (∫ y : Pos, spatialDensity lawD s y * ‖rieszKernel α (x - y)‖)
      = ∫ y : Pos, ‖y - x‖ ^ (-α) * spatialDensity lawD s y := by
    apply integral_congr_ae
    filter_upwards with y
    rw [RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) (x - y),
      norm_sub_rev]
    ring
  rw [hLHS_eq]
  have hle : (∫ y : Pos, ‖y - x‖ ^ (-α) * spatialDensity lawD s y)
      ≤ ∫ y : Pos, ‖y - x‖ ^ (-α) * w0 y := by
    refine integral_mono hLHS_int (hJ x).1 fun y => ?_
    exact mul_le_mul_of_nonneg_left (hρdec s hs y)
      (Real.rpow_nonneg (norm_nonneg _) _)
  exact le_trans hle (hJ x).2

end RieszChaos.ProofsB.S10
