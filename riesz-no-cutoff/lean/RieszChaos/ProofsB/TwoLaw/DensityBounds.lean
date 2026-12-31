module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.DensityBounds
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential

/-! Version for two laws of
`RieszChaos.ProofsB.DensityBounds`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB

open RieszChaos

lemma densityPackage_spatialDensity_pos_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPath α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Pos) : 0 ≤ spatialDensity f t x :=
  integral_nonneg fun v => hf.nonnegative t ht (x, v)

lemma densityPackage_spatialDensity_nonneg_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPath α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (x : Pos) : 0 ≤ spatialDensity f t x :=
  densityPackage_spatialDensity_pos_gen hf ht x

lemma densityPackage_spatialDensity_decay_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPath α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := schwartz_value_bound_gen hf
  have h2 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  set I2 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) with hI2
  have hI2_nonneg : 0 ≤ I2 := integral_nonneg fun v => by positivity
  refine ⟨C * I2, mul_nonneg hC hI2_nonneg, ?_⟩
  intro t ht x
  have hsliceInt : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
    hf.classical.spatialDensity_integrable t ht x
  have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤
      (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    intro v
    have h := hbound t ht (x, v)
    have hle := one_add_phaseNormSq_rpow_neg_four_le x v
    calc ‖f t (x, v)‖
        ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-4 : ℝ) := h
      _ ≤ C * ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hC
      _ = (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hint2 : Integrable (fun v : Pos =>
      (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) :=
    h2.const_mul _
  have hmain : ‖spatialDensity f t x‖ ≤
      ∫ v : Pos, (C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) * (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) := by
    unfold spatialDensity
    calc ‖∫ v : Pos, f t (x, v)‖ ≤ ∫ v : Pos, ‖f t (x, v)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ _ := integral_mono hsliceInt.norm hint2 hpt
  rw [Real.norm_eq_abs] at hmain
  refine hmain.trans_eq ?_
  rw [integral_const_mul, ← hI2]
  ring

lemma densityPackage_spatialDensity_uniform_bound_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPath α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ M := by
  obtain ⟨C, hC, hdecay⟩ := densityPackage_spatialDensity_decay_gen hf
  refine ⟨C, hC, ?_⟩
  intro t ht x
  have hle : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by nlinarith [sq_nonneg ‖x‖]) (by norm_num)
  calc |spatialDensity f t x|
      ≤ C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := hdecay t ht x
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hle hC
    _ = C := mul_one C

lemma densityPackage_vlasovMeasure_density_measurable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (lawD t z)) :=
  ((hf.lawD_cont t ht).measurable).ennreal_ofReal

lemma densityPackage_vlasov_integral_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPack α T f lawN lawD) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure lawD t) =
      ∫ z, lawD t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (densityPackage_vlasovMeasure_density_measurable_gen hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.lawD_nonneg ht z)]

end RieszChaos.ProofsB
