module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.IndBPair

/-! Version for two laws of
`RieszChaos.ProofsB.IndBPair`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma indb_spatial_lintegral_le_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hd : (Module.finrank ℝ Pos : ℝ) < 4) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ x : Pos,
      ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v)) ≤ M := by
  obtain ⟨C, hC0, hC⟩ := hbase.schwartz.bound 0 4
  have hg : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) (volume : Measure Pos) :=
    integrable_rpow_neg_one_add_norm_sq hd
  have hrp : ∀ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
    intro v
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  have hbound : ∀ x v : Pos, f t (x, v) ≤ C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
    intro x v
    have h := hC t ht (x, v)
    rw [norm_iteratedFDeriv_zero] at h
    have hJ : japaneseBracket (x, v) ^ 4 = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      unfold japaneseBracket phaseNormSq
      have hsq : Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 = 1 + (‖x‖ ^ 2 + ‖v‖ ^ 2) :=
        Real.sq_sqrt (by positivity)
      calc Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 4
          = (Real.sqrt (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2) ^ 2 := by ring
        _ = (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by rw [hsq]
    rw [hJ] at h
    have hP : 0 < (1 + ‖v‖ ^ 2) ^ 2 := by positivity
    have hle : (1 + ‖v‖ ^ 2) ^ 2 ≤ (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [sq_nonneg ‖x‖]
    have hfnn : 0 ≤ ‖f t (x, v)‖ := norm_nonneg _
    have hprod : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2 ≤ C := by
      have h2 : ‖f t (x, v)‖ * (1 + ‖v‖ ^ 2) ^ 2
          ≤ ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hle hfnn
      have h3 : ‖f t (x, v)‖ * (1 + (‖x‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 ≤ C := by
        rw [mul_comm]; exact h
      exact h2.trans h3
    rw [hrp v]
    have hfle : f t (x, v) ≤ ‖f t (x, v)‖ := Real.le_norm_self _
    have : ‖f t (x, v)‖ ≤ C * ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hP]
      linarith [hprod]
    linarith [this, mul_comm C (((1 + ‖v‖ ^ 2) ^ 2)⁻¹)]
  refine ⟨∫⁻ v : Pos, ENNReal.ofReal (C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)), ?_, fun x => ?_⟩
  · exact (hg.const_mul C).lintegral_lt_top.ne
  · exact lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hbound x v)

lemma indb_fs_measurable_gen {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPath α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
  ENNReal.measurable_ofReal.comp (hbase.schwartz.contDiff s hs).continuous.measurable

lemma indb_inner_eq_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : GPack α T f lawN lawD) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (x : Pos) :
    ∫⁻ z : Phase, ENNReal.ofReal (‖x - z.1‖ ^ (-α)) ∂(vlasovMeasure lawD s)
      = ∫⁻ x' : Pos, (∫⁻ v' : Pos, ENNReal.ofReal (lawD s (x', v'))) *
          ENNReal.ofReal (‖x - x'‖ ^ (-α)) := by
  have hfm := indb_fs_measurable_law hbase hs
  have hgm : Measurable (fun z : Phase => ENNReal.ofReal (‖x - z.1‖ ^ (-α))) :=
    ENNReal.measurable_ofReal.comp
      ((indb_kernel_norm_measurable α).comp (measurable_const.sub measurable_fst))
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hfm hgm, Measure.volume_eq_prod]
  rw [lintegral_prod _ ((hfm.mul hgm).aemeasurable)]
  refine lintegral_congr fun x' => ?_
  simp only [Pi.mul_apply]
  have hae : AEMeasurable (fun v' : Pos => ENNReal.ofReal (lawD s (x', v'))) volume :=
    (hfm.comp measurable_prodMk_left).aemeasurable
  rw [lintegral_mul_const'' _ hae]

/-- The total mass of the dominating density `lawD` is finite, uniformly in the time `s` of the profile
interval (it is not one: `lawD` is not normalised). -/
lemma indb_R_lintegral_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD) :
    ∃ M : ENNReal, M ≠ ⊤ ∧ ∀ s ∈ profileTimeInterval T,
      ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (lawD s (x', v')) ≤ M := by
  obtain ⟨C, hC, hb⟩ := gp_lawD_bound_prod hbase
  refine ⟨∫⁻ z : Phase, ENNReal.ofReal (C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ))),
    (gp_phase_majorant_integrable C).lintegral_lt_top.ne, fun s hs => ?_⟩
  calc ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (lawD s (x', v'))
      = ∫⁻ z : Phase, ENNReal.ofReal (lawD s z) ∂(volume : Measure Phase) := by
        rw [Measure.volume_eq_prod]
        exact (lintegral_prod _ ((indb_fs_measurable_law hbase hs).aemeasurable)).symm
    _ ≤ _ := lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hb s hs z.1 z.2)

end RieszChaos.ProofsB
