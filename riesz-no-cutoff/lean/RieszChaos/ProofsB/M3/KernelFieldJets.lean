module

public import RieszChaos.ProofsB.M3.KernelJets
public import RieszChaos.ProofsB.VarSup.EncounterVolume
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped Topology

private theorem mthree_convolution_taylor {ρ : Pos → ℝ} {K : Pos → Pos} (hρ : Integrable ρ)
    (hK : ContDiff ℝ 4 K) (A : ℕ → ℝ)
    (hA : ∀ m : ℕ, m ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ m K x‖ ≤ A m) :
    HasFTaylorSeriesUpToOn 4 (fun x => ∫ y, ρ y • K (x - y))
      (fun x m => ∫ y, ρ y • iteratedFDeriv ℝ m K (x - y)) univ := by
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume) isOpen_univ
    (bound := fun m y => ‖ρ y‖ * A m) ?_ ?_ ?_ ?_
  · intro x _ m hm
    exact hρ.aestronglyMeasurable.smul
      (((hK.continuous_iteratedFDeriv hm).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · refine Eventually.of_forall fun y x _ m hm => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hA m (by exact_mod_cast hm) (x - y)) (norm_nonneg _)
  · intro m _
    exact hρ.norm.mul_const (A m)
  · refine Eventually.of_forall fun y => ?_
    have hshift : ContDiff ℝ 4 (fun x => K (x - y)) :=
      hK.comp (contDiff_id.sub contDiff_const)
    have hslice : ContDiff ℝ 4 (fun x => ρ y • K (x - y)) :=
      (ρ y • ContinuousLinearMap.id ℝ Pos).contDiff.comp hshift
    refine ((hslice.ftaylorSeries).hasFTaylorSeriesUpToOn univ).congr_series ?_
    intro m hm x _
    change iteratedFDeriv ℝ m (fun z => ρ y • K (z - y)) x =
      ρ y • iteratedFDeriv ℝ m K (x - y)
    rw [iteratedFDeriv_const_smul_apply' (hshift.of_le hm).contDiffAt, iteratedFDeriv_comp_sub]

/-- The support of each differentiated shell kernel gives a volume factor of
three powers of the radius in the corresponding centring-field jet. -/
theorem mthree_field_jets_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ 4 (shellRieszField α χ r f t) ∧
      ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m (shellRieszField α χ r f t) x‖ ≤
          C * r ^ (3 - α - (m : ℝ)) := by
  obtain ⟨C, hC, hjet⟩ := mthree_kernel_jet_bounds (α := α) hχ 4
  obtain ⟨B, hB, hρ⟩ := exists_spatialDensity_bound hf.toC2
  refine ⟨B * C * 8 * varSupW, by positivity [varSupW_pos], fun r hr t ht => ?_⟩
  let ρ := spatialDensity f t
  let K := shellRieszKernel α χ r
  let A := fun m : ℕ => C * r ^ (-α - (m : ℝ))
  have hA (m : ℕ) : 0 ≤ A m := by positivity
  have hglob (m : ℕ) (hm : m ≤ 4) (v : Pos) : ‖iteratedFDeriv ℝ m K v‖ ≤ A m := by
    have hv := hjet r hr m hm v
    by_cases hz : ‖v‖ ≤ 2 * r
    · simpa only [ite_eq_left hz, mul_one] using hv
    · rw [ite_eq_right hz, mul_zero] at hv
      exact hv.trans (hA m)
  have hTay := mthree_convolution_taylor (pr_spatialDensity_integrable hf.toC2 ht)
    ((mthree_kernel_smooth (α := α) hχ hr).of_le (by simp)) A hglob
  refine ⟨contDiffOn_univ.mp hTay.contDiffOn, fun m hm x => ?_⟩
  have hm4 : m ≤ 4 := hm.trans (by decide)
  have hcoef := hTay.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hm4)
    uniqueDiffOn_univ (mem_univ x)
  rw [iteratedFDerivWithin_univ] at hcoef
  change ‖iteratedFDeriv ℝ m (fun z => ∫ y, ρ y • K (z - y)) x‖ ≤ _
  rw [← hcoef]
  let S := Metric.closedBall x (2 * r)
  have hpt (y : Pos) : ‖ρ y • iteratedFDeriv ℝ m K (x - y)‖ ≤
      (B * A m) * S.indicator (fun _ => (1 : ℝ)) y := by
    have heq : (if ‖x - y‖ ≤ 2 * r then (1 : ℝ) else 0) = S.indicator (fun _ => 1) y := by
      have hy : y ∈ S ↔ ‖x - y‖ ≤ 2 * r := by
        simp only [S, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev y x]
      by_cases hy' : y ∈ S
      · rw [ite_eq_left (hy.mp hy'), indicator_of_mem hy']
      · rw [ite_eq_right (fun h => hy' (hy.mpr h)), indicator_of_notMem hy']
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hρ t ht y) (by simpa only [heq] using hjet r hr m hm4 (x - y))
      (norm_nonneg _) hB
  have hi : Integrable (fun y => (B * A m) * S.indicator (fun _ => (1 : ℝ)) y) :=
    ((integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
      (integrableOn_const (measure_closedBall_lt_top.ne))).const_mul _
  calc
    _ ≤ ∫ y, (B * A m) * S.indicator (fun _ => (1 : ℝ)) y :=
      norm_integral_le_of_norm_le hi (ae_of_all _ hpt)
    _ = (B * A m) * volume.real S := by
      rw [integral_const_mul, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
        smul_eq_mul, mul_one]
    _ = (B * A m) * ((2 * r) ^ 3 * varSupW) := by
      rw [measureReal_def, varSup_volume_closedBall x (by positivity : 0 ≤ 2 * r),
        ENNReal.toReal_ofReal (by positivity [varSupW_pos])]
    _ = _ := by
      rw [show (3 - α - (m : ℝ)) = 3 + (-α - (m : ℝ)) by ring, Real.rpow_add hr,
        show r ^ (3 : ℝ) = r ^ (3 : ℕ) by norm_cast]
      dsimp [A]
      ring

theorem mthree_field_jets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ 4 (shellRieszField α χ r f t) ∧
      ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m (shellRieszField α χ r f t) x‖ ≤
          C * r ^ (3 - α - (m : ℝ)) := by
  obtain ⟨C, _, hC⟩ := mthree_field_jets_base hf.toBaseProfile hχ
  exact ⟨C, fun r hr _ => hC r hr⟩

end RieszChaos.ProofsB
