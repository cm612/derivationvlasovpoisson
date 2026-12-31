module

public import RieszChaos.ProofsB.M3.KernelJets
public import RieszChaos.ProofsB.VarSup.EncounterVolume
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import RieszChaos.ProofsB.Cut.DiscardMixtureBounds
public import RieszChaos.ProofsB.Cut.SymbolVelocity

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped BigOperators ContDiff

theorem cut_mix_spatial_envelope (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ B ≥ 0, ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T,
      Integrable (spatialDensity (D.F N) t) ∧ ∀ x, ‖spatialDensity (D.F N) t x‖ ≤ B := by
  obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
  let W := fun v : Pos => A*(1+‖v‖^2)^(-(4:ℝ))
  have hW : Integrable W := s2_integrable_vel_majorant.const_mul A
  refine ⟨∫ v,W v,integral_nonneg (fun v => by dsimp [W]; positivity),?_⟩
  intro N hN t ht
  have hF := D.meas N hN t ht
  have hf0 z := (HA N t ht z).1
  have hFi : Integrable (D.F N t) := by
    refine ((pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul A).mono'
      hF.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (hf0 z)]
    exact (HA N t ht z).2
  have hs : Integrable (spatialDensity (D.F N) t) := by
    rw [Measure.volume_eq_prod] at hFi
    exact hFi.integral_prod_left
  refine ⟨hs,fun x => norm_integral_le_of_norm_le hW (ae_of_all _ fun v => ?_)⟩
  rw [Real.norm_of_nonneg (hf0 (x,v))]
  apply cut_symbol_decay_velocity (x := x) (v := v) hA
  have h := (HA N t ht (x,v)).2
  rw [Real.rpow_neg (japaneseBracket_pos _).le,Real.rpow_natCast,←div_eq_mul_inv] at h
  simpa only [mul_comm] using (le_div_iff₀ (pow_pos (japaneseBracket_pos (x,v)) 8)).mp h

private theorem cut_mix_shell_convolution_taylor {ρ : Pos → ℝ} {K : Pos → Pos} (hρ : Integrable ρ)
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

theorem cut_mix_shell_field_jets_of_spatial {α T : ℝ} {f : ℕ → ℝ → Phase → ℝ}
    {B : ℝ} (hB : 0 ≤ B)
    (hρ : ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      Integrable (spatialDensity (f N) t) ∧ ∀ x, ‖spatialDensity (f N) t x‖ ≤ B)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval T,
      ContDiff ℝ 4 (shellRieszField α χ r (f N) t) ∧
      ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m (shellRieszField α χ r (f N) t) x‖ ≤
          C * r ^ (3 - α - (m : ℝ)) := by
  obtain ⟨C, hC, hjet⟩ := mthree_kernel_jet_bounds (α := α) hχ 4
  refine ⟨B * C * 8 * varSupW, by positivity [varSupW_pos], fun N hN r hr t ht => ?_⟩
  let ρ := spatialDensity (f N) t
  let K := shellRieszKernel α χ r
  let A := fun m : ℕ => C * r ^ (-α - (m : ℝ))
  have hA (m : ℕ) : 0 ≤ A m := by positivity
  have hglob (m : ℕ) (hm : m ≤ 4) (v : Pos) : ‖iteratedFDeriv ℝ m K v‖ ≤ A m := by
    have hv := hjet r hr m hm v
    by_cases hz : ‖v‖ ≤ 2 * r
    · simpa only [ite_eq_left hz, mul_one] using hv
    · rw [ite_eq_right hz, mul_zero] at hv
      exact hv.trans (hA m)
  have hTay := cut_mix_shell_convolution_taylor (hρ N hN t ht).1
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
    exact mul_le_mul ((hρ N hN t ht).2 y) (by simpa only [heq] using hjet r hr m hm4 (x - y))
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

theorem cut_mix_shell_field_jets (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, 1 ≤ N → ∀ r : ℝ, 0 < r → ∀ t ∈ profileTimeInterval D.T,
      ContDiff ℝ 4 (shellRieszField D.α D.χ r (D.F N) t) ∧
      ∀ m : ℕ, m ≤ 3 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ m (shellRieszField D.α D.χ r (D.F N) t) x‖ ≤
          C * r ^ (3 - D.α - (m : ℝ)) := by
  obtain ⟨B,hB,H⟩ := cut_mix_spatial_envelope D hm
  exact cut_mix_shell_field_jets_of_spatial hB H D.hχ

end RieszChaos.ProofsB
