module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.TwoLaw.TwoLawAuxA
public import RieszChaos.ProofsB.IndDSplit
public import RieszChaos.ProofsB.TwoLaw.IndBPair

/-! Version for two laws of
`RieszChaos.ProofsB.IndDSplit`:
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

theorem indd_mu_kernel_bound_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) ∂(vlasovMeasure lawD s)
        ≤ ENNReal.ofReal C := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hd : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨M, hMne, hMx⟩ := indb_spatial_lintegral_le_law hbase hs hd
  obtain ⟨MR, hMRne, hMR⟩ := indb_R_lintegral_le_gen hbase
  have hI := indb_loc_lintegral_lt_top (α := α) hα.2
  have hM' : M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + MR ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hMne hI.ne, hMRne⟩
  refine ⟨(M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + MR).toReal, ENNReal.toReal_nonneg, fun x => ?_⟩
  rw [ENNReal.ofReal_toReal hM']
  have hkey : ∀ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) =
      ENNReal.ofReal (‖x - z.1‖ ^ (-α)) := by
    intro z
    rw [indb_kernel_norm_eq hα0]
    rfl
  simp_rw [hkey]
  rw [indb_inner_eq_gen hbase hs x]
  calc _ ≤ M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u)) +
        ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (lawD s (x', v')) :=
        indb_inner_le hα0 hMne (R := fun x' => ∫⁻ v' : Pos, ENNReal.ofReal (lawD s (x', v')))
          (fun x' => hMx x') x
    _ ≤ _ := add_le_add le_rfl (hMR s hs)

lemma indd_kernel_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => rieszKernel α (x - position z)) (vlasovMeasure lawD s) := by
  obtain ⟨C, hC0, hC⟩ := indd_mu_kernel_bound_gen hα hbase hframe hs
  have hmeasK : Measurable (fun z : Phase => rieszKernel α (x - position z)) :=
    (indd_kernel_meas α).comp (measurable_const.sub measurable_fst)
  refine (integrable_norm_iff hmeasK.aestronglyMeasurable).mp ⟨hmeasK.norm.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => norm_nonneg _)).mpr
    (lt_of_le_of_lt (hC x) ENNReal.ofReal_lt_top)

theorem indd_marginal_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    rieszField α f s x = ∫ z : Phase, rieszKernel α (x - position z) ∂(vlasovMeasure f s) := by
  have hInt := gaA_kernel_integrable_f hα hbase.toGPath hs x
  have htoReal : ∀ z : Phase, (ENNReal.ofReal (f s z)).toReal = f s z := fun z =>
    ENNReal.toReal_ofReal (hbase.nonnegative s hs z)
  have hdens : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
    indb_fs_measurable_gen hbase.toGPath hs
  have hfin : ∀ᵐ z : Phase ∂(volume : Measure Phase), ENNReal.ofReal (f s z) < ⊤ :=
    Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hwd : Integrable (fun z : Phase => f s z • rieszKernel α (x - position z))
      (volume : Measure Phase) := by
    have h1 := (integrable_withDensity_iff_integrable_smul' hdens hfin).mp hInt
    simp only [htoReal] at h1
    exact h1
  have hwd2 : Integrable (fun z : Phase => f s z • rieszKernel α (x - position z))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]
    exact hwd
  unfold rieszField
  unfold vlasovMeasure at hInt ⊢
  rw [integral_withDensity_eq_integral_toReal_smul hdens hfin]
  simp only [htoReal]
  rw [Measure.volume_eq_prod, integral_prod _ hwd2]
  congr 1
  funext a
  simp only [position, integral_smul_const]
  rfl

end RieszChaos.ProofsB
