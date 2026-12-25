module

public import RieszChaos.ProofsB.IndDResid
public import RieszChaos.ProofsB.IndBPair

@[expose] public section

/-!
# The Riesz field as the sum of its sharp inner and outer parts (`IndDSplit`)

For `μ = vlasovMeasure f s` (positive density, bounded spatial marginal, `∫ dμ = 1`):
* `∫ ‖K(x - z)‖ dμ(z) ≤ C` uniformly in `x` (`indd_mu_kernel_bound`, from `indb_inner_le`);
* `rieszField α f s x = ∫ K(x - pos z) dμ(z)` (`indd_marginal`);
* `rieszField α f s x = Ein x + Eout x` with `Ein x = ∫ ind_Kin b (x - pos z) dμ`, and `Eout`
  likewise (`indd_field_split`);
* `‖rieszField α f s x‖ ≤ C` uniformly in `x` (`indd_field_bound`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The Riesz kernel is measurable. -/
lemma indd_kernel_meas (α : ℝ) : Measurable (rieszKernel α) := by
  unfold rieszKernel
  refine Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const ?_
  exact ((measurable_norm.pow_const _).smul measurable_id)

/-- Uniform `L¹(μ)` bound of `|K(x - ·)|` under the one-particle law. -/
theorem indd_mu_kernel_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) ∂(vlasovMeasure f s)
        ≤ ENNReal.ofReal C := by
  have hα0 : 0 < α := by linarith [hα.1]
  have hd : (Module.finrank ℝ Pos : ℝ) < 4 := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨M, hMne, hMx⟩ := indb_spatial_lintegral_le hbase hs hd
  have hI := indb_loc_lintegral_lt_top (α := α) hα.2
  have hM' : M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hMne hI.ne, ENNReal.one_ne_top⟩
  refine ⟨(M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
      (fun u : Pos => ‖u‖ ^ (-α)) u)) + 1).toReal, ENNReal.toReal_nonneg, fun x => ?_⟩
  rw [ENNReal.ofReal_toReal hM']
  have hkey : ∀ z : Phase, ENNReal.ofReal (‖rieszKernel α (x - position z)‖) =
      ENNReal.ofReal (‖x - z.1‖ ^ (-α)) := by
    intro z
    rw [indb_kernel_norm_eq hα0]
    rfl
  simp_rw [hkey]
  rw [indb_inner_eq hbase hs x]
  calc _ ≤ M * (∫⁻ u : Pos, ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator
          (fun u : Pos => ‖u‖ ^ (-α)) u)) +
        ∫⁻ x' : Pos, ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')) :=
        indb_inner_le hα0 hMne (R := fun x' => ∫⁻ v' : Pos, ENNReal.ofReal (f s (x', v')))
          (fun x' => hMx x') x
    _ = _ := by rw [indb_R_lintegral_eq_one hbase hframe hs]

/-- The kernel `K(x - pos ·)` is integrable under `vlasovMeasure f s`. -/
lemma indd_kernel_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => rieszKernel α (x - position z)) (vlasovMeasure f s) := by
  obtain ⟨C, hC0, hC⟩ := indd_mu_kernel_bound hα hbase hframe hs
  have hmeasK : Measurable (fun z : Phase => rieszKernel α (x - position z)) :=
    (indd_kernel_meas α).comp (measurable_const.sub measurable_fst)
  refine (integrable_norm_iff hmeasK.aestronglyMeasurable).mp ⟨hmeasK.norm.aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => norm_nonneg _)).mpr
    (lt_of_le_of_lt (hC x) ENNReal.ofReal_lt_top)

/-- The Riesz field as the integral of the kernel against the one-particle law. -/
theorem indd_marginal {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    rieszField α f s x = ∫ z : Phase, rieszKernel α (x - position z) ∂(vlasovMeasure f s) := by
  have hInt := indd_kernel_integrable hα hbase hframe hs x
  have htoReal : ∀ z : Phase, (ENNReal.ofReal (f s z)).toReal = f s z := fun z =>
    ENNReal.toReal_ofReal (le_of_lt (hbase.positive s hs z))
  have hdens : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) := indb_fs_measurable hbase hs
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

/-- Measurability of the sharp inner cut. -/
lemma indd_Kin_meas (α b : ℝ) : Measurable (ind_Kin α b) := by
  unfold ind_Kin
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (indd_kernel_meas α) measurable_const

/-- The inner cut is dominated by the kernel. -/
lemma indd_Kin_norm_le (α b : ℝ) (v : Pos) : ‖ind_Kin α b v‖ ≤ ‖rieszKernel α v‖ := by
  unfold ind_Kin
  split_ifs <;> simp

/-- **Field splitting.** `E_s = Ein + Eout` with the sharp cuts at radius `b`. -/
theorem indd_field_split {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (b : ℝ) (x : Pos) :
    rieszField α f s x =
      (∫ w : Phase, ind_Kin α b (x - position w) ∂(vlasovMeasure f s)) +
        ∫ w : Phase, ind_Kout α b (x - position w) ∂(vlasovMeasure f s) := by
  have hK := indd_kernel_integrable hα hbase hframe hs x
  have hmeasIn : Measurable (fun w : Phase => ind_Kin α b (x - position w)) :=
    (indd_Kin_meas α b).comp (measurable_const.sub measurable_fst)
  have hIn : Integrable (fun w : Phase => ind_Kin α b (x - position w)) (vlasovMeasure f s) :=
    Integrable.mono' hK.norm hmeasIn.aestronglyMeasurable
      (Eventually.of_forall fun w => indd_Kin_norm_le α b _)
  have hOut : Integrable (fun w : Phase => ind_Kout α b (x - position w)) (vlasovMeasure f s) := by
    have hfun : (fun w : Phase => ind_Kout α b (x - position w)) =
        fun w : Phase => rieszKernel α (x - position w) - ind_Kin α b (x - position w) := rfl
    rw [hfun]
    exact hK.sub hIn
  rw [indd_marginal hα hbase hframe hs x, ← integral_add hIn hOut]
  congr 1
  funext w
  unfold ind_Kout
  abel

/-- Uniform bound of the Riesz field. -/
theorem indd_field_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pos, ‖rieszField α f s x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := indd_mu_kernel_bound hα hbase hframe hs
  refine ⟨C, hC0, fun x => ?_⟩
  have hmeasK : Measurable (fun z : Phase => rieszKernel α (x - position z)) :=
    (indd_kernel_meas α).comp (measurable_const.sub measurable_fst)
  rw [indd_marginal hα hbase hframe hs x]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    hmeasK.norm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC0 (hC x)

end RieszChaos.ProofsB
