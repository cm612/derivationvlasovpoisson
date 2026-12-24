module

public import RieszChaos.Proofs.RegKernelPhys
public import RieszChaos.Proofs.KernelP1
public import RieszChaos.Proofs.RegKernelCLM
public import RieszChaos.Proofs.RegKernelJet2
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.SchurOperator

/-!
# The smooth regularised kernel family (JOB 3)

`rk_smoothFamily`: the pulled-back regularised kernel `(t,z,z') ↦ T^R_t(Φ_{t,0}z, Φ_{t,0}z')`
is a `SmoothKernelFamily` on `[0,T+1]` with respect to the initial Vlasov measure `f_0 dz`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- Uniform bound on the regularised field derivative (mass one of the density). -/
theorem rk_field_fderiv_unif {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos, ‖rkFieldDeriv α χ R f t x‖ ≤ D := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  refine ⟨D, hD0, fun t ht x => ?_⟩
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    pr_spatialDensity_integrable hbase.toC2 ht
  have hρ0 : ∀ y, 0 ≤ spatialDensity f t y := fun y => pr_spatialDensity_nonneg hbase.toC2 ht y
  unfold rkFieldDeriv
  have hint := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel α χ R) (x - y))
    (g := fun y => D * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD (x - y)) (hρ0 y))
  rw [integral_const_mul, pr_spatialDensity_integral hbase.toC2 ht, mul_one] at hint
  exact hint

/-- Uniform bound on the regularised field: `‖E^R_t(x)‖ ≤ R^{-α}`. -/
theorem rk_field_bound_unif {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ‖regularisedRieszField α χ R f t x‖ ≤ R ^ (-α) :=
  pr_kernel_field_bound hbase.toC2 ht (G := regularisedKernel α χ R) (M := R ^ (-α))
    (fun y => pr_regKernel_bound hα hχ hR y) x

/-- Separate centring transported along a Vlasov frame. -/
theorem rk_centred_transport {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (L : Phase → Phase → ℝ) (hL : IsSeparatelyCentredKernel (vlasovMeasure f t) L) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (fun z z' => L (Φ t 0 z) (Φ t 0 z')) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    Set.mem_Icc.2 ⟨le_rfl, (Set.mem_Icc.1 ht).1.trans (Set.mem_Icc.1 ht).2⟩
  have hid := hframe.characteristics.identity
  have hcomp := hframe.characteristics.composition
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hcomp 0 h0 t ht 0 h0 z, hid 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hcomp t ht 0 h0 t ht w, hid t ht w]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  have emb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse (hframe.pushes_measure t ht).measurable
      (by rw [hrange]; exact MeasurableSet.univ)
      (hframe.pushes_measure_backward t ht).measurable hleft
  have hpm := hframe.pushes_measure t ht
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z', L (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure f 0) = 0
    have e : ∫ x, L (Φ t 0 z) (Φ t 0 x) ∂(vlasovMeasure f 0) =
        ∫ y, L (Φ t 0 z) y ∂(vlasovMeasure f t) :=
      hpm.integral_comp emb (fun w => L (Φ t 0 z) w)
    rw [e]
    exact hL.1 (Φ t 0 z)
  · show ∫ z, L (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure f 0) = 0
    have e : ∫ x, L (Φ t 0 x) (Φ t 0 z') ∂(vlasovMeasure f 0) =
        ∫ y, L y (Φ t 0 z') ∂(vlasovMeasure f t) :=
      hpm.integral_comp emb (fun w => L w (Φ t 0 z'))
    rw [e]
    exact hL.2 (Φ t 0 z')

/-- The `C^n` regularity of the time slices of a base profile. -/
theorem rk_slice_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (n : ℕ) : ContDiff ℝ n (f t) :=
  (hbase.schwartz.contDiff t ht).of_le (by exact_mod_cast le_top)

/-- The frame pair derivative `(a,b) ↦ (DΦ_{t,0}(a_x) a, DΦ_{t,0}(b_x) b)`. -/
noncomputable def rkFlowPair (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (q : Phase × Phase) :
    (Phase × Phase) →L[ℝ] (Phase × Phase) :=
  ((fderiv ℝ (fun w : Phase => Φ r 0 w) q.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)).prod
    ((fderiv ℝ (fun w : Phase => Φ r 0 w) q.2).comp (ContinuousLinearMap.snd ℝ Phase Phase))

theorem rk_flowPair_hasFDerivAt {Φ : ℝ → ℝ → Phase → Phase} {r : ℝ}
    (hC1 : ContDiff ℝ 1 (fun w : Phase => Φ r 0 w)) (q : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => (Φ r 0 q.1, Φ r 0 q.2)) (rkFlowPair Φ r q) q := by
  have h1 : HasFDerivAt (fun w : Phase => Φ r 0 w) (fderiv ℝ (fun w : Phase => Φ r 0 w) q.1)
      q.1 := ((hC1.differentiable (by norm_num)) q.1).hasFDerivAt
  have h2 : HasFDerivAt (fun w : Phase => Φ r 0 w) (fderiv ℝ (fun w : Phase => Φ r 0 w) q.2)
      q.2 := ((hC1.differentiable (by norm_num)) q.2).hasFDerivAt
  exact (h1.comp q hasFDerivAt_fst).prodMk (h2.comp q hasFDerivAt_snd)

/-- Chain rule for the pulled-back regularised kernel in the phase pair. -/
theorem rk_family_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (hframe : IsVlasovFrame α T f Φ) {r : ℝ}
    (hr : r ∈ profileTimeInterval T) (q : Phase × Phase) :
    HasFDerivAt (fun q : Phase × Phase => regularisedPulledBackKernel α χ R f Φ r q.1 q.2)
      ((rkDg α χ R f r (Φ r 0 q.1, Φ r 0 q.2)).comp (rkFlowPair Φ r q)) q := by
  have hC1 : ContDiff ℝ 1 (fun w : Phase => Φ r 0 w) := rk_flow_contDiff hframe hr
  have hC2 : ContDiff ℝ 2 (f r) := rk_slice_contDiff hbase hr 2
  have hpos : ∀ w, 0 < f r w := fun w => hbase.positive r hr w
  have hP := rk_rkPhys_hasFDerivAt hα hbase hχ hR hr hC2 hpos (Φ r 0 q.1, Φ r 0 q.2)
  exact hP.comp q (rk_flowPair_hasFDerivAt hC1 q)

/-- Joint continuity of the pair term `G^R` on `[0,T+1] × Phase × Phase`. -/
theorem rk_rkG_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkG α χ R f P.1 P.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hdiff1 : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1 - P.2.2.1) := by fun_prop
  have hdiff1' : Continuous (fun P : ℝ × (Phase × Phase) => P.2.1.1) := by fun_prop
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have h1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedKernel α χ R
      (P.2.1.1 - P.2.2.1)) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (hK.continuous.comp hdiff1).continuousOn
  have h2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => regularisedRieszField α χ R f P.1
      P.2.1.1) (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Pos => regularisedRieszField α χ R f p.1 p.2)
      (rb_regField_continuousOn hα hbase hχ hR) (continuous_fst.prodMk hdiff1').continuousOn hmap2
  exact h1.sub h2

/-- Joint continuity of the physical kernel `g_t(a,b)` on `[0,T+1] × Phase × Phase`. -/
theorem rk_rkPhys_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkPhys α χ R f P.1 P.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => velocityScore f P.1 P.2.1)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => velocityScore f p.1 p.2)
      (pr_score_continuousOn hbase.toC2) hcont1 hmap1
  exact hψ.inner (rk_rkG_continuousOn hα hbase hχ hR)

/-- Operator-norm bound applied to a vector. -/
theorem rk_apply_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} {C : ℝ} (hL : ‖L‖ ≤ C) (w : E) :
    ‖L w‖ ≤ C * ‖w‖ :=
  (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Joint continuity of the second phase derivative of a base profile. -/
theorem rk_D2_joint_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  obtain ⟨C, hC0, hC⟩ := hbase.schwartz.bound 3 0
  have hCb : ∀ t ∈ profileTimeInterval T, ∀ w : Phase, ‖iteratedFDeriv ℝ 3 (f t) w‖ ≤ C :=
    fun t ht w => by simpa using hC t ht w
  exact rk_second_jet_continuousOn hbase.classical.contDiffOn
    (fun t ht => rk_slice_contDiff hbase ht 3) hC0 hCb (uniqueDiffOn_Icc (by linarith [hbase.hT]))

/-- Joint continuity of the phase derivative of the base profile. -/
theorem rk_D_joint_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (f p.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
  rk_slice_fderiv_gen_continuousOn (F := fun p : ℝ × Phase => f p.1 p.2)
    (uniqueDiffOn_Icc (by linarith [hbase.hT])) hbase.classical.contDiffOn

/-- Joint continuity, as a family of operators, of the physical phase derivative `rkDg`. -/
theorem rk_rkDg_clm_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkDg α χ R f P.1 P.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
  rk_clm_continuousOn_of_apply _ (fun v =>
    rk_rkDg_continuousOn hα hbase hχ hR (rk_D_joint_continuousOn hbase)
      (rk_D2_joint_continuousOn hbase) v)

/-- Joint continuity of the frame pair derivative `rkFlowPair`. -/
theorem rk_flowPair_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => rkFlowPair Φ P.1 P.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hcont2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  refine rk_clm_continuousOn_of_apply _ (fun v => ?_)
  have g1 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun w : Phase => Φ P.1 0 w) P.2.1 v.1)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ((rk_flow_fderiv_continuousOn hbase hframe).comp
      (g := fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ p.1 0 w) p.2) hcont1 hmap1).clm_apply
      continuousOn_const
  have g2 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun w : Phase => Φ P.1 0 w) P.2.2 v.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ((rk_flow_fderiv_continuousOn hbase hframe).comp
      (g := fun p : ℝ × Phase => fderiv ℝ (fun w : Phase => Φ p.1 0 w) p.2) hcont2 hmap2).clm_apply
      continuousOn_const
  exact (g1.prodMk g2).congr (fun P _ => rfl)

/-- The map `P ↦ (t, (Φ_{t,0} z, Φ_{t,0} z'))` on `[0,T+1] × Phase × Phase`. -/
theorem rk_pairMap_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2)))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hcont2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hΦ1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => Φ P.1 0 P.2.1)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
      hframe.characteristics.contDiffOn.continuousOn hcont1 hmap1
  have hΦ2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => Φ P.1 0 P.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
      hframe.characteristics.contDiffOn.continuousOn hcont2 hmap2
  exact continuousOn_fst.prodMk (hΦ1.prodMk hΦ2)

/-- Joint continuity of the pulled-back regularised kernel. -/
theorem rk_family_cont {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × (Phase × Phase) => regularisedPulledBackKernel α χ R f Φ p.1 p.2.1 p.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
  ContinuousOn.comp (g := fun p : ℝ × (Phase × Phase) => rkPhys α χ R f p.1 p.2)
    (f := fun P : ℝ × (Phase × Phase) => (P.1, (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2)))
    (rk_rkPhys_continuousOn hα hbase hχ hR) (rk_pairMap_continuousOn hframe)
    (fun P hP => ⟨hP.1, mem_univ _⟩)

/-- Joint continuity of the derivative of the pulled-back regularised kernel in the phase pair. -/
theorem rk_family_dcont {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => regularisedPulledBackKernel α χ R f Φ P.1 q.1 q.2) P.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hD1 : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      rkDg α χ R f P.1 (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2))
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × (Phase × Phase) => rkDg α χ R f p.1 p.2)
      (f := fun P : ℝ × (Phase × Phase) => (P.1, (Φ P.1 0 P.2.1, Φ P.1 0 P.2.2)))
      (rk_rkDg_clm_continuousOn hα hbase hχ hR) (rk_pairMap_continuousOn hframe)
      (fun P hP => ⟨hP.1, mem_univ _⟩)
  have hH := ContinuousOn.clm_comp hD1 (rk_flowPair_continuousOn hbase hframe)
  exact hH.congr (fun P hP => (rk_family_hasFDerivAt hα hbase hχ hR hframe hP.1 P.2).fderiv)

/-- Smoothness in the phase pair of the pulled-back regularised kernel. -/
theorem rk_family_diff {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {r : ℝ}
    (hr : r ∈ profileTimeInterval T) :
    ContDiff ℝ 1 (fun q : Phase × Phase => regularisedPulledBackKernel α χ R f Φ r q.1 q.2) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun q => (rk_family_hasFDerivAt hα hbase hχ hR hframe hr q).differentiableAt, ?_⟩
  have hc : Continuous (fun q : Phase × Phase => ((r, q) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn (fun q : Phase × Phase => fderiv ℝ
      (fun q' : Phase × Phase => regularisedPulledBackKernel α χ R f Φ r q'.1 q'.2) q)
      (univ : Set (Phase × Phase)) :=
    ContinuousOn.comp (g := fun P : ℝ × (Phase × Phase) => fderiv ℝ
      (fun q' : Phase × Phase => regularisedPulledBackKernel α χ R f Φ P.1 q'.1 q'.2) P.2)
      (f := fun q : Phase × Phase => ((r, q) : ℝ × (Phase × Phase)))
      (rk_family_dcont hα hbase hframe hχ hR) hc.continuousOn
      (fun q _ => ⟨hr, mem_univ _⟩)
  exact continuousOn_univ.mp hcomp

/-- Separate centring of the pulled-back regularised kernel. -/
theorem rk_family_centred {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {r : ℝ}
    (hr : r ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (regularisedPulledBackKernel α χ R f Φ r) :=
  rk_centred_transport hframe hr (regularisedLinearisedKernel α χ R f r)
    (regularisedLinearisedKernel_separatelyCentred_proof hbase hα hχ hR hr)

/-- Pointwise bound of the pair term `G^R_t`. -/
theorem rk_rkG_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (p : Phase × Phase) :
    ‖rkG α χ R f t p‖ ≤ 2 * R ^ (-α) := by
  unfold rkG
  have h := (norm_sub_le _ _).trans (add_le_add (pr_regKernel_bound hα hχ hR (p.1.1 - p.2.1))
    (rk_field_bound_unif hα hbase hχ hR ht p.1.1))
  linarith

/-- Uniform bound on the phase derivative of the physical kernel. -/
theorem rk_rkDg_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ p : Phase × Phase,
      ‖rkDg α χ R f t p‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hbase.score_boundedLipschitz.lipschitz
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  obtain ⟨D1, hD10, hD1⟩ := rk_field_fderiv_unif hα hbase hχ hR
  have hRα : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
  have hCg0 : 0 ≤ (2 * Lψ) * (2 * R ^ (-α)) + B * (2 * D + D1) := by
    have h1 : 0 ≤ (2 * Lψ) * (2 * R ^ (-α)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ B * (2 * D + D1) := mul_nonneg hB0 (by linarith)
    linarith
  refine ⟨(2 * Lψ) * (2 * R ^ (-α)) + B * (2 * D + D1), hCg0, fun t ht p => ?_⟩
  have hC2 : ContDiff ℝ 2 (f t) := rk_slice_contDiff hbase ht 2
  have hpos : ∀ w, 0 < f t w := fun w => hbase.positive t ht w
  have hsc : ∀ z, ‖rkScoreDeriv f t z‖ ≤ 2 * Lψ := fun z => by
    have h := rk_velocityScore_fderiv_bound (g := fun w => velocityScore f t w) (L := Lψ)
      (fun z z' => hLψ t ht z z') hLψ0 z
    rwa [(rk_velocityScore_hasFDerivAt hC2 hpos z).fderiv] at h
  have hGn := rk_rkG_norm_le hα hbase hχ hR ht p
  refine ContinuousLinearMap.opNorm_le_bound _ hCg0 (fun v => ?_)
  have hv11 : ‖v.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
  have hv21 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hsd : ‖rkScoreDeriv f t p.1 v.1‖ ≤ (2 * Lψ) * ‖v‖ :=
    (rk_apply_le (hsc p.1) v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (by linarith))
  have hDG : ‖rkDG α χ R f t p v‖ ≤ (2 * D + D1) * ‖v‖ := by
    rw [rk_rkDG_apply]
    have hnorm : ‖v.1.1 - v.2.1‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by linarith)
    have h1 : ‖fderiv ℝ (regularisedKernel α χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ ≤
        D * (2 * ‖v‖) :=
      (rk_apply_le (hD _) _).trans (mul_le_mul_of_nonneg_left hnorm hD0)
    have h2 : ‖rkFieldDeriv α χ R f t p.1.1 v.1.1‖ ≤ D1 * ‖v‖ :=
      (rk_apply_le (hD1 t ht _) _).trans (mul_le_mul_of_nonneg_left hv11 hD10)
    calc _ ≤ ‖fderiv ℝ (regularisedKernel α χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ +
          ‖rkFieldDeriv α χ R f t p.1.1 v.1.1‖ := norm_sub_le _ _
      _ ≤ D * (2 * ‖v‖) + D1 * ‖v‖ := add_le_add h1 h2
      _ = (2 * D + D1) * ‖v‖ := by ring
  calc ‖rkDg α χ R f t p v‖
      = ‖⟪rkScoreDeriv f t p.1 v.1, rkG α χ R f t p⟫_ℝ +
          ⟪velocityScore f t p.1, rkDG α χ R f t p v⟫_ℝ‖ := by rw [rk_rkDg_apply]
    _ ≤ ‖⟪rkScoreDeriv f t p.1 v.1, rkG α χ R f t p⟫_ℝ‖ +
          ‖⟪velocityScore f t p.1, rkDG α χ R f t p v⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ((2 * Lψ) * ‖v‖) * (2 * R ^ (-α)) + B * ((2 * D + D1) * ‖v‖) :=
        add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul hsd hGn (norm_nonneg _)
            (mul_nonneg (by linarith) (norm_nonneg _))))
          ((norm_inner_le_norm _ _).trans (mul_le_mul (hB t ht p.1) hDG (norm_nonneg _) hB0))
    _ = ((2 * Lψ) * (2 * R ^ (-α)) + B * (2 * D + D1)) * ‖v‖ := by ring

/-- Uniform bound on the frame pair derivative. -/
theorem rk_rkFlowPair_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ q : Phase × Phase,
      ‖rkFlowPair Φ t q‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := rk_flow_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun t ht q => ContinuousLinearMap.opNorm_le_bound _ hM0 (fun v => ?_)⟩
  have h1 : ‖fderiv ℝ (fun w : Phase => Φ t 0 w) q.1 v.1‖ ≤ M * ‖v‖ :=
    (rk_apply_le (hM t ht q.1) v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) hM0)
  have h2 : ‖fderiv ℝ (fun w : Phase => Φ t 0 w) q.2 v.2‖ ≤ M * ‖v‖ :=
    (rk_apply_le (hM t ht q.2) v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) hM0)
  show ‖(fderiv ℝ (fun w : Phase => Φ t 0 w) q.1 v.1,
    fderiv ℝ (fun w : Phase => Φ t 0 w) q.2 v.2)‖ ≤ M * ‖v‖
  rw [Prod.norm_def]
  exact max_le h1 h2

/-- **The smooth regularised kernel family.** -/
theorem rk_smoothFamily {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    SmoothKernelFamily (vlasovMeasure f 0) (profileTimeInterval T)
      (regularisedPulledBackKernel α χ R f Φ) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨M, hM0, hM⟩ := rb_regPulled_bound hα hbase hχ hR Φ
  obtain ⟨Cg, hCg0, hCg⟩ := rk_rkDg_norm_le hα hbase hχ hR
  obtain ⟨Mf, hMf0, hMf⟩ := rk_rkFlowPair_norm_le hbase hframe
  refine
    { cont := rk_family_cont hα hbase hframe hχ hR
      bdd := ⟨M, hM0, fun r hr z z' => hM r hr z z'⟩
      diff := fun r hr => rk_family_diff hα hbase hframe hχ hR hr
      dcont := rk_family_dcont hα hbase hframe hχ hR
      dbdd := ⟨Cg * Mf, mul_nonneg hCg0 hMf0, fun r hr p => ?_⟩
      centred := fun r hr => rk_family_centred hα hbase hframe hχ hR hr }
  rw [(rk_family_hasFDerivAt hα hbase hχ hR hframe hr p).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hCg r hr _) (hMf r hr p) (norm_nonneg _) hCg0)

end RieszChaos.Proofs

end
