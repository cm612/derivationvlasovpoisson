module

public import RepulsiveChaos.Likelihood.Outer.RawGradient

/-! Differentiation of centering for a bounded kernel under a fixed law. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

abbrev VelDual := Pos →L[ℝ] ℝ

/-- Differentiating the fresh-mark projection under a probability integral.
The uniform derivative bound is only a dominating bound; it is not used for
the sharper row estimates. -/
theorem outer_centerKernel_velocity {μ : Measure Phase} [IsProbabilityMeasure μ]
    (P : Phase → Phase → ℝ) (D : Phase → Phase → VelDual)
    (hP : Measurable (Function.uncurry P)) (hD : Measurable (Function.uncurry D))
    {M B : ℝ} (hM : ∀ z z', ‖P z z'‖ ≤ M) (hB : ∀ z z', ‖D z z'‖ ≤ B)
    (hderiv : ∀ z z', HasFDerivAt (fun v : Pos => P (z.1,v) z') (D z z') z.2)
    (z z' : Phase) :
    HasFDerivAt (fun v : Pos => centreKernel μ P (z.1,v) z')
      (D z z' - ∫ a, D z a ∂μ) z.2 := by
  have hPi (w : Pos) : Integrable (P (z.1,w)) μ :=
    Integrable.of_bound (hP.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (ae_of_all _ fun a => hM _ _)
  have hDmeas : AEStronglyMeasurable (D z) μ :=
    (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hproj : HasFDerivAt (fun w : Pos => ∫ a, P (z.1,w) a ∂μ)
      (∫ a, D z a ∂μ) z.2 := by
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) (bound:=fun _ => B)
      (F':=fun w a => D (z.1,w) a) univ_mem
    · exact Eventually.of_forall fun w => (hPi w).aestronglyMeasurable
    · exact hPi _
    · exact hDmeas
    · exact ae_of_all _ fun a w _ => hB _ _
    · exact integrable_const _
    · exact ae_of_all _ fun a w _ => hderiv (z.1,w) a
  unfold centreKernel
  exact (((hderiv z z').sub hproj).sub_const _).add_const _

/-- Centering preserves the raw derivative's measurability and mean-zero
property; both absolute rows are at most twice the raw ones (summed).
The scalar estimate on derivatives can be turned into a gradient estimate
using the linear isometry between the velocity space and its dual. -/
theorem outer_centerKernel_derivative_rows {μ : Measure Phase} [IsProbabilityMeasure μ]
    (P : Phase → Phase → ℝ) (D : Phase → Phase → VelDual)
    (hP : Measurable (Function.uncurry P)) (hD : Measurable (Function.uncurry D))
    {M B L : ℝ} (hM : ∀ z z', ‖P z z'‖ ≤ M) (hB : ∀ z z', ‖D z z'‖ ≤ B)
    (hderiv : ∀ z z', HasFDerivAt (fun v : Pos => P (z.1,v) z') (D z z') z.2)
    (hrow : ∀ z, (∫ a, ‖D z a‖ ∂μ) ≤ L)
    (hcol : ∀ z, (∫ a, ‖D a z‖ ∂μ) ≤ L) :
    let g := fun z z' => gradient (fun v : Pos => centreKernel μ P (z.1,v) z') z.2
    Measurable (Function.uncurry g) ∧ (∀ z z', ‖g z z'‖ ≤ 2*B) ∧
      (∀ z, Integrable (g z) μ ∧ (∫ a, g z a ∂μ) = 0 ∧
        Integrable (fun a => ‖g a z‖) μ ∧
        (∫ a, ‖g z a‖ ∂μ) + (∫ a, ‖g a z‖ ∂μ) ≤ 4*L) := by
  let T := (InnerProductSpace.toDual ℝ Pos).symm
  let Dmean : Phase → VelDual := fun z => ∫ a, D z a ∂μ
  let E : Phase → Phase → VelDual := fun z z' => D z z' - Dmean z
  let g : Phase → Phase → Pos := fun z z' => gradient (fun v : Pos => centreKernel μ P (z.1,v) z') z.2
  change Measurable (Function.uncurry g) ∧ (∀ z z', ‖g z z'‖ ≤ 2*B) ∧
      (∀ z, Integrable (g z) μ ∧ (∫ a, g z a ∂μ) = 0 ∧
        Integrable (fun a => ‖g a z‖) μ ∧
        (∫ a, ‖g z a‖ ∂μ) + (∫ a, ‖g a z‖ ∂μ) ≤ 4*L)
  have hE (z z' : Phase) : g z z' = T (E z z') := by
    unfold g gradient
    rw [(outer_centerKernel_velocity P D hP hD hM hB hderiv z z').fderiv]
  have hnorm (z z' : Phase) : ‖g z z'‖ = ‖E z z'‖ := by rw [hE]; exact T.norm_map _
  have hDm : Measurable Dmean := hD.stronglyMeasurable.integral_prod_right.measurable
  have hgm : Measurable (Function.uncurry g) := by
    have h := hD.sub (hDm.comp measurable_fst)
    convert T.continuous.measurable.comp h using 1
    funext p; exact hE p.1 p.2
  have hBi : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  have hDi (z : Phase) : Integrable (D z) μ :=
    Integrable.of_bound (hD.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all _ fun a => hB _ _)
  have hDci (z : Phase) : Integrable (fun a => D a z) μ :=
    Integrable.of_bound (hD.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (ae_of_all _ fun a => hB _ _)
  have hmeanB (z : Phase) : ‖Dmean z‖ ≤ B :=
    by simpa [Dmean] using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun a => hB z a))
  have hmeanL (z : Phase) : ‖Dmean z‖ ≤ L :=
    (norm_integral_le_integral_norm _).trans (hrow z)
  have hgb (z z' : Phase) : ‖g z z'‖ ≤ 2*B := by
    rw [hnorm]
    exact (norm_sub_le _ _).trans (by linarith [hB z z',hmeanB z])
  have hgi (z : Phase) : Integrable (g z) μ :=
    Integrable.of_bound (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (2*B)
      (ae_of_all _ fun a => hgb _ _)
  have hgci (z : Phase) : Integrable (fun a => g a z) μ :=
    Integrable.of_bound (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable (2*B)
      (ae_of_all _ fun a => hgb _ _)
  have hmeanI : Integrable Dmean μ :=
    Integrable.of_bound hDm.aestronglyMeasurable B (ae_of_all _ hmeanB)
  refine ⟨hgm,hgb,fun z => ⟨hgi z,?_,(hgci z).norm,?_⟩⟩
  · have he : Integrable (E z) μ := (hDi z).sub (integrable_const _)
    simp_rw [hE]
    change (∫ a, T.toContinuousLinearEquiv.toContinuousLinearMap (E z a) ∂μ) = 0
    rw [T.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm he]
    have hzero : (∫ a, E z a ∂μ) = 0 := by
      unfold E Dmean
      rw [integral_sub (hDi z) (integrable_const _),integral_const]
      simp
    rw [hzero,map_zero]
  · have hr : (∫ a, ‖g z a‖ ∂μ) ≤ 2*L := by
      calc _ ≤ ∫ a, ‖D z a‖+‖Dmean z‖ ∂μ :=
          integral_mono (hgi z).norm ((hDi z).norm.add (integrable_const _))
            (fun a => by rw [hnorm]; exact norm_sub_le _ _)
        _ ≤ _ := by
          rw [integral_add (hDi z).norm (integrable_const _),integral_const]
          simp
          linarith [hrow z,hmeanL z]
    have hc : (∫ a, ‖g a z‖ ∂μ) ≤ 2*L := by
      calc _ ≤ ∫ a, ‖D a z‖+‖Dmean a‖ ∂μ :=
          integral_mono (hgci z).norm ((hDci z).norm.add hmeanI.norm)
            (fun a => by rw [hnorm]; exact norm_sub_le _ _)
        _ = (∫ a, ‖D a z‖ ∂μ)+(∫ a, ‖Dmean a‖ ∂μ) := integral_add (hDci z).norm hmeanI.norm
        _ ≤ _ := by
          have hmi : (∫ a, ‖Dmean a‖ ∂μ) ≤ L := by
            simpa using integral_mono hmeanI.norm (integrable_const L) hmeanL
          linarith [hcol z]
    linarith

end RepulsiveChaos
