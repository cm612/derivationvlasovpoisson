module
public import RieszChaos.ProofsB.SoftUniform.T5bFlowCompare
public import RieszChaos.Soft.ExactCoulombDefs
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Pack the raw soft Vlasov frame fields as the frozen exact classical frame
predicate `IsSoftVlasovFrameOn`. -/
lemma sun_isSoftVlasovFrameOn_of_fields {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : SoftVlasovFrameFields T0 f Φ) :
    IsSoftVlasovFrameOn T0 f Φ where
  identity := h.identity
  composition := h.composition
  contDiffOn := h.contDiffOn
  contDiffOn_backward := h.contDiffOn_backward
  deriv := h.deriv
  pushes_measure := h.pushes_measure
  pushes_measure_backward := h.pushes_measure_backward

/-- Forget the frozen exact classical frame predicate to raw frame fields. -/
lemma sun_softVlasovFrameFields_of_isSoftVlasovFrameOn {T0 : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (h : IsSoftVlasovFrameOn T0 f Φ) : SoftVlasovFrameFields T0 f Φ where
  identity := h.identity
  composition := h.composition
  contDiffOn := h.contDiffOn
  contDiffOn_backward := h.contDiffOn_backward
  deriv := h.deriv
  pushes_measure := h.pushes_measure
  pushes_measure_backward := h.pushes_measure_backward

/-- Flow comparison against the frozen exact classical frame
`IsSoftVlasovFrameOn`. -/
theorem sun_flow_dist_classical (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ},
        SoftSetup σ T0 χ B f fd →
        ∀ (Φd : ℕ → ℝ → ℝ → Phase → Phase) (Φ : ℝ → ℝ → Phase → Phase),
          (∀ N : ℕ, 1 ≤ N →
            sun_KernelSoftVlasovFrameOn
              (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φd N)) →
          IsSoftVlasovFrameOn T0 f Φ →
          ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
            dist (Φd N t 0 z) (Φ t 0 z) ≤
              C * softCutoffScale σ N := by
  obtain ⟨C, hC0, hC⟩ := sun_flow_dist_regularisedFrame σ T0 χ B hσ0 hT0 hχ
  refine ⟨C, hC0, ?_⟩
  intro f fd h Φd Φ hΦd hΦ N hN t ht z
  exact hC h Φd Φ hΦd (sun_softVlasovFrameFields_of_isSoftVlasovFrameOn hΦ)
    N hN t ht z


/-- Combined uniform flow and field comparison with one constant `C`:
for every regularised frame of `fd N` and exact classical frame of `f`,
the characteristic displacement and the field difference are both `O(d_N)`. -/
theorem sun_flow_field_comparison (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ},
        SoftSetup σ T0 χ B f fd →
        ∀ (Φd : ℕ → ℝ → ℝ → Phase → Phase) (Φ : ℝ → ℝ → Phase → Phase),
          (∀ N : ℕ, 1 ≤ N →
            sun_KernelSoftVlasovFrameOn
              (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φd N)) →
          IsSoftVlasovFrameOn T0 f Φ →
          ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
            dist (Φd N t 0 z) (Φ t 0 z) ≤ C * softCutoffScale σ N) ∧
      (∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ},
        SoftSetup σ T0 χ B f fd →
        ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
          ‖kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x -
            kernelRieszField (rieszKernel 2) f t x‖ ≤ C * softCutoffScale σ N) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := sun_flow_dist_classical σ T0 χ B hσ0 hT0 hχ
  obtain ⟨C₂, hC₂0, hC₂⟩ := sun_field_diff_clean σ T0 χ B hσ0 hT0 hχ
  refine ⟨max C₁ C₂, le_trans hC₁0 (le_max_left _ _), ?_, ?_⟩
  · intro f fd h Φd Φ hΦd hΦ N hN t ht z
    exact (hC₁ h Φd Φ hΦd hΦ N hN t ht z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (softCutoffScale_nonneg σ N))
  · intro f fd h N hN t ht x
    exact (hC₂ h N hN t ht x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (softCutoffScale_nonneg σ N))

/-- Joint existence of a regularised characteristic family for `fd N` and an
exact classical characteristic frame for `f`, with the `O(d_N)` flow-distance
estimate. -/
theorem sun_exists_flowFrames_distance (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (hσ0 : 0 < σ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ},
        SoftSetup σ T0 χ B f fd →
        ∃ (Φd : ℕ → ℝ → ℝ → Phase → Phase) (Φ : ℝ → ℝ → Phase → Phase),
          (∀ N : ℕ, 1 ≤ N →
            sun_KernelSoftVlasovFrameOn
              (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φd N)) ∧
          IsSoftVlasovFrameOn T0 f Φ ∧
          ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
            dist (Φd N t 0 z) (Φ t 0 z) ≤ C * softCutoffScale σ N := by
  obtain ⟨C, hC0, hC⟩ := sun_flow_dist_classical σ T0 χ B hσ0 hT0 hχ
  refine ⟨C, hC0, ?_⟩
  intro f fd h
  obtain ⟨Φ, hΦ⟩ := softVlasovFrame_fields h.limiting.toSoftProfileCoulomb h.hT0
  have hΦc : IsSoftVlasovFrameOn T0 f Φ := sun_isSoftVlasovFrameOn_of_fields hΦ
  have hΦd : ∀ N : ℕ, ∃ Φd, sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φd :=
    fun N => sun_exists_regularisedFrame h N
  let Φd : ℕ → ℝ → ℝ → Phase → Phase := fun N => Classical.choose (hΦd N)
  have hΦd' : ∀ N : ℕ, 1 ≤ N →
      sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T0
        (fd N) (Φd N) := fun N _ => Classical.choose_spec (hΦd N)
  refine ⟨Φd, Φ, hΦd', hΦc, ?_⟩
  intro N hN t ht z
  exact hC h Φd Φ hΦd' hΦc N hN t ht z

end RieszChaos.ProofsB.SoftUniform
