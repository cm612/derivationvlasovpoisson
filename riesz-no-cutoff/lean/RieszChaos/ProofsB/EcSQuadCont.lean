module

public import RieszChaos.ProofsB.EcSPhysGrad
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece
public import RieszChaos.ProofsB.ExactCoulombProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB

/-- Dominated continuity of `t ↦ ∫ G t w * h w` for a family `G t` bounded uniformly in `t`. -/
lemma ecs_cont_integral_mul {μ : Measure Phase} [IsFiniteMeasure μ] {S : Set ℝ} {t0 : ℝ}
    (G : ℝ → Phase → ℝ) {C : ℝ} (hG : ∀ t ∈ S, ∀ w, |G t w| ≤ C)
    (hGm : ∀ t ∈ S, Measurable (G t)) (hGc : ∀ w, ContinuousWithinAt (fun t => G t w) S t0)
    (h : Phase → ℝ) {Ch : ℝ} (hh : ∀ w, |h w| ≤ Ch) (hhm : Measurable h) :
    ContinuousWithinAt (fun t => ∫ w, G t w * h w ∂μ) S t0 := by
  refine continuousWithinAt_of_dominated (bound := fun _ => C * Ch) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hGm t ht).mul hhm).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ (fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hG t ht w) (hh w) (abs_nonneg _) (le_trans (abs_nonneg _) (hG t ht w))
  · exact ae_of_all _ (fun w => (hGc w).mul continuousWithinAt_const)

/-- Continuity of a double integral `∫ z, ∫ z', P t z z' Q z z'` in `t`, when `P` is
uniformly bounded, jointly measurable and continuous in `t` and `Q` is bounded and measurable. -/
lemma ecs_cont_pairing {μ : Measure Phase} [IsFiniteMeasure μ] {S : Set ℝ} {t0 : ℝ}
    (P : ℝ → Phase → Phase → ℝ) {C : ℝ} (hP : ∀ t ∈ S, ∀ z z', |P t z z'| ≤ C)
    (hPj : ∀ t ∈ S, Measurable (fun p : Phase × Phase => P t p.1 p.2))
    (hPc : ∀ z z', ContinuousWithinAt (fun t => P t z z') S t0)
    (Q : Phase → Phase → ℝ) {Cq : ℝ} (hQ : ∀ z z', |Q z z'| ≤ Cq)
    (hQj : Measurable (fun p : Phase × Phase => Q p.1 p.2)) :
    ContinuousWithinAt (fun t => ∫ z, (∫ z', P t z z' * Q z z' ∂μ) ∂μ) S t0 := by
  have hQslice : ∀ z, Measurable (fun z' => Q z z') :=
    fun z => hQj.comp (measurable_const.prodMk measurable_id)
  have hPslice : ∀ t ∈ S, ∀ z, Measurable (fun z' => P t z z') :=
    fun t ht z => (hPj t ht).comp (measurable_const.prodMk measurable_id)
  have hinner : ∀ z, ContinuousWithinAt (fun t => ∫ z', P t z z' * Q z z' ∂μ) S t0 :=
    fun z => ecs_cont_integral_mul (fun t z' => P t z z') (C := C)
      (fun t ht w => hP t ht z w) (fun t ht => hPslice t ht z) (fun w => hPc z w)
      (fun z' => Q z z') (Ch := Cq) (fun w => hQ z w) (hQslice z)
  have hbd : ∀ t ∈ S, ∀ z, ‖∫ z', P t z z' * Q z z' ∂μ‖ ≤ (C * Cq) * μ.real Set.univ := by
    intro t ht z
    refine norm_integral_le_of_norm_le_const (ae_of_all _ (fun z' => ?_))
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hP t ht z z') (hQ z z') (abs_nonneg _)
      (le_trans (abs_nonneg _) (hP t ht z z'))
  refine continuousWithinAt_of_dominated (bound := fun _ => (C * Cq) * μ.real Set.univ)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hJ : Measurable (fun p : Phase × Phase => P t p.1 p.2 * Q p.1 p.2) :=
      (hPj t ht).mul hQj
    exact (hJ.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ (fun z => hbd t ht z)
  · exact ae_of_all _ (fun z => hinner z)

/-- Joint continuity of the physical `Pkernel` in the terminal time, for fixed initial time and phases. -/
lemma ecs_Pk_contOn_t {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    (x y : Phase) :
    ContinuousOn (fun t : ℝ => D.ops.Pkernel N s t x y) (softTimeInterval T0) := by
  have hjoint := D.ops.Pkernel_joint_continuous N
  have hmap : ContinuousOn (fun t : ℝ => ((s, t), (x, y)) : ℝ → (ℝ × ℝ) × (Phase × Phase))
      (softTimeInterval T0) :=
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
  exact hjoint.comp hmap (fun t ht => ⟨⟨hs, ht⟩, Set.mem_univ _⟩)

/-- Regularised pulled-back difference kernel `Q = T^a - T^d` at time `s`: bounded and measurable. -/
lemma ecs_Q_bounded {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    ∃ C : ℝ, ∀ z z' : Phase,
      |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| ≤ C := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ D.base.hT0 D.base.cutoff ha_pos
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ D.base.hT0 D.base.cutoff hd_pos
  refine ⟨Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
    Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)), fun z z' => ?_⟩
  have h1 := hBa s hs z z'
  have h2 := hBd s hs z z'
  calc _ ≤ |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'| +
        |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| := abs_sub _ _
    _ ≤ _ := by linarith

/-- The difference kernel `T^a - T^d` at time `s` used by the projection kernel. -/
noncomputable def ecsQdiff {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s : ℝ) : Phase → Phase → ℝ :=
  fun z z' => regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'

lemma ecsQdiff_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => ecsQdiff D N s p.1 p.2) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hQa := m14_reg_pulled_measurable hf hΦ D.base.hT0 D.base.cutoff ha_pos hs
  have hQd := m14_reg_pulled_measurable hf hΦ D.base.hT0 D.base.cutoff hd_pos hs
  exact hQa.sub hQd

lemma ecsQdiff_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    ∃ C : ℝ, ∀ z z' : Phase, |ecsQdiff D N s z z'| ≤ C := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ D.base.hT0 D.base.cutoff ha_pos
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ D.base.hT0 D.base.cutoff hd_pos
  refine ⟨Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
    Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)), fun z z' => ?_⟩
  have h1 := hBa s hs z z'
  have h2 := hBd s hs z z'
  calc _ = |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| := rfl
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

set_option maxHeartbeats 800000 in
/-- Left slices of a jointly measurable function on the phase pair are measurable. -/
lemma ecs_slice_left_meas (g : Phase × Phase → ℝ) (hg : Measurable g) (z : Phase) :
    Measurable (fun w : Phase => g (w, z)) :=
  hg.comp (measurable_id.prodMk measurable_const)

lemma ecsQdiff_slice {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (z : Phase) :
    Measurable (fun w : Phase => ecsQdiff D N s w z) :=
  ecs_slice_left_meas (fun p : Phase × Phase => ecsQdiff D N s p.1 p.2)
    (ecsQdiff_meas D hN hs) z

/-- Continuity in the terminal time of the projection kernel at fixed phase points. -/
lemma ecs_proj_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0) (x y : Phase) :
    ContinuousOn (fun t : ℝ => exactCoulombProjectionKernel D N s t x y)
      (softTimeInterval T0) := by
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨CQ, hCQ⟩ := ecsQdiff_bound D hN hs
  have hQslice' : ∀ z, Measurable (fun w => ecsQdiff D N s w z) :=
    fun z => ecsQdiff_slice D hN hs z
  have key : ∀ t0 ∈ softTimeInterval T0,
      ContinuousWithinAt (fun t => exactCoulombProjectionKernel D N s t x y)
        (softTimeInterval T0) t0 := by
    intro t0 ht0
    have hA : ContinuousWithinAt
        (fun t => ∫ w, D.ops.Pkernel N s t x w * ecsQdiff D N s w y ∂(vlasovMeasure f 0))
        (softTimeInterval T0) t0 :=
      ecs_cont_integral_mul (μ := vlasovMeasure f 0) (S := softTimeInterval T0) (t0 := t0)
        (fun t w => D.ops.Pkernel N s t x w) (C := CP / softCutoffScale σ N)
        (fun t ht w => hCP N hN s hs t ht x w)
        (fun t ht => ((D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable).comp
          (measurable_const.prodMk measurable_id))
        (fun w => (ecs_Pk_contOn_t D N hs x w) t0 ht0)
        (fun w => ecsQdiff D N s w y) (Ch := CQ) (fun w => hCQ w y) (hQslice' y)
    have hB : ContinuousWithinAt
        (fun t => ∫ w, D.ops.Pkernel N s t w y * ecsQdiff D N s w x ∂(vlasovMeasure f 0))
        (softTimeInterval T0) t0 :=
      ecs_cont_integral_mul (μ := vlasovMeasure f 0) (S := softTimeInterval T0) (t0 := t0)
        (fun t w => D.ops.Pkernel N s t w y) (C := CP / softCutoffScale σ N)
        (fun t ht w => hCP N hN s hs t ht w y)
        (fun t ht => ((D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable).comp
          (measurable_id.prodMk measurable_const))
        (fun w => (ecs_Pk_contOn_t D N hs w y) t0 ht0)
        (fun w => ecsQdiff D N s w x) (Ch := CQ) (fun w => hCQ w x) (hQslice' x)
    have e : (fun t => exactCoulombProjectionKernel D N s t x y) =
        fun t => (∫ w, D.ops.Pkernel N s t x w * ecsQdiff D N s w y ∂(vlasovMeasure f 0)) +
          ∫ w, D.ops.Pkernel N s t w y * ecsQdiff D N s w x ∂(vlasovMeasure f 0) := by
      funext t
      refine congrArg₂ (· + ·) rfl ?_
      exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
    rw [e]
    exact ContinuousWithinAt.add hA hB
  exact fun t0 ht0 => key t0 ht0

/-- Continuity in the terminal time of the physical pairing `⟨P_{s,·}, Q⟩`. -/
lemma ecs_kernelPairing_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ContinuousOn (fun t : ℝ => kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s))
      (softTimeInterval T0) := by
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hΦ : SoftVlasovFrameFields T0 f D.Φ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ D.base.hT0 D.base.cutoff ha_pos
  have hQm := m14_reg_pulled_measurable hf hΦ D.base.hT0 D.base.cutoff ha_pos hs
  have hPj : ∀ t ∈ softTimeInterval T0,
      Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    fun t ht => (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have key : ∀ t0 ∈ softTimeInterval T0, ContinuousWithinAt
      (fun t : ℝ => kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s))
      (softTimeInterval T0) t0 := by
    intro t0 ht0
    exact ecs_cont_pairing (fun t => D.ops.Pkernel N s t) (C := CP / softCutoffScale σ N)
      (fun t ht z z' => hCP N hN s hs t ht z z') hPj
      (fun z z' => (ecs_Pk_contOn_t D N hs z z') t0 ht0)
      _ (Cq := Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)))
      (fun z z' => hBa s hs z z') hQm
  exact fun t0 ht0 => key t0 ht0

end RieszChaos.ProofsB.EcS
