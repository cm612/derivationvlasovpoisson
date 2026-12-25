module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma e4_prob0 (D : ExactCoulombSetup σ T0 χ f) :
    IsProbabilityMeasure (vlasovMeasure f 0) :=
  ecm1_isProbabilityMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0

/-- The `L²` row of the canonical difference kernel is bounded by its row
supremum (using the crude uniform bound to obtain boundedness of the dense
sequence). -/
lemma qKernelD_rowL2_le_rowSupL2
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (w : Phase) :
    SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N s t t') w ≤
      rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  let Cb : ℝ := 2 * CP / softCutoffScale σ N
  have hCb0 : 0 ≤ Cb := by
    dsimp [Cb]
    exact div_nonneg (mul_nonneg (by norm_num) hCP0) hd0.le
  have hQcont : Continuous (fun p : Phase × Phase =>
      qKernelD D N s t t' p.1 p.2) :=
    (qKernelD_contDiff_phase D (N := N) hs ht ht').continuous
  have hQb : ∀ z z' : Phase, |qKernelD D N s t t' z z'| ≤ Cb := by
    intro z z'
    have h1 := hCP N hN s hs t' ht' z z'
    have h2 := hCP N hN s hs t ht z z'
    have hsub := abs_sub (D.ops.Pkernel N s t' z z') (D.ops.Pkernel N s t z z')
    have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
    rw [hd] at h1 h2
    change |qKernelD D N s t t' z z'| ≤
      |D.ops.Pkernel N s t' z z'| + |D.ops.Pkernel N s t z z'| at hsub
    have hCb_eq : Cb = CP * (softCutoffScale σ N)⁻¹ +
        CP * (softCutoffScale σ N)⁻¹ := by
      dsimp [Cb]
      rw [div_eq_mul_inv]
      ring
    linarith [hsub, h1, h2, hCb_eq]
  have hbdd : BddAbove (Set.range fun n : ℕ =>
      SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N s t t')
        (TopologicalSpace.denseSeq Phase n)) := by
    refine ⟨Cb, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact SoftGrad.rowL2_le_of_abs_bound hCb0 hQcont hQb _
  have hcontz : Continuous (fun w : Phase =>
      SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N s t t') w) :=
    SoftGrad.continuous_rowL2_of_continuous_bounded hQcont hQb
  have hle := SoftGrad.rowL2_le_rowSupD hbdd hcontz w
  exact hle

/-- The physical `L²` row equals the canonical row at the backward
characteristic (measure-preserving change of variables). -/
lemma rowL2_physIncrementKernel_eq
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z : Phase) :
    SoftGrad.rowL2 (vlasovMeasure f s) (physIncrementKernel D N s t t') z =
      SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N s t t')
        (D.Φ 0 s z) := by
  have hmp := D.frame.pushes_measure_backward s hs
  have hKcont : Continuous (fun p : Phase × Phase =>
      qKernelD D N s t t' p.1 p.2) :=
    (qKernelD_contDiff_phase D (N := N) hs ht ht').continuous
  have hgm : Measurable (fun w' : Phase =>
      qKernelD D N s t t' (D.Φ 0 s z) w' ^ 2) :=
    ((hKcont.measurable.comp (measurable_const.prodMk
      (measurable_id : Measurable fun w' : Phase => w'))).pow_const 2)
  have h1 := integral_map (hmp.measurable.aemeasurable)
    (μ := vlasovMeasure f s) (φ := fun z' : Phase => D.Φ 0 s z')
    (f := fun w' : Phase => qKernelD D N s t t' (D.Φ 0 s z) w' ^ 2)
    (by rw [hmp.map_eq]; exact hgm.aestronglyMeasurable)
  rw [hmp.map_eq] at h1
  unfold SoftGrad.rowL2
  congr 1
  have hfun : (fun z' : Phase => physIncrementKernel D N s t t' z z' ^ 2) =
      fun z' : Phase => qKernelD D N s t t' (D.Φ 0 s z) (D.Φ 0 s z') ^ 2 := by
    funext z'
    rfl
  rw [hfun]
  exact h1.symm

/-- Squared `L²` norm of the physical increment kernel bounded by the row
supremum of the canonical difference kernel. -/
lemma physIncrementKernel_sq_integral_le_rowSup
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {Mrow : ℝ}
    (hrow : rowSupL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤ Mrow) :
    ∫ p : Phase × Phase,
        (physIncrementKernel D N s t t' p.1 p.2) ^ 2
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Mrow ^ 2 := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := e4_phys_prob D hs
  let Q := physIncrementKernel D N s t t'
  have hQcd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
    physIncrementKernel_contDiff D hs ht ht'
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) :=
    (hQcd.continuous.measurable).pow_const 2
  have hQint : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
    have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
    refine integrable_bdd_prob hQm (C := (2 * CP / softCutoffScale σ N) ^ 2) (fun p => ?_)
    have hQb : |Q p.1 p.2| ≤ 2 * CP / softCutoffScale σ N := by
      have h1 := hCP N hN s hs t' ht' (D.Φ 0 s p.1) (D.Φ 0 s p.2)
      have h2 := hCP N hN s hs t ht (D.Φ 0 s p.1) (D.Φ 0 s p.2)
      have hsub := abs_sub (D.ops.Pkernel N s t' (D.Φ 0 s p.1) (D.Φ 0 s p.2))
        (D.ops.Pkernel N s t (D.Φ 0 s p.1) (D.Φ 0 s p.2))
      have : (D.ops.Pkernel N s t' (D.Φ 0 s p.1) (D.Φ 0 s p.2)) -
          (D.ops.Pkernel N s t (D.Φ 0 s p.1) (D.Φ 0 s p.2)) = Q p.1 p.2 := rfl
      rw [this] at hsub
      have hd : CP / softCutoffScale σ N = CP * (softCutoffScale σ N)⁻¹ := rfl
      rw [hd] at h1 h2
      have hCb_eq : 2 * CP / softCutoffScale σ N =
          CP * (softCutoffScale σ N)⁻¹ + CP * (softCutoffScale σ N)⁻¹ := by
        rw [div_eq_mul_inv]; ring
      linarith [hsub, h1, h2, hCb_eq]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hQb 2
  have hiter : (∫ p : Phase × Phase, Q p.1 p.2 ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) =
      ∫ z : Phase, ∫ z' : Phase, Q z z' ^ 2
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) :=
    (integral_prod (fun p : Phase × Phase => Q p.1 p.2 ^ 2) hQint)
  rw [hiter]
  have hinner_eq : ∀ z : Phase,
      ∫ z' : Phase, Q z z' ^ 2 ∂(vlasovMeasure f s) =
        (SoftGrad.rowL2 (vlasovMeasure f s) Q z) ^ 2 :=
    fun z => (SoftGrad.rowL2_sq (vlasovMeasure f s) Q z).symm
  have hrewrite : (∫ z : Phase, ∫ z' : Phase, Q z z' ^ 2
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) =
      ∫ z : Phase, (SoftGrad.rowL2 (vlasovMeasure f s) Q z) ^ 2
        ∂(vlasovMeasure f s) := by
    apply integral_congr_ae
    filter_upwards with z
    exact hinner_eq z
  have hrow_pt : ∀ z : Phase, (SoftGrad.rowL2 (vlasovMeasure f s) Q z) ^ 2 ≤
      Mrow ^ 2 := by
    intro z
    rw [rowL2_physIncrementKernel_eq D N hs ht ht' z]
    have h1 := qKernelD_rowL2_le_rowSupL2 D hN hs ht ht' (D.Φ 0 s z)
    have h1' : SoftGrad.rowL2 (vlasovMeasure f 0) (qKernelD D N s t t')
        (D.Φ 0 s z) ≤ Mrow := h1.trans hrow
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1' 2
    simpa [SoftGrad.rowL2] using hsq
  have hmeas_outer : Measurable (fun z : Phase =>
      ∫ z' : Phase, Q z z' ^ 2 ∂(vlasovMeasure f s)) :=
    hQm.stronglyMeasurable.integral_prod_right'.measurable
  have hint_outer : Integrable (fun z : Phase =>
      ∫ z' : Phase, Q z z' ^ 2 ∂(vlasovMeasure f s)) (vlasovMeasure f s) := by
    refine integrable_bdd_prob hmeas_outer (C := Mrow ^ 2) (fun z => ?_)
    have hnn : 0 ≤ ∫ z' : Phase, Q z z' ^ 2 ∂(vlasovMeasure f s) :=
      integral_nonneg fun _ => sq_nonneg _
    rw [abs_of_nonneg hnn]
    exact (hinner_eq z).trans_le (hrow_pt z)
  have hle : (∫ z : Phase, ∫ z' : Phase, Q z z' ^ 2
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≤ Mrow ^ 2 := by
    have hmono := integral_mono hint_outer (integrable_const (Mrow ^ 2))
      (fun z => (hinner_eq z).trans_le (hrow_pt z))
    have hconst : ∫ _z : Phase, Mrow ^ 2 ∂(vlasovMeasure f s) = Mrow ^ 2 :=
      e4_integral_const_prob (Mrow ^ 2)
    rw [hconst] at hmono
    exact hmono
  have hfinal : (∫ z : Phase, (SoftGrad.rowL2 (vlasovMeasure f s) Q z) ^ 2
        ∂(vlasovMeasure f s)) ≤ Mrow ^ 2 := by
    rw [← hrewrite]
    exact hle
  rw [hrewrite]
  exact hfinal

lemma measurable_regPulledBack_phys
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {a : ℝ} (ha : 0 ≤ a) :
    Measurable (fun p : Phase × Phase =>
      regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hK := measurable_regularisedLinearisedKernel_soft hχ hf hs ha
  have hmp := D.frame.pushes_measure s hs
  have hpair : Measurable (fun p : Phase × Phase =>
      ((D.Φ s 0 p.1, D.Φ s 0 p.2) : Phase × Phase)) :=
    (hmp.measurable.comp measurable_fst).prodMk (hmp.measurable.comp measurable_snd)
  have hcomp := hK.comp hpair
  change Measurable (fun p : Phase × Phase =>
    regularisedLinearisedKernel 2 χ a f s (D.Φ s 0 p.1) (D.Φ s 0 p.2))
  exact hcomp

set_option maxHeartbeats 790000 in
/-- Squared `L²` norm of the pulled-back regularised linearised kernel at
cutoff `a ∈ (0,1]` is bounded by `C a⁻¹` uniformly in the time `s`. -/
theorem regularisedPulledBackKernel_sq_integral_le_const
    (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫ p : Phase × Phase,
          (regularisedPulledBackKernel 2 χ a f D.Φ s p.1 p.2) ^ 2
            ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ C * a ^ (-1 : ℝ) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  obtain ⟨Bs, hBs0, hBs⟩ := ecm1_score_bound hf
  obtain ⟨Crow, hCrow0, hCrow⟩ :=
    regularisedForceKernel_row_sq_le hf hT0 hχ
  refine ⟨Bs ^ 2 * Crow, mul_nonneg (sq_nonneg _) hCrow0, fun s hs a ha ha1 => ?_⟩
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := e4_phys_prob D hs
  let Td : Phase → Phase → ℝ := fun w w' =>
    regularisedPulledBackKernel 2 χ a f D.Φ s w w'
  let T : Phase → Phase → ℝ := fun z z' =>
    regularisedLinearisedKernel 2 χ a f s z z'
  have hTdm : Measurable (fun p : Phase × Phase => Td p.1 p.2) :=
    measurable_regPulledBack_phys D hs ha.le
  have hTd_bd : ∀ w w' : Phase, |Td w w'| ≤ Bs * (2 * a ^ (-2 : ℝ)) := by
    intro w w'
    have hscore : ‖velocityScore f s (D.Φ s 0 w)‖ ≤ Bs := hBs s hs _
    have hF : ‖regularisedForceKernel 2 χ a f s (D.Φ s 0 w) (D.Φ s 0 w')‖ ≤
        2 * a ^ (-2 : ℝ) := regularisedForceKernel_norm_le D hs ha _ _
    have hinner : |Td w w'| ≤
        ‖velocityScore f s (D.Φ s 0 w)‖ *
          ‖regularisedForceKernel 2 χ a f s (D.Φ s 0 w) (D.Φ s 0 w')‖ :=
      abs_real_inner_le_norm _ _
    exact hinner.trans (mul_le_mul hscore hF (norm_nonneg _) hBs0)
  have hTd_int : Integrable (fun p : Phase × Phase => Td p.1 p.2 ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine integrable_bdd_prob (hTdm.pow_const 2)
      (C := (Bs * (2 * a ^ (-2 : ℝ))) ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hTd_bd p.1 p.2) 2
  have hiter : (∫ p : Phase × Phase, Td p.1 p.2 ^ 2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) =
      ∫ w : Phase, ∫ w' : Phase, Td w w' ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
    integral_prod (fun p : Phase × Phase => Td p.1 p.2 ^ 2) hTd_int
  rw [hiter]
  have hinner_le : ∀ w : Phase,
      ∫ w' : Phase, Td w w' ^ 2 ∂(vlasovMeasure f 0) ≤
        Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) := by
    intro w
    have hmp := D.frame.pushes_measure s hs
    let Lw : Phase → Pos := fun z' => regularisedForceKernel 2 χ a f s (D.Φ s 0 w) z'
    let Fw : Phase → ℝ := fun z' =>
      (regularisedLinearisedKernel 2 χ a f s (D.Φ s 0 w) z') ^ 2
    have hFm : Measurable Fw := by
      have hK := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
      have hpair : Measurable (fun z' : Phase =>
          ((D.Φ s 0 w, z') : Phase × Phase)) :=
        measurable_const.prodMk measurable_id
      have hcomp := hK.comp hpair
      have hslice : Measurable (fun z' : Phase =>
          regularisedLinearisedKernel 2 χ a f s (D.Φ s 0 w) z') := by
        convert hcomp using 1
        funext z'
        rfl
      exact hslice.pow_const 2
    have hFmap : AEStronglyMeasurable Fw (Measure.map (D.Φ s 0) (vlasovMeasure f 0)) := by
      rw [hmp.map_eq]; exact hFm.aestronglyMeasurable
    have h1 := integral_map hmp.measurable.aemeasurable
      (μ := vlasovMeasure f 0) (φ := fun w' : Phase => D.Φ s 0 w')
      (f := Fw) hFmap
    rw [hmp.map_eq] at h1
    have hFint : Integrable Fw (vlasovMeasure f s) := by
      refine integrable_bdd_prob hFm
        (C := (Bs * (2 * a ^ (-2 : ℝ))) ^ 2) (fun z' => ?_)
      have hscore : ‖velocityScore f s (D.Φ s 0 w)‖ ≤ Bs := hBs s hs _
      have hF : ‖regularisedForceKernel 2 χ a f s (D.Φ s 0 w) z'‖ ≤
          2 * a ^ (-2 : ℝ) := regularisedForceKernel_norm_le D hs ha _ _
      have hval : |regularisedLinearisedKernel 2 χ a f s (D.Φ s 0 w) z'| ≤
          Bs * (2 * a ^ (-2 : ℝ)) := by
        have hlin : regularisedLinearisedKernel 2 χ a f s (D.Φ s 0 w) z' =
            inner ℝ (velocityScore f s (D.Φ s 0 w))
              (regularisedForceKernel 2 χ a f s (D.Φ s 0 w) z') := rfl
        rw [hlin]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hscore hF (norm_nonneg _) hBs0)
      dsimp [Fw]
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hval 2
    have hLm : Measurable (fun z' : Phase => ‖Lw z'‖ ^ 2) := by
      have hL := regularisedForceKernel_measurable D hs ha
      have hpair : Measurable (fun z' : Phase =>
          ((D.Φ s 0 w, z') : Phase × Phase)) :=
        measurable_const.prodMk measurable_id
      have hcomp := hL.comp hpair
      have hslice : Measurable (fun z' : Phase =>
          regularisedForceKernel 2 χ a f s (D.Φ s 0 w) z') := by
        convert hcomp using 1
        funext z'
        rfl
      exact (hslice.norm).pow_const 2
    have hLint : Integrable (fun z' : Phase => ‖Lw z'‖ ^ 2) (vlasovMeasure f s) := by
      refine integrable_bdd_prob hLm (C := (2 * a ^ (-2 : ℝ)) ^ 2) (fun z' => ?_)
      have hF := regularisedForceKernel_norm_le D hs ha (D.Φ s 0 w) z'
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hF 2
    have hpt : ∀ z' : Phase, Fw z' ≤ Bs ^ 2 * ‖Lw z'‖ ^ 2 := by
      intro z'
      dsimp [Fw, Lw]
      have hlin : regularisedLinearisedKernel 2 χ a f s (D.Φ s 0 w) z' =
          inner ℝ (velocityScore f s (D.Φ s 0 w))
            (regularisedForceKernel 2 χ a f s (D.Φ s 0 w) z') := rfl
      rw [hlin]
      have h1' := abs_real_inner_le_norm (velocityScore f s (D.Φ s 0 w))
        (regularisedForceKernel 2 χ a f s (D.Φ s 0 w) z')
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h1' 2
      rw [sq_abs, mul_pow] at hsq
      have hscore2 : ‖velocityScore f s (D.Φ s 0 w)‖ ^ 2 ≤ Bs ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hBs s hs _) 2
      exact hsq.trans (mul_le_mul_of_nonneg_right hscore2 (sq_nonneg _))
    have hmono := integral_mono hFint (hLint.const_mul (Bs ^ 2)) hpt
    have hrow := hCrow a ha ha1 s hs (D.Φ s 0 w)
    have hconst : ∫ z' : Phase, Bs ^ 2 * ‖Lw z'‖ ^ 2 ∂(vlasovMeasure f s) =
        Bs ^ 2 * ∫ z' : Phase, ‖Lw z'‖ ^ 2 ∂(vlasovMeasure f s) :=
      integral_const_mul _ _
    rw [hconst] at hmono
    have h2 : Bs ^ 2 * ∫ z' : Phase, ‖Lw z'‖ ^ 2 ∂(vlasovMeasure f s) ≤
        Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (by simpa [Lw] using hrow) (sq_nonneg _)
    have hfun_eq : (fun x : Phase => Fw (D.Φ s 0 x)) =
        fun x : Phase => Td w x ^ 2 := by
      funext x
      rfl
    rw [hfun_eq] at h1
    have h3 : ∫ z' : Phase, Fw z' ∂(vlasovMeasure f s) =
        ∫ w' : Phase, Td w w' ^ 2 ∂(vlasovMeasure f 0) := h1
    rw [← h3]
    exact hmono.trans h2
  have houter_int : Integrable (fun w : Phase =>
      ∫ w' : Phase, Td w w' ^ 2 ∂(vlasovMeasure f 0)) (vlasovMeasure f 0) := by
    have hmeas : Measurable (fun w : Phase =>
        ∫ w' : Phase, Td w w' ^ 2 ∂(vlasovMeasure f 0)) :=
      (hTdm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    refine integrable_bdd_prob hmeas (C := Bs ^ 2 * (Crow * a ^ (-1 : ℝ))) (fun w => ?_)
    have hnn : 0 ≤ ∫ w' : Phase, Td w w' ^ 2 ∂(vlasovMeasure f 0) :=
      integral_nonneg fun _ => sq_nonneg _
    rw [abs_of_nonneg hnn]
    exact hinner_le w
  have hmono := integral_mono houter_int
    (integrable_const (Bs ^ 2 * (Crow * a ^ (-1 : ℝ)))) (fun w => hinner_le w)
  have hconst : ∫ _w : Phase, Bs ^ 2 * (Crow * a ^ (-1 : ℝ))
      ∂(vlasovMeasure f 0) = Bs ^ 2 * (Crow * a ^ (-1 : ℝ)) :=
    e4_integral_const_prob _
  rw [hconst] at hmono
  simpa [mul_assoc] using hmono


end RieszChaos.ProofsB.E4Inc
