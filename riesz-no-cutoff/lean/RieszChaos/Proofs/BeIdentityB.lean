module

public import RieszChaos.Proofs.BeIdentityA
public import RieszChaos.Proofs.BackwardPairing
public import RieszChaos.Proofs.BeApplyIBP
public import RieszChaos.Proofs.BeApplyCent

/-!
# Step B of the residual identity: transport to the physical frame at time `s`

Change of variables `z = Φ_{0,s} y` from the initial measure `f_0 dz` to the physical measure
`f_s dz`, for single and double integrals, and the transport of the kernel compositions,
the pairing and the chain rule for the physical kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.Proofs

open RieszChaos

/-- Change of variables along a measure preserving map. -/
theorem bi_cov1 {g : Phase → Phase} {μs μ0 : Measure Phase} (hmp : MeasurePreserving g μs μ0)
    {G : Phase → ℝ} (hG : Measurable G) :
    ∫ w, G w ∂μ0 = ∫ u, G (g u) ∂μs := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]

/-- Change of variables on the product of two copies of a measure preserving map. -/
theorem bi_cov2 {g : Phase → Phase} {μs μ0 : Measure Phase} [SFinite μs]
    (hmp : MeasurePreserving g μs μ0) {G : Phase × Phase → ℝ} (hG : Measurable G) :
    ∫ p, G p ∂(μ0.prod μ0) = ∫ p, G (Prod.map g g p) ∂(μs.prod μs) := by
  rw [← hmp.map_eq, Measure.map_prod_map μs μs hmp.measurable hmp.measurable,
    integral_map (hmp.measurable.prodMap hmp.measurable).aemeasurable hG.aestronglyMeasurable]

/-- The regularised pulled-back kernel at the physical points `Φ_{0,s}`. -/
theorem bi_reg_pb {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (h0 : (0 : ℝ) ∈ profileTimeInterval T)
    (u v : Phase) :
    regularisedPulledBackKernel α χ R f Φ s (Φ 0 s u) (Φ 0 s v) =
      regularisedLinearisedKernel α χ R f s u v := by
  unfold regularisedPulledBackKernel
  rw [hΦ.inverse hs h0, hΦ.inverse hs h0]

/-- The pulled-back linearised kernel at the physical points `Φ_{0,s}`. -/
theorem bi_lin_pb {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (h0 : (0 : ℝ) ∈ profileTimeInterval T)
    (u v : Phase) :
    pulledBackKernel α f Φ s (Φ 0 s u) (Φ 0 s v) = linearisedKernel α f s u v := by
  unfold pulledBackKernel
  rw [hΦ.inverse hs h0, hΦ.inverse hs h0]

/-- Measurability of the velocity slice of the physical regularised kernel, pulled back. -/
theorem bi_regPB_slice_meas {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ} (hΦ : Measurable (Φ s 0))
    (hs : s ∈ profileTimeInterval T) (c : Phase) :
    Measurable (fun w : Phase => regularisedPulledBackKernel α χ R f Φ s w c) :=
  (bp_regLin_slice_measurable hbase hχ hR hs (Φ s 0 c)).comp hΦ

/-- The linearised kernel is integrable on the product of the physical measure. -/
theorem bi_lin_prod_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    Integrable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨M, hM0, hM⟩ := pr_field_bounded hbase.toC2
  obtain ⟨CK, hCK, hK⟩ := pr_phase_row_bound hbase.toC2 hα hs
  have hCR : ENNReal.ofReal B * CK + ENNReal.ofReal (B * M) < ⊤ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCK, ENNReal.ofReal_lt_top⟩
  refine bp_prod_integrable (μ := vlasovMeasure f s) (F := fun a b => linearisedKernel α f s a b)
    (pr_linK_measurable hbase hs) hCR (fun a => ?_)
  calc ∫⁻ b, ‖linearisedKernel α f s a b‖ₑ ∂(vlasovMeasure f s)
      ≤ ∫⁻ b, (ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α (position a - position b)‖ +
          ENNReal.ofReal (B * M)) ∂(vlasovMeasure f s) :=
        lintegral_mono fun b => pr_enorm_linK_le (hB s hs) (hM s hs) hB0 a b
    _ = ENNReal.ofReal B * ∫⁻ b, ENNReal.ofReal ‖rieszKernel α (position a - position b)‖
          ∂(vlasovMeasure f s) + ENNReal.ofReal (B * M) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal B * CK + ENNReal.ofReal (B * M) :=
        add_le_add (mul_le_mul' le_rfl (hK (position a))) le_rfl

/-- **Pairing transport.** The initial-frame pairing equals the physical pairing on the
product of the physical measure. -/
theorem bi_pairing {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    kernelPairing (vlasovMeasure f 0) (D.Pkernel s t) (pulledBackKernel α f D.base.Φ s) =
      ∫ p : Phase × Phase, backwardPhysicalKernel D s t p.1 p.2 * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  have : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hbase
  have : IsProbabilityMeasure (vlasovMeasure f s) :=
    D.base.frame.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hbase) hs
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hΦ := D.base.frame.characteristics
  have hmp := D.base.frame.pushes_measure_backward s hs
  have hinv : Measurable (D.base.Φ s 0) := (D.base.frame.pushes_measure s hs).measurable
  have hPm : Measurable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) :=
    (D.phase_contDiff s hs t ht).continuous.measurable
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2) :=
    pr_linK_measurable hbase hs
  have hPBm : Measurable (fun p : Phase × Phase => pulledBackKernel α f D.base.Φ s p.1 p.2) := by
    have hm : Measurable (fun p : Phase × Phase => (D.base.Φ s 0 p.1, D.base.Φ s 0 p.2)) :=
      (hinv.comp measurable_fst).prodMk (hinv.comp measurable_snd)
    have hL2 : Measurable (fun p : Phase × Phase =>
        linearisedKernel α f s (D.base.Φ s 0 p.1) (D.base.Φ s 0 p.2)) :=
      Measurable.comp (g := fun q : Phase × Phase => linearisedKernel α f s q.1 q.2)
        (f := fun p : Phase × Phase => (D.base.Φ s 0 p.1, D.base.Φ s 0 p.2)) hLm hm
    exact hL2
  have hPL : Measurable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2 *
      pulledBackKernel α f D.base.Φ s p.1 p.2) := hPm.mul hPBm
  -- the inner integral, at a physical point
  have hin : ∀ u : Phase, ∫ z', D.Pkernel s t (D.base.Φ 0 s u) z' *
      pulledBackKernel α f D.base.Φ s (D.base.Φ 0 s u) z' ∂(vlasovMeasure f 0) =
      ∫ v, backwardPhysicalKernel D s t u v * linearisedKernel α f s u v ∂(vlasovMeasure f s) := by
    intro u
    have m1 : Measurable (fun z' : Phase => D.Pkernel s t (D.base.Φ 0 s u) z') :=
      Measurable.comp (g := fun p : Phase × Phase => D.Pkernel s t p.1 p.2)
        (f := fun z' : Phase => (D.base.Φ 0 s u, z')) hPm (measurable_const.prodMk measurable_id)
    have m2 : Measurable (fun z' : Phase => pulledBackKernel α f D.base.Φ s (D.base.Φ 0 s u) z') :=
      Measurable.comp (g := fun p : Phase × Phase => pulledBackKernel α f D.base.Φ s p.1 p.2)
        (f := fun z' : Phase => (D.base.Φ 0 s u, z')) hPBm (measurable_const.prodMk measurable_id)
    have hmeas : Measurable (fun z' : Phase => D.Pkernel s t (D.base.Φ 0 s u) z' *
        pulledBackKernel α f D.base.Φ s (D.base.Φ 0 s u) z') := m1.mul m2
    rw [bi_cov1 (G := fun z' : Phase => D.Pkernel s t (D.base.Φ 0 s u) z' *
        pulledBackKernel α f D.base.Φ s (D.base.Φ 0 s u) z') hmp hmeas]
    simp only [bi_lin_pb hΦ hs h0]
    rfl
  have hout : Measurable (fun z : Phase => ∫ z', D.Pkernel s t z z' *
      pulledBackKernel α f D.base.Φ s z z' ∂(vlasovMeasure f 0)) :=
    (hPL.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure f 0)).measurable
  unfold kernelPairing
  rw [bi_cov1 hmp hout]
  simp only [hin]
  have hint : Integrable (fun p : Phase × Phase => backwardPhysicalKernel D s t p.1 p.2 *
      linearisedKernel α f s p.1 p.2) ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    obtain ⟨C, hC0, hC⟩ := D.bounded
    have hmB : Measurable (D.base.Φ 0 s) := (D.base.frame.pushes_measure_backward s hs).measurable
    have hBPm : Measurable (fun p : Phase × Phase => backwardPhysicalKernel D s t p.1 p.2) :=
      hPm.comp ((hmB.comp measurable_fst).prodMk (hmB.comp measurable_snd))
    refine (bi_lin_prod_integrable hbase hα hs).bdd_mul (c := C) hBPm.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      unfold backwardPhysicalKernel
      rw [Real.norm_eq_abs]; exact hC s hs t ht _ _
  rw [integral_prod _ hint]

/-- Transport of the initial-frame composition kernel `bi_G` to the physical frame at `s`. -/
theorem bi_G_phys {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (z z' : Phase) :
    bi_G D s t (D.base.Φ 0 s z) (D.base.Φ 0 s z') =
      -(regularisedLinearisedKernel α χ R f s z z' + regularisedLinearisedKernel α χ R f s z' z)
        + (∫ u, regularisedLinearisedKernel α χ R f s u z * backwardPhysicalKernel D s t u z'
            ∂(vlasovMeasure f s))
        + ∫ u, backwardPhysicalKernel D s t z u * regularisedLinearisedKernel α χ R f s u z'
            ∂(vlasovMeasure f s) := by
  have : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hbase
  have : IsProbabilityMeasure (vlasovMeasure f s) :=
    D.base.frame.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hbase) hs
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hΦ := D.base.frame.characteristics
  have hmp := D.base.frame.pushes_measure_backward s hs
  have hinv : Measurable (D.base.Φ s 0) := (D.base.frame.pushes_measure s hs).measurable
  have hPm : Measurable (fun p : Phase × Phase => D.Pkernel s t p.1 p.2) :=
    (D.phase_contDiff s hs t ht).continuous.measurable
  have hPs1 : ∀ c : Phase, Measurable (fun w : Phase => D.Pkernel s t w c) := fun c =>
    Measurable.comp (g := fun p : Phase × Phase => D.Pkernel s t p.1 p.2)
      (f := fun w : Phase => (w, c)) hPm (measurable_id.prodMk measurable_const)
  have hPs2 : ∀ c : Phase, Measurable (fun w : Phase => D.Pkernel s t c w) := fun c =>
    Measurable.comp (g := fun p : Phase × Phase => D.Pkernel s t p.1 p.2)
      (f := fun w : Phase => (c, w)) hPm (measurable_const.prodMk measurable_id)
  have hRm : ∀ c : Phase, Measurable (fun w : Phase =>
      regularisedPulledBackKernel α χ R f D.base.Φ s w c) :=
    fun c => bi_regPB_slice_meas hbase hχ hR hinv hs c
  have hm1 : Measurable (fun w : Phase => regularisedPulledBackKernel α χ R f D.base.Φ s w
      (D.base.Φ 0 s z) * D.Pkernel s t w (D.base.Φ 0 s z')) := (hRm _).mul (hPs1 _)
  have hm2 : Measurable (fun w : Phase => D.Pkernel s t (D.base.Φ 0 s z) w *
      regularisedPulledBackKernel α χ R f D.base.Φ s w (D.base.Φ 0 s z')) :=
    (hPs2 _).mul (hRm _)
  unfold bi_G bi_Gk
  simp only [kernelComposition, transposedKernel]
  rw [bi_cov1 (G := fun w : Phase => regularisedPulledBackKernel α χ R f D.base.Φ s w
      (D.base.Φ 0 s z) * D.Pkernel s t w (D.base.Φ 0 s z')) hmp hm1,
    bi_cov1 (G := fun w : Phase => D.Pkernel s t (D.base.Φ 0 s z) w *
      regularisedPulledBackKernel α χ R f D.base.Φ s w (D.base.Φ 0 s z')) hmp hm2]
  simp only [bi_reg_pb hΦ hs h0, backwardPhysicalKernel]

/-- Chain rule: the first phase derivative of the physical kernel in the direction
`(v, v')` is the derivative of the initial-frame kernel at `Φ_{0,s}` in the directions
`DΦ_{0,s} v`, `DΦ_{0,s} v'`. -/
theorem bi_fderiv_phys {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (hbase : BaseProfile α T f) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (z z' v v' : Phase) :
    fderiv ℝ (fun p : Phase × Phase => backwardPhysicalKernel D s t p.1 p.2) (z, z') (v, v') =
      fderiv ℝ (fun p : Phase × Phase => D.Pkernel s t p.1 p.2)
        (D.base.Φ 0 s z, D.base.Φ 0 s z')
        (fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) z v,
          fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) z' v') := by
  have hcd : ContDiffOn ℝ 1 (fun y : Phase => D.base.Φ 0 s y) Set.univ := by
    have h := D.base.frame.characteristics.contDiffOn_backward
    have hm : MapsTo (fun y : Phase => ((s, y) : ℝ × Phase)) Set.univ
        (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
      fun y _ => ⟨hs, Set.mem_univ y⟩
    exact h.comp (contDiffOn_const.prodMk contDiffOn_id) hm
  have hdiff : ∀ y : Phase, DifferentiableAt ℝ (fun y : Phase => D.base.Φ 0 s y) y :=
    fun y => ((contDiffOn_univ.mp hcd).differentiable (by norm_num)) y
  have hG1 : HasFDerivAt (fun p : Phase × Phase => D.base.Φ 0 s p.1)
      ((fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) z).comp (ContinuousLinearMap.fst ℝ Phase Phase))
      (z, z') :=
    HasFDerivAt.comp (g := fun y : Phase => D.base.Φ 0 s y) (f := Prod.fst) (z, z')
      (hdiff z).hasFDerivAt hasFDerivAt_fst
  have hG2 : HasFDerivAt (fun p : Phase × Phase => D.base.Φ 0 s p.2)
      ((fderiv ℝ (fun y : Phase => D.base.Φ 0 s y) z').comp (ContinuousLinearMap.snd ℝ Phase Phase))
      (z, z') :=
    HasFDerivAt.comp (g := fun y : Phase => D.base.Φ 0 s y) (f := Prod.snd) (z, z')
      (hdiff z').hasFDerivAt hasFDerivAt_snd
  have hG := hG1.prodMk hG2
  have hP : HasFDerivAt (fun q : Phase × Phase => D.Pkernel s t q.1 q.2)
      (fderiv ℝ (fun q : Phase × Phase => D.Pkernel s t q.1 q.2)
        (D.base.Φ 0 s z, D.base.Φ 0 s z')) (D.base.Φ 0 s z, D.base.Φ 0 s z') :=
    ((D.phase_contDiff s hs t ht).differentiable (by norm_num) _).hasFDerivAt
  have hc := hP.comp (z, z') hG
  have e : (fun p : Phase × Phase => backwardPhysicalKernel D s t p.1 p.2) =
      (fun q : Phase × Phase => D.Pkernel s t q.1 q.2) ∘
        (fun p : Phase × Phase => (D.base.Φ 0 s p.1, D.base.Φ 0 s p.2)) := rfl
  rw [e, hc.fderiv]
  simp

/-- First-slot derivative of a differentiable phase-pair function. -/
theorem bi_fderiv_fst {Qu : Phase × Phase → ℝ} (hQ : Differentiable ℝ Qu) (z z' u : Phase) :
    fderiv ℝ Qu (z, z') (u, 0) = fderiv ℝ (fun w : Phase => Qu (w, z')) z u := by
  have hl : HasFDerivAt (fun w : Phase => (w, z')) ((ContinuousLinearMap.id ℝ Phase).prod 0) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const z' z)
  have h := ((hQ (z, z')).hasFDerivAt.comp z hl).fderiv
  have e : (fun w : Phase => Qu (w, z')) = Qu ∘ (fun w => (w, z')) := rfl
  rw [e, h]
  simp

/-- Second-slot derivative of a differentiable phase-pair function. -/
theorem bi_fderiv_snd {Qu : Phase × Phase → ℝ} (hQ : Differentiable ℝ Qu) (z z' u : Phase) :
    fderiv ℝ Qu (z, z') (0, u) = fderiv ℝ (fun w : Phase => Qu (z, w)) z' u := by
  have hl : HasFDerivAt (fun w : Phase => (z, w)) ((0 : Phase →L[ℝ] Phase).prod
      (ContinuousLinearMap.id ℝ Phase)) z' :=
    (hasFDerivAt_const z z').prodMk (hasFDerivAt_id z')
  have h := ((hQ (z, z')).hasFDerivAt.comp z' hl).fderiv
  have e : (fun w : Phase => Qu (z, w)) = Qu ∘ (fun w => (z, w)) := rfl
  rw [e, h]
  simp

/-- The velocity gradient kernel represents the phase derivative of a symmetric `C¹` kernel
in the directions `(0, a)`, `(0, b)`. -/
theorem bi_grad_phys {Q : Phase → Phase → ℝ} (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hsym : ∀ z z' : Phase, Q z z' = Q z' z) (z z' : Phase) (a b : Pos) :
    fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (z, z') ((0, a), (0, b)) =
      inner ℝ (beG Q z z') a + inner ℝ (beG Q z' z) b := by
  have hd : Differentiable ℝ (fun p : Phase × Phase => Q p.1 p.2) := hQ.differentiable (by norm_num)
  have hF : Differentiable ℝ (fun x : Phase => Q x z') :=
    hd.comp (differentiable_id.prodMk (differentiable_const z'))
  have hF2 : Differentiable ℝ (fun x : Phase => Q x z) :=
    hd.comp (differentiable_id.prodMk (differentiable_const z))
  rw [show (((0 : Pos), a), ((0 : Pos), b)) = (((0 : Pos), a), (0 : Phase)) + ((0 : Phase),
    ((0 : Pos), b)) by simp, map_add, bi_fderiv_fst hd, bi_fderiv_snd hd]
  have h1 : inner ℝ (beG Q z z') a = fderiv ℝ (fun x : Phase => Q x z') z (0, a) := by
    unfold beG
    rw [be_inner_gradient, be_fderiv_slice (F := fun x : Phase => Q x z') hF z.1 z.2 a]
  have h2 : inner ℝ (beG Q z' z) b = fderiv ℝ (fun x : Phase => Q x z) z' (0, b) := by
    unfold beG
    rw [be_inner_gradient, be_fderiv_slice (F := fun x : Phase => Q x z) hF2 z'.1 z'.2 b]
  rw [h1, h2]
  have e : (fun x : Phase => Q z x) = (fun x : Phase => Q x z) := funext fun x => hsym z x
  simp only [e]

end RieszChaos.Proofs
