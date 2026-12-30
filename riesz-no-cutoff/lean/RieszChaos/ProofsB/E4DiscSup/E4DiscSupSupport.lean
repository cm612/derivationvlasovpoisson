module

public import RieszChaos.ProofsB.M3QuadMeasurable
public import RieszChaos.ProofsB.ECDiscardedQuadratic
public import RieszChaos.ProofsB.E4Free.E4FreeCompIdentityA
public import RieszChaos.ProofsB.E3.RowPkernel
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

set_option maxHeartbeats 790000 in
/-- Measurability of a left section of a measurable kernel. -/
lemma measurable_slice_left {Q : Phase → Phase → ℝ}
    (hQ : Measurable (fun p : Phase × Phase => Q p.1 p.2)) (w : Phase) :
    Measurable (fun u : Phase => Q u w) := by
  have h2 : Measurable (fun u : Phase => (u, w)) :=
    measurable_id.prodMk (measurable_const : Measurable fun _ : Phase => w)
  have h3 := hQ.comp h2
  convert h3 using 2
  rfl

set_option maxHeartbeats 790000 in
/-- Measurability of a right section of a measurable kernel. -/
lemma measurable_slice_right {Q : Phase → Phase → ℝ}
    (hQ : Measurable (fun p : Phase × Phase => Q p.1 p.2)) (w : Phase) :
    Measurable (fun v : Phase => Q w v) := by
  have h2 : Measurable (fun v : Phase => (w, v)) :=
    (measurable_const : Measurable fun _ : Phase => w).prodMk measurable_id
  have h3 := hQ.comp h2
  convert h3 using 2
  rfl

set_option maxHeartbeats 790000 in
/-- Row `L¹` bound against `f_s dz` for `Qdisc = T_s - T_s^a`. -/
lemma lintegral_linearisedKernel_full_cutoff_diff_row_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s a Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (u : Phase) :
    (∫⁻ v : Phase, ENNReal.ofReal
        |linearisedKernel 2 f s u v - regularisedLinearisedKernel 2 χ a f s u v|
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR a))) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 hΦ hs
  let c : ℝ := Cρ * tailBallR a
  have hc0 : 0 ≤ c := mul_nonneg hCρ0 (tailBallR_nonneg a)
  have hpt : ∀ v : Phase, ENNReal.ofReal
        |linearisedKernel 2 f s u v - regularisedLinearisedKernel 2 χ a f s u v| ≤
      ENNReal.ofReal Bψ * (ENNReal.ofReal
          ‖rieszKernel 2 (position u - position v) -
            regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c) := by
    intro v
    have h := abs_linearisedKernel_full_cutoff_diff_le hf hχ hs ha hCρ0 hρb hBψ0 hψb u v
    calc ENNReal.ofReal |linearisedKernel 2 f s u v -
          regularisedLinearisedKernel 2 χ a f s u v|
        ≤ ENNReal.ofReal (Bψ * (‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖ + c)) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal Bψ * ENNReal.ofReal
            (‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖ + c) := by
          rw [ENNReal.ofReal_mul hBψ0]
      _ = ENNReal.ofReal Bψ * (ENNReal.ofReal
            ‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) hc0]
  have hmeasK : Measurable (fun v : Phase => ENNReal.ofReal
      ‖rieszKernel 2 (position u - position v) -
        regularisedKernel 2 χ a (position u - position v)‖) := by
    have h1 : Measurable (fun z : Phase => rieszKernel 2 (position u - position z)) :=
      (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
        ((measurable_const : Measurable fun _ : Phase => position u).sub
          (measurable_fst : Measurable fun z : Phase => position z))
    have h2 : Continuous (fun z : Phase => regularisedKernel 2 χ a (position u - position z)) :=
      (continuous_regularisedKernel_two hχ ha).comp
        ((continuous_const : Continuous fun _ : Phase => position u).sub
          continuous_fst)
    exact ENNReal.measurable_ofReal.comp (h1.sub h2.measurable).norm
  have hle := lintegral_mono (μ := vlasovMeasure f s) hpt
  have hsplit : (∫⁻ v : Phase, ENNReal.ofReal Bψ *
      (ENNReal.ofReal ‖rieszKernel 2 (position u - position v) -
          regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c)
      ∂(vlasovMeasure f s)) =
      ENNReal.ofReal Bψ *
        ((∫⁻ v : Phase, ENNReal.ofReal
            ‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖
            ∂(vlasovMeasure f s)) + ENNReal.ofReal c) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_add_left hmeasK (fun _ => ENNReal.ofReal c)]
    rw [lintegral_const, measure_univ, mul_one]
  have hKbound := lintegral_full_rieszKernel_cutoff_diff_mu_left hf hχ hs ha hCρ0 hρb hρint
    (position u)
  have hsum : (∫⁻ v : Phase, ENNReal.ofReal Bψ *
      (ENNReal.ofReal ‖rieszKernel 2 (position u - position v) -
          regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c)
      ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (2 * (Bψ * c)) := by
    rw [hsplit]
    have hinner : (∫⁻ v : Phase, ENNReal.ofReal
          ‖rieszKernel 2 (position u - position v) -
            regularisedKernel 2 χ a (position u - position v)‖
          ∂(vlasovMeasure f s)) + ENNReal.ofReal c ≤
        ENNReal.ofReal c + ENNReal.ofReal c :=
      add_le_add hKbound le_rfl
    refine (mul_le_mul_of_nonneg_left hinner zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_add hc0 hc0, ← ENNReal.ofReal_mul hBψ0]
    congr 1
    ring
  exact hle.trans hsum

set_option maxHeartbeats 790000 in
/-- ENNReal row bound for `Qdisc` on `f_s dz`. -/
lemma lintegral_exactCoulomb_Qdisc_row_le {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {Cρ Bψ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (u : Phase) :
    (∫⁻ v : Phase, ENNReal.ofReal
        |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s u v|
        ∂(vlasovMeasure f s)) ≤
      ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  simpa [exactCoulombBackwardQDiscarded] using
    lintegral_linearisedKernel_full_cutoff_diff_row_le hf hT0 D.frame hχ hs ha
      hCρ0 hρb hBψ0 hψb hρint u

/-! ## Compositions against a bounded kernel or a column-`L¹` kernel -/

set_option maxHeartbeats 790000 in
/-- Pointwise bound of `P Q` from a sup bound on `P` and a column `L¹`
bound on `Q`. -/
lemma abs_kernelComposition_le_of_lintegral_col {μ : Measure Phase}
    [IsProbabilityMeasure μ] {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂μ) ≤ ENNReal.ofReal CQ)
    (z z' : Phase) :
    |kernelComposition μ P Q z z'| ≤ CP * CQ := by
  have hQmeas_q : Measurable (fun w : Phase => Q w z') := by
    have h := hQm.comp ((measurable_id : Measurable fun w : Phase => w).prodMk
      (measurable_const : Measurable fun _ : Phase => z'))
    exact h
  have hQint_abs : Integrable (fun w : Phase => |Q w z'|) μ := by
    have hq : Integrable (fun w : Phase => Q w z') μ :=
      integrable_of_lintegral_ofReal_le hQmeas_q hCQ0 (by simpa using hQcol z')
    exact hq.abs
  have hQint' : Integrable (fun w : Phase => Q w z') μ :=
    integrable_of_lintegral_ofReal_le hQmeas_q hCQ0 (by simpa using hQcol z')
  have hPsec : Measurable (fun w : Phase => P z w) :=
    hPm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
  have hprod_int : Integrable (fun w : Phase => P z w * Q w z') μ := by
    have htmp := hQint'.bdd_mul hPsec.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hPb z w)
    simpa [mul_comm] using htmp
  have hstep : |kernelComposition μ P Q z z'| ≤
      ∫ w : Phase, |P z w * Q w z'| ∂μ := by
    unfold kernelComposition
    exact abs_integral_le_integral_abs
  have hmono : (∫ w : Phase, |P z w * Q w z'| ∂μ) ≤
      ∫ w : Phase, CP * |Q w z'| ∂μ := by
    refine integral_mono hprod_int.abs (hQint_abs.const_mul CP) fun w => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hPb z w) (abs_nonneg _)
  have hconst : (∫ w : Phase, CP * |Q w z'| ∂μ) = CP * ∫ w : Phase, |Q w z'| ∂μ :=
    integral_const_mul _ _
  have hQreal : (∫ w : Phase, |Q w z'| ∂μ) ≤ CQ := by
    have hof : ENNReal.ofReal (∫ w : Phase, |Q w z'| ∂μ) =
        ∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hQint_abs
        (Filter.Eventually.of_forall fun w => abs_nonneg _)
    have hcolz := hQcol z'
    rw [← hof] at hcolz
    exact (ENNReal.ofReal_le_ofReal_iff hCQ0).mp hcolz
  calc |kernelComposition μ P Q z z'|
      ≤ ∫ w : Phase, |P z w * Q w z'| ∂μ := hstep
    _ ≤ ∫ w : Phase, CP * |Q w z'| ∂μ := hmono
    _ = CP * ∫ w : Phase, |Q w z'| ∂μ := hconst
    _ ≤ CP * CQ := mul_le_mul_of_nonneg_left hQreal hCP0

set_option maxHeartbeats 790000 in
/-- Pointwise bound of `R Q` from a row `L¹` bound on `R` and a sup bound on
`Q`. -/
lemma abs_kernelComposition_le_of_lintegral_row {μ : Measure Phase}
    [IsProbabilityMeasure μ] {R Q : Phase → Phase → ℝ}
    (hRm : Measurable (Function.uncurry R)) (hQm : Measurable (Function.uncurry Q))
    {CR CQ : ℝ} (hCR0 : 0 ≤ CR) (hCQ0 : 0 ≤ CQ)
    (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (hRrow : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |R z w| ∂μ) ≤ ENNReal.ofReal CR)
    (z z' : Phase) :
    |kernelComposition μ R Q z z'| ≤ CR * CQ := by
  have hRmeas_slice : Measurable (fun w : Phase => R z w) := by
    exact hRm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk
      (measurable_id : Measurable fun w : Phase => w))
  have hRint_abs : Integrable (fun w : Phase => |R z w|) μ := by
    have hr : Integrable (fun w : Phase => R z w) μ :=
      integrable_of_lintegral_ofReal_le hRmeas_slice hCR0 (by simpa using hRrow z)
    exact hr.abs
  have hRint' : Integrable (fun w : Phase => R z w) μ :=
    integrable_of_lintegral_ofReal_le hRmeas_slice hCR0 (by simpa using hRrow z)
  have hQsec : Measurable (fun w : Phase => Q w z') :=
    hQm.comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : Phase => z'))
  have hprod_int : Integrable (fun w : Phase => R z w * Q w z') μ := by
    have htmp := hRint'.bdd_mul hQsec.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hQb w z')
    simpa [mul_comm] using htmp
  have hstep : |kernelComposition μ R Q z z'| ≤
      ∫ w : Phase, |R z w * Q w z'| ∂μ := by
    unfold kernelComposition
    exact abs_integral_le_integral_abs
  have hmono : (∫ w : Phase, |R z w * Q w z'| ∂μ) ≤
      ∫ w : Phase, |R z w| * CQ ∂μ := by
    refine integral_mono hprod_int.abs (hRint_abs.mul_const CQ) fun w => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hQb w z') (abs_nonneg _)
  have hconst : (∫ w : Phase, |R z w| * CQ ∂μ) = (∫ w : Phase, |R z w| ∂μ) * CQ :=
    integral_mul_const _ _
  have hRreal : (∫ w : Phase, |R z w| ∂μ) ≤ CR := by
    have hof : ENNReal.ofReal (∫ w : Phase, |R z w| ∂μ) =
        ∫⁻ w : Phase, ENNReal.ofReal |R z w| ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hRint_abs
        (Filter.Eventually.of_forall fun w => abs_nonneg _)
    have hrowz := hRrow z
    rw [← hof] at hrowz
    exact (ENNReal.ofReal_le_ofReal_iff hCR0).mp hrowz
  calc |kernelComposition μ R Q z z'|
      ≤ ∫ w : Phase, |R z w * Q w z'| ∂μ := hstep
    _ ≤ ∫ w : Phase, |R z w| * CQ ∂μ := hmono
    _ = (∫ w : Phase, |R z w| ∂μ) * CQ := hconst
    _ ≤ CR * CQ := mul_le_mul_of_nonneg_right hRreal hCQ0

set_option maxHeartbeats 790000 in
/-- Pullback of a kernel composition under the Vlasov frame, with a bounded
left factor and a column-`L¹` right factor. -/
lemma kernelComposition_pullback_of_col {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) {P Q : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hCQ0 : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP)
    (hQcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂(vlasovMeasure f 0)) ≤
        ENNReal.ofReal CQ)
    (z z' : Phase) :
    kernelComposition (vlasovMeasure f s)
        (fun w w' => P (D.Φ 0 s w) (D.Φ 0 s w'))
        (fun w w' => Q (D.Φ 0 s w) (D.Φ 0 s w')) z z' =
      kernelComposition (vlasovMeasure f 0) P Q (D.Φ 0 s z) (D.Φ 0 s z') := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hmpf := D.frame.pushes_measure s hs
  have hemp : MeasurableEmbedding (D.Φ s 0) := phi_forward_measurableEmbedding D hs
  let G : Phase → ℝ := fun w =>
    P (D.Φ 0 s z) (D.Φ 0 s w) * Q (D.Φ 0 s w) (D.Φ 0 s z')
  have hG_eq : kernelComposition (vlasovMeasure f s)
        (fun w w' => P (D.Φ 0 s w) (D.Φ 0 s w'))
        (fun w w' => Q (D.Φ 0 s w) (D.Φ 0 s w')) z z' =
      ∫ w : Phase, G w ∂(vlasovMeasure f s) := rfl
  rw [hG_eq]
  have hsub := hmpf.integral_comp hemp G
  rw [← hsub]
  congr 1
  funext ω
  simp only [G]
  rw [phi_backward_phi_forward D hs ω]

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

open RieszChaos RieszChaos.Proofs

set_option maxHeartbeats 790000 in
/-- Fully general pullback identity for kernel compositions along the
measure-preserving characteristic `Φ s 0`. -/
lemma kernelComposition_pullback_gen {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) {P Q : Phase → Phase → ℝ} (z z' : Phase) :
    kernelComposition (vlasovMeasure f s)
        (fun w w' => P (D.Φ 0 s w) (D.Φ 0 s w'))
        (fun w w' => Q (D.Φ 0 s w) (D.Φ 0 s w')) z z' =
      kernelComposition (vlasovMeasure f 0) P Q (D.Φ 0 s z) (D.Φ 0 s z') := by
  have hmpf := D.frame.pushes_measure s hs
  have hemp : MeasurableEmbedding (D.Φ s 0) := phi_forward_measurableEmbedding D hs
  let G : Phase → ℝ := fun w =>
    P (D.Φ 0 s z) (D.Φ 0 s w) * Q (D.Φ 0 s w) (D.Φ 0 s z')
  have hG_eq : kernelComposition (vlasovMeasure f s)
        (fun w w' => P (D.Φ 0 s w) (D.Φ 0 s w'))
        (fun w w' => Q (D.Φ 0 s w) (D.Φ 0 s w')) z z' =
      ∫ w : Phase, G w ∂(vlasovMeasure f s) := rfl
  rw [hG_eq]
  have hsub := hmpf.integral_comp hemp G
  rw [← hsub]
  congr 1
  funext ω
  simp only [G]
  rw [phi_backward_phi_forward D hs ω]

set_option maxHeartbeats 790000 in
/-- The fixed-frame discarded difference kernel `T_s - T_s^a`. -/
noncomputable def discardedDifferenceKernel {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s : ℝ) :
    Phase → Phase → ℝ :=
  fun z z' => pulledBackKernel 2 f D.Φ s z z' -
    regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'

set_option maxHeartbeats 790000 in
lemma discardedDifferenceKernel_eq_phys {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s : ℝ) (z z' : Phase) :
    discardedDifferenceKernel D N s z z' =
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s (D.Φ s 0 z) (D.Φ s 0 z') := by
  rfl

set_option maxHeartbeats 790000 in
lemma exactCoulombBackwardQDiscarded_eq_pullback {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (N : ℕ) (z z' : Phase) :
    exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s z z' =
      discardedDifferenceKernel D N s (D.Φ 0 s z) (D.Φ 0 s z') := by
  unfold exactCoulombBackwardQDiscarded discardedDifferenceKernel
    pulledBackKernel regularisedPulledBackKernel
  rw [phi_forward_phi_backward D hs z, phi_forward_phi_backward D hs z']

set_option maxHeartbeats 790000 in
lemma measurable_discardedDifferenceKernel {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (discardedDifferenceKernel D N s)) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have ha : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
  exact measurable_pulledBackKernel_diff_soft hχ hf D.frame hs ha

set_option maxHeartbeats 790000 in
lemma measurable_exactCoulombBackwardQDiscarded {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Measurable (Function.uncurry
      (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s)) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have ha : 0 ≤ exactTruncationScale N := exactTruncationScale_nonneg N
  have h1 := measurable_linearisedKernel_soft hf hs
  have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha
  exact h1.sub h2

set_option maxHeartbeats 790000 in
/-- Column `L¹` bound for the fixed-frame discarded difference kernel. -/
lemma discardedDifferenceKernel_col_le {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {Cρ Bψ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (z' : Phase) :
    (∫⁻ z : Phase, ENNReal.ofReal
        |discardedDifferenceKernel D N s z z'|
        ∂(vlasovMeasure f 0)) ≤
      ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hT0 : 0 < T0 := D.base.hT0
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  let Q : Phase → Phase → ℝ := exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s
  have hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2) := by
    have h1 := measurable_linearisedKernel_soft hf hs
    have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs
      (exactTruncationScale_nonneg N)
    exact h1.sub h2
  have hf0 : Measurable (fun u : Phase => ENNReal.ofReal |Q u (D.Φ s 0 z')|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (measurable_slice_left hQm (D.Φ s 0 z')))
  have hcomp := (D.frame.pushes_measure s hs).lintegral_comp
    (f := fun u : Phase => ENNReal.ofReal |Q u (D.Φ s 0 z')|) hf0
  have hfun : (fun z : Phase => ENNReal.ofReal
        |discardedDifferenceKernel D N s z z'|) =
      fun z : Phase => ENNReal.ofReal |Q (D.Φ s 0 z) (D.Φ s 0 z')| := by
    funext z
    dsimp only [Q]
    rw [discardedDifferenceKernel_eq_phys]
  calc (∫⁻ z : Phase, ENNReal.ofReal
        |discardedDifferenceKernel D N s z z'|
        ∂(vlasovMeasure f 0))
      = ∫⁻ z : Phase, ENNReal.ofReal |Q (D.Φ s 0 z) (D.Φ s 0 z')|
          ∂(vlasovMeasure f 0) := by rw [hfun]
    _ = ∫⁻ u : Phase, ENNReal.ofReal |Q u (D.Φ s 0 z')|
          ∂(vlasovMeasure f s) := hcomp
    _ = (∫⁻ u : Phase, ENNReal.ofReal
          |linearisedKernel 2 f s u (D.Φ s 0 z') -
            regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s u
              (D.Φ s 0 z')|
          ∂(vlasovMeasure f s)) := by
        apply lintegral_congr
        intro u
        dsimp only [Q]
        rfl
    _ ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) :=
        lintegral_linearisedKernel_full_cutoff_diff_col_le hf hT0 D.frame hχ
          hs ha hCρ0 hρb hBψ0 hψb hρint (D.Φ s 0 z')

end RieszChaos.ProofsB
