module

public import RieszChaos.ProofsB.IndFTail4

@[expose] public section

/-!
# IndF tail, part 5: the `μ⊗μ` bound, measurability, and `indf_tail`

* `indf_Q_lintegral`: `∫∫ ofReal |Q_R| ≤ ofReal(2B) · 2 M ∫a_R`.
* `indf_Q_meas`: the tail kernel is measurable on the phase product.
* `indf_tail`: `∃ K ≥ 0`, for all `R > 0`, `s ∈ [0,T]`, `N`: `B_N(Q_R)` is integrable under the
  product law and `E|B_N(Q_R)| ≤ N K R^{3-α}`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

theorem indf_Q_lintegral {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B)
    (M : ENNReal) (hM : M ≠ ⊤) (hMb : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) ≤ M)
    (hAfin : ∫⁻ u : Pos, indfA α R u ≠ ⊤) :
    ∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal
        |bKernel (linearisedKernel α f) s z w - bKernel (regularisedLinearisedKernel α χ R f) s z w|
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
      ≤ ENNReal.ofReal (2 * B) * (2 * (M * ∫⁻ u : Pos, indfA α R u)) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  set A := ∫⁻ u : Pos, indfA α R u with hA
  set c := (M * A).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hMA : ENNReal.ofReal c = M * A := ENNReal.ofReal_toReal (ENNReal.mul_ne_top hM hAfin)
  have hanot : ∀ u : Pos, indfA α R u ≠ ⊤ := fun u => by
    unfold indfA; exact ENNReal.ofReal_ne_top
  have hpt : ∀ z w : Phase, ENNReal.ofReal
      |bKernel (linearisedKernel α f) s z w - bKernel (regularisedLinearisedKernel α χ R f) s z w|
      ≤ ENNReal.ofReal (2 * B) * (indfA α R (position z - position w) + ENNReal.ofReal c) := by
    intro z w
    have h1 := indf_Q_pointwise hα hbase hframe hχ hR hs hB0 hB M hM hMb hAfin z w
    calc ENNReal.ofReal
          |bKernel (linearisedKernel α f) s z w - bKernel (regularisedLinearisedKernel α χ R f) s z w|
        ≤ ENNReal.ofReal (2 * B * ((indfA α R (position z - position w)).toReal + c)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (2 * B) * (ENNReal.ofReal (indfA α R (position z - position w)).toReal +
            ENNReal.ofReal c) := by
          rw [ENNReal.ofReal_mul (by linarith [hB0] : (0:ℝ) ≤ 2 * B),
            ENNReal.ofReal_add ENNReal.toReal_nonneg hc0]
      _ = ENNReal.ofReal (2 * B) * (indfA α R (position z - position w) + ENNReal.ofReal c) := by
          rw [ENNReal.ofReal_toReal (hanot _)]
  have hconst : ENNReal.ofReal (2 * B) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hinner : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (2 * B) *
      (indfA α R (position z - position w) + ENNReal.ofReal c) ∂(vlasovMeasure f s)
      ≤ ENNReal.ofReal (2 * B) * (2 * (M * A)) := by
    intro z
    rw [lintegral_const_mul' _ _ hconst, lintegral_add_right _ measurable_const, lintegral_const,
      measure_univ, mul_one]
    refine mul_le_mul' le_rfl ?_
    have h : ∫⁻ w : Phase, indfA α R (position z - position w) ∂(vlasovMeasure f s) ≤ M * A :=
      indf_inner_bound hbase hframe hs M hM hMb R (position z)
    calc ∫⁻ w : Phase, indfA α R (position z - position w) ∂(vlasovMeasure f s) +
          ENNReal.ofReal c
        ≤ M * A + M * A := add_le_add h (le_of_eq hMA)
      _ = 2 * (M * A) := by ring
  calc ∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal
        |bKernel (linearisedKernel α f) s z w - bKernel (regularisedLinearisedKernel α χ R f) s z w|
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
      ≤ ∫⁻ _z : Phase, ENNReal.ofReal (2 * B) * (2 * (M * A)) ∂(vlasovMeasure f s) :=
        lintegral_mono fun z => (lintegral_mono fun w => hpt z w).trans (hinner z)
    _ = ENNReal.ofReal (2 * B) * (2 * (M * A)) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Measurability of the tail kernel on the product of phase spaces. -/
theorem indf_Q_meas {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase =>
      bKernel (linearisedKernel α f) s p.1 p.2 - bKernel (regularisedLinearisedKernel α χ R f) s p.1 p.2) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hHm : Measurable (indfH α χ R) := (indf_reg_kernel_meas hχ hR).sub (indd_kernel_meas α)
  have hF : StronglyMeasurable (fun q : Pos × Phase => indfH α χ R (q.1 - position q.2)) :=
    (hHm.comp (measurable_fst.sub (measurable_fst.comp measurable_snd))).stronglyMeasurable
  have hPsim : Measurable (indfPsi α χ R f s) := hF.integral_prod_right.measurable
  have hpos1 : Measurable (fun p : Phase × Phase => position p.1) := measurable_fst.comp measurable_fst
  have hpos2 : Measurable (fun p : Phase × Phase => position p.2) := measurable_fst.comp measurable_snd
  have hψ : Measurable (velocityScore f s) := (indf_score_cont hbase hs).measurable
  have heq : (fun p : Phase × Phase =>
      bKernel (linearisedKernel α f) s p.1 p.2 - bKernel (regularisedLinearisedKernel α χ R f) s p.1 p.2) =
      fun p : Phase × Phase =>
        ⟪velocityScore f s p.1, -indfH α χ R (position p.1 - position p.2) +
          indfPsi α χ R f s (position p.1)⟫_ℝ +
        ⟪velocityScore f s p.2, -indfH α χ R (position p.2 - position p.1) +
          indfPsi α χ R f s (position p.2)⟫_ℝ := by
    funext p
    rw [indf_Q_split p.1 p.2, indf_L_diff hα hbase hframe hχ hR hs p.1 p.2,
      indf_L_diff hα hbase hframe hχ hR hs p.2 p.1]
  rw [heq]
  refine Measurable.add ?_ ?_
  · exact (hψ.comp measurable_fst).inner
      (((hHm.comp (hpos1.sub hpos2)).neg).add (hPsim.comp hpos1))
  · exact (hψ.comp measurable_snd).inner
      (((hHm.comp (hpos2.sub hpos1)).neg).add (hPsim.comp hpos2))

/-- **The tail estimate.** Uniform in `s ∈ [0,T]` and `N`, for `R > 0`:
`B_N(b_s - b_s^R)` is integrable under the product law, and its `L¹` norm is at most
`N K R^{3-α}`. -/
theorem indf_tail {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 < R → ∀ s ∈ profileTimeInterval T, ∀ N : ℕ,
      Integrable (fun Z : Config N => pairKernelAverage
          (fun z z' => bKernel (linearisedKernel α f) s z z' -
            bKernel (regularisedLinearisedKernel α χ R f) s z z') Z) (productLaw f s N) ∧
      configL1Norm f s (fun Z : Config N => pairKernelAverage
          (fun z z' => bKernel (linearisedKernel α f) s z z' -
            bKernel (regularisedLinearisedKernel α χ R f) s z z') Z) ≤
        (N : ℝ) * (K * R ^ (3 - α)) := by
  obtain ⟨M, hM, hMb⟩ := inddb_spatial_unif hbase
  obtain ⟨B, hB0, _, _, hB, _⟩ := shl_score_facts hbase
  obtain ⟨C, hC0, hC⟩ := indf_ball_bound (α := α) hα.lt_three
  set Mr := M.toReal with hMr_def
  have hMr0 : 0 ≤ Mr := ENNReal.toReal_nonneg
  have hMeq : M = ENNReal.ofReal Mr := (ENNReal.ofReal_toReal hM).symm
  set K := 4 * B * Mr * C * (2 : ℝ) ^ (3 - α) with hK_def
  have hK0 : 0 ≤ K := by
    rw [hK_def]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (3 - α) := Real.rpow_nonneg (by norm_num) _
    have h4 : 0 ≤ 4 * B := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg h4 hMr0) hC0) h2
  refine ⟨K, hK0, fun R hR s hs N => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  have hAfin : ∫⁻ u : Pos, indfA α R u ≠ ⊤ := by
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC R hR)
  have hbnd := indf_Q_lintegral hα hbase hframe hχ hR hs hB0 (fun z => hB s hs z) M hM
    (hMb s hs) hAfin
  have hA : ∫⁻ u : Pos, indfA α R u ≤ ENNReal.ofReal (C * (2 * R) ^ (3 - α)) := hC R hR
  have hMA : M * ∫⁻ u : Pos, indfA α R u ≤
      ENNReal.ofReal Mr * ENNReal.ofReal (C * (2 * R) ^ (3 - α)) :=
    mul_le_mul' (le_of_eq hMeq) hA
  have hI : (∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal
        |bKernel (linearisedKernel α f) s z w - bKernel (regularisedLinearisedKernel α χ R f) s z w|
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≤
      ENNReal.ofReal (K * R ^ (3 - α)) := by
    refine hbnd.trans ?_
    have hB2 : (0 : ℝ) ≤ 2 * B := by linarith
    have hX : 0 ≤ C * (2 * R) ^ (3 - α) := mul_nonneg hC0 (Real.rpow_nonneg (by linarith) _)
    calc ENNReal.ofReal (2 * B) * (2 * (M * ∫⁻ u : Pos, indfA α R u))
        ≤ ENNReal.ofReal (2 * B) * (2 * (ENNReal.ofReal Mr * ENNReal.ofReal
            (C * (2 * R) ^ (3 - α)))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hMA)
      _ = ENNReal.ofReal (2 * B) * ENNReal.ofReal (2 * (Mr * (C * (2 * R) ^ (3 - α)))) := by
          congr 1
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_mul hMr0]
      _ = ENNReal.ofReal (K * R ^ (3 - α)) := by
          rw [← ENNReal.ofReal_mul hB2]
          congr 1
          rw [hK_def, Real.mul_rpow (by norm_num) hR.le]
          ring
  have hfin : (∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal
        |bKernel (linearisedKernel α f) s z w - bKernel (regularisedLinearisedKernel α χ R f) s z w|
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI
  have hpa := indf_pairAvg_L1 (f := f) (s := s) (N := N)
    (fun z z' => bKernel (linearisedKernel α f) s z z' -
      bKernel (regularisedLinearisedKernel α χ R f) s z z')
    (indf_Q_meas hα hbase hframe hχ hR hs) hfin
  have hK_nn : 0 ≤ K * R ^ (3 - α) := mul_nonneg hK0 (Real.rpow_nonneg hR.le _)
  have hI' : (∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal
        |bKernel (linearisedKernel α f) s z w - bKernel (regularisedLinearisedKernel α χ R f) s z w|
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)).toReal ≤ K * R ^ (3 - α) :=
    ENNReal.toReal_le_of_le_ofReal hK_nn hI
  refine ⟨hpa.1, ?_⟩
  unfold configL1Norm
  exact hpa.2.trans (mul_le_mul_of_nonneg_left hI' (Nat.cast_nonneg N))

end RieszChaos.ProofsB
