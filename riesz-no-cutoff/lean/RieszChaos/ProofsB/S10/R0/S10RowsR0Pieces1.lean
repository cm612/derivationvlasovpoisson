module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Algebra
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Marg

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Core `lintegral` bound for one distinct triple -/

lemma lintegral_kernel_true_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    (hframe : IsVlasovFrame α T f flow.Φ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (z : Phase) {Kf : ℝ}
    (hJf : ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z'
          ∂(vlasovMeasure f s) ≤ Kf) :
    ∫⁻ z' : Phase, ENNReal.ofReal
        (predictionJKernel row N lval flow.Φ s z z')
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kf := by
  calc ∫⁻ z' : Phase, ENNReal.ofReal
        (predictionJKernel row N lval flow.Φ s z z') ∂(vlasovMeasure f s)
      = ∫⁻ z' : Phase, ENNReal.ofReal
          (predictionJKernelOffDiag row N lval flow.Φ s z z')
            ∂(vlasovMeasure f s) := by
        apply lintegral_congr_ae
        filter_upwards [vlasovMeasure_ae_ne f s z] with z' hz'
        simp [predictionJKernelOffDiag, hz']
    _ ≤ ENNReal.ofReal Kf :=
        lintegral_kernelOffDiag_le hframe hs row hrow hN hlval z hJf

set_option maxHeartbeats 700000 in
lemma lintegral_triple_J_D_le {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    {i j q : Fin N} (hij : i ≠ j) (hiq : i ≠ q) (hjq : j ≠ q)
    {CD CQ Kf : ℝ}
    (hCD : ∀ (Y W : Pos),
      ‖predictionQ α χ row N (signB row N) Y W - rieszKernel α Y‖ ≤
        CD * ‖rieszKernel α Y‖)
    (hQ : ∀ ξ : Phase, ∫ z : Phase,
        ‖predictionQ α χ row N (signB row N) (ξ.1 - z.1) (ξ.2 - z.2) -
          rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f s) ≤
        CQ * (signB row N) ^ (1 + (row.d : ℝ)))
    (hJf : ∀ z : Phase, ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z'
          ∂(vlasovMeasure f s) ≤ Kf)
    (hCQ0 : 0 ≤ CQ) (hKf0 : 0 ≤ Kf) :
    ∫⁻ Z : Config N, ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z i, Z j)) *
          predictionQSubKernelPair α χ row N (signB row N) (Z i, Z q))
        ∂(productLaw f s N) ≤
      ENNReal.ofReal ((1 / (N : ℝ)) * Kf *
        (CQ * (signB row N) ^ (1 + (row.d : ℝ)))) := by
  classical
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
  have hlpos_b : 0 < signB row N := signB_pos' row hN
  have hlh_b : signB row N ≤ signH row N := signB_le_signH row hrow hN
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hcoef0 : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hJpair : Measurable (predictionJKernelPair row N lval flow.Φ s) :=
    measurable_predictionJKernelPair flow s row N hN hlpos_l
  have hDpair : Measurable (predictionQSubKernelPair α χ row N (signB row N)) :=
    measurable_predictionQSubKernelPair hχ row N (signB row N)
  have hJ3 : Measurable (fun p : Phase × Phase × Phase =>
      predictionJKernelPair row N lval flow.Φ s (p.1, p.2.1)) := by
    have hp : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact hJpair.comp hp
  have hD3 : Measurable (fun p : Phase × Phase × Phase =>
      predictionQSubKernelPair α χ row N (signB row N) (p.1, p.2.2)) := by
    have hp : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact hDpair.comp hp
  let F : Phase → Phase → Phase → ENNReal := fun z w u => ENNReal.ofReal
    (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
      predictionQSubKernelPair α χ row N (signB row N) (z, u))
  have hF_meas : Measurable (fun p : Phase × Phase × Phase =>
      F p.1 p.2.1 p.2.2) := by
    have h3 : Measurable (fun p : Phase × Phase × Phase =>
        ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (p.1, p.2.1)) *
          predictionQSubKernelPair α χ row N (signB row N) (p.1, p.2.2)) :=
      (hJ3.const_mul (1 / (N : ℝ))).mul hD3
    exact ENNReal.measurable_ofReal.comp h3
  have hmarg := lintegral_triple_productLaw (f := f) (s := s) hij hiq hjq
    (fun z w u => ENNReal.ofReal
      (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
        predictionQSubKernelPair α χ row N (signB row N) (z, u))) hF_meas
  have hgoal_eq : (fun Z : Config N => ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z i, Z j)) *
          predictionQSubKernelPair α χ row N (signB row N) (Z i, Z q))) =
      fun Z : Config N =>
        (fun z w u => ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, u)))
          (Z i) (Z j) (Z q) := rfl
  rw [hgoal_eq, hmarg]
  have hinner : ∀ z : Phase,
      (∫⁻ w : Phase, ∫⁻ u : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, u))
            ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≤
        (ENNReal.ofReal ((1 / (N : ℝ)) * Kf)) *
          ENNReal.ofReal (CQ * (signB row N) ^ (1 + (row.d : ℝ))) := by
    intro z
    have hkerz : ∀ w : Phase,
        0 ≤ predictionJKernelPair row N lval flow.Φ s (z, w) := by
      intro w
      rw [predictionJKernelPair_apply]
      exact predictionJKernel_nonneg s row hN hlpos_l z w
    have hDz : ∀ u : Phase,
        0 ≤ predictionQSubKernelPair α χ row N (signB row N) (z, u) := by
      intro u
      rw [predictionQSubKernelPair_apply]
      exact norm_nonneg _
    have hker_raw : ∫⁻ w : Phase, ENNReal.ofReal
          (predictionJKernel row N lval flow.Φ s z w)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kf :=
      lintegral_kernel_true_le hframe hs row hrow hN hlval z (hJf z)
    have hker_bound : ∫⁻ w : Phase, ENNReal.ofReal
          ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w))
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal ((1 / (N : ℝ)) * Kf) := by
      have hcongr : (fun w : Phase => ENNReal.ofReal
            ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w))) =
          fun w : Phase => ENNReal.ofReal
            ((1 / (N : ℝ)) * predictionJKernel row N lval flow.Φ s z w) := by
        funext w
        rw [predictionJKernelPair_apply]
      rw [hcongr]
      have hcongr2 : (fun w : Phase => ENNReal.ofReal
            ((1 / (N : ℝ)) * predictionJKernel row N lval flow.Φ s z w)) =
          fun w : Phase => ENNReal.ofReal (1 / (N : ℝ)) *
            ENNReal.ofReal (predictionJKernel row N lval flow.Φ s z w) := by
        funext w
        rw [ENNReal.ofReal_mul hcoef0]
      rw [hcongr2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hle := mul_le_mul_right hker_raw (ENNReal.ofReal (1 / (N : ℝ)))
      rwa [← ENNReal.ofReal_mul hcoef0] at hle
    have hD_bound : ∫⁻ u : Phase, ENNReal.ofReal
          (predictionQSubKernelPair α χ row N (signB row N) (z, u))
          ∂(vlasovMeasure f s) ≤
        ENNReal.ofReal (CQ * (signB row N) ^ (1 + (row.d : ℝ))) := by
      have hcongr : (fun u : Phase => ENNReal.ofReal
            (predictionQSubKernelPair α χ row N (signB row N) (z, u))) =
          fun u : Phase => ENNReal.ofReal
            ‖predictionQ α χ row N (signB row N) (z.1 - u.1) (z.2 - u.2) -
              rieszKernel α (z.1 - u.1)‖ := by
        funext u
        rw [predictionQSubKernelPair_apply, norm_sub_rev]
        simp only [position, velocity]
      rw [hcongr]
      exact lintegral_predictionQ_sub_kernel_le (α := α) (T := T) (f := f)
        hbase hχ hrow hα hs hN hlpos_b hlh_b z (hQ z)
    have hinner_eq : (∫⁻ w : Phase, ∫⁻ u : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, u))
            ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) =
        (∫⁻ w : Phase, ENNReal.ofReal
            ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w))
            ∂(vlasovMeasure f s)) *
          (∫⁻ u : Phase, ENNReal.ofReal
            (predictionQSubKernelPair α χ row N (signB row N) (z, u))
            ∂(vlasovMeasure f s)) := by
      have hstep1 : ∀ w : Phase,
          (∫⁻ u : Phase, ENNReal.ofReal
              (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
                predictionQSubKernelPair α χ row N (signB row N) (z, u))
                ∂(vlasovMeasure f s)) =
          ENNReal.ofReal ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            (∫⁻ u : Phase, ENNReal.ofReal
              (predictionQSubKernelPair α χ row N (signB row N) (z, u))
              ∂(vlasovMeasure f s)) := by
        intro w
        have hA : 0 ≤ (1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w) :=
          mul_nonneg hcoef0 (hkerz w)
        have hcongr : (fun u : Phase => ENNReal.ofReal
              (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
                predictionQSubKernelPair α χ row N (signB row N) (z, u))) =
            fun u : Phase => ENNReal.ofReal
                ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
              ENNReal.ofReal (predictionQSubKernelPair α χ row N (signB row N) (z, u)) := by
          funext u
          rw [ENNReal.ofReal_mul hA]
        rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [hstep1]
      have hDfin : (∫⁻ u : Phase, ENNReal.ofReal
          (predictionQSubKernelPair α χ row N (signB row N) (z, u))
          ∂(vlasovMeasure f s)) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) hD_bound
      rw [lintegral_mul_const' _ _ hDfin]
    rw [hinner_eq]
    exact mul_le_mul' hker_bound hD_bound
  calc (∫⁻ z : Phase,
        ∫⁻ w : Phase, ∫⁻ u : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, u))
            ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ∂(vlasovMeasure f s))
      ≤ ∫⁻ _z : Phase,
          (ENNReal.ofReal ((1 / (N : ℝ)) * Kf)) *
            ENNReal.ofReal (CQ * (signB row N) ^ (1 + (row.d : ℝ)))
          ∂(vlasovMeasure f s) := lintegral_mono hinner
    _ = ENNReal.ofReal ((1 / (N : ℝ)) * Kf) *
          ENNReal.ofReal (CQ * (signB row N) ^ (1 + (row.d : ℝ))) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal ((1 / (N : ℝ)) * Kf *
          (CQ * (signB row N) ^ (1 + (row.d : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hcoef0 hKf0)]

set_option maxHeartbeats 700000 in
lemma lintegral_pair_J_D_le {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    {k q : Fin N} (hkq : k ≠ q)
    {CD Kw : ℝ} (hCD0 : 0 ≤ CD) (hKw0 : 0 ≤ Kw)
    (hCD : ∀ (Y W : Pos),
      ‖predictionQ α χ row N (signB row N) Y W - rieszKernel α Y‖ ≤
        CD * ‖rieszKernel α Y‖)
    (hJw : ∀ z : Phase, ∀ ζ : Pos, ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) ≤ Kw) :
    ∫⁻ Z : Config N, ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z q)) *
          predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q))
        ∂(productLaw f s N) ≤
      ENNReal.ofReal ((1 / (N : ℝ)) * CD * Kw) := by
  classical
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe (profileTimeInterval_subset hs)
  have hlpos_b : 0 < signB row N := signB_pos' row hN
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hcoef0 : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hJpair : Measurable (predictionJKernelPair row N lval flow.Φ s) :=
    measurable_predictionJKernelPair flow s row N hN hlpos_l
  have hDpair : Measurable (predictionQSubKernelPair α χ row N (signB row N)) :=
    measurable_predictionQSubKernelPair hχ row N (signB row N)
  have hpair3 : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s p) *
          predictionQSubKernelPair α χ row N (signB row N) p)) := by
    have h3 : Measurable (fun p : Phase × Phase =>
        ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s p) *
          predictionQSubKernelPair α χ row N (signB row N) p) :=
      (hJpair.const_mul (1 / (N : ℝ))).mul hDpair
    exact ENNReal.measurable_ofReal.comp h3
  have hmarg := lintegral_pair_productLaw (f := f) (s := s) hkq
    (fun z w => ENNReal.ofReal
      (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
        predictionQSubKernelPair α χ row N (signB row N) (z, w)))
    (by
      have hfun : (fun p : Phase × Phase => ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s p) *
            predictionQSubKernelPair α χ row N (signB row N) p)) =
          fun p : Phase × Phase => ENNReal.ofReal
            (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (p.1, p.2)) *
              predictionQSubKernelPair α χ row N (signB row N) (p.1, p.2)) := rfl
      rw [hfun]
      exact hpair3)
  have hgoal_eq : (fun Z : Config N => ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z q)) *
          predictionQSubKernelPair α χ row N (signB row N) (Z k, Z q))) =
      fun Z : Config N =>
        (fun z w => ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, w)))
          (Z k) (Z q) := rfl
  rw [hgoal_eq, hmarg]
  have hinner : ∀ z : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, w))
          ∂(vlasovMeasure f s)) ≤
        ENNReal.ofReal ((1 / (N : ℝ)) * CD * Kw) := by
    intro z
    have hkerz : ∀ w : Phase,
        0 ≤ predictionJKernelPair row N lval flow.Φ s (z, w) := by
      intro w
      rw [predictionJKernelPair_apply]
      exact predictionJKernel_nonneg s row hN hlpos_l z w
    have hkerz' : ∀ w : Phase,
        0 ≤ predictionJKernelOffDiag row N lval flow.Φ s z w :=
      fun w => predictionJKernelOffDiag_nonneg s row hN hlpos_l z w
    have hJw_lin : ∫⁻ w : Phase, ENNReal.ofReal
          (predictionJKernelOffDiag row N lval flow.Φ s z w *
            ‖rieszKernel α (position w - position z)‖)
          ∂(vlasovMeasure f s) ≤ ENNReal.ofReal Kw :=
      lintegral_kernelOffDiag_mul_kernel_le hbase hframe hα hs row hrow hN hlval
        z (position z) (hJw z (position z))
    have hle_ae : ∀ᵐ w ∂(vlasovMeasure f s),
        ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, w)) ≤
          ENNReal.ofReal ((1 / (N : ℝ)) * CD) *
            ENNReal.ofReal
              (predictionJKernelOffDiag row N lval flow.Φ s z w *
                ‖rieszKernel α (position w - position z)‖) := by
      filter_upwards [vlasovMeasure_ae_ne f s z] with w hw
      have hkoff : predictionJKernelOffDiag row N lval flow.Φ s z w =
          predictionJKernel row N lval flow.Φ s z w := by
        simp [predictionJKernelOffDiag, hw]
      have hDle : predictionQSubKernelPair α χ row N (signB row N) (z, w) ≤
          CD * ‖rieszKernel α (position w - position z)‖ := by
        rw [predictionQSubKernelPair_apply, norm_sub_rev]
        have h := hCD (position z - position w) (velocity z - velocity w)
        rw [RieszChaos.Proofs.be_K_norm_comm α (position z) (position w)] at h
        exact h
      have hknonneg : 0 ≤ predictionJKernel row N lval flow.Φ s z w := by
        rw [← hkoff]
        exact hkerz' w
      have hkernnn : 0 ≤ ‖rieszKernel α (position w - position z)‖ := norm_nonneg _
      have hreal : ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, w) ≤
          ((1 / (N : ℝ)) * CD) *
            (predictionJKernelOffDiag row N lval flow.Φ s z w *
              ‖rieszKernel α (position w - position z)‖) := by
        rw [predictionJKernelPair_apply]
        have hleft : 0 ≤ (1 / (N : ℝ)) * predictionJKernel row N lval flow.Φ s z w :=
          mul_nonneg hcoef0 hknonneg
        have hmul := mul_le_mul_of_nonneg_left hDle hleft
        have hEq : ((1 / (N : ℝ)) * predictionJKernel row N lval flow.Φ s z w) *
              (CD * ‖rieszKernel α (position w - position z)‖) =
            ((1 / (N : ℝ)) * CD) *
              (predictionJKernelOffDiag row N lval flow.Φ s z w *
                ‖rieszKernel α (position w - position z)‖) := by
          rw [← hkoff]
          ring
        rw [hEq] at hmul
        exact hmul
      calc ENNReal.ofReal
            (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
              predictionQSubKernelPair α χ row N (signB row N) (z, w))
          ≤ ENNReal.ofReal
              (((1 / (N : ℝ)) * CD) *
                (predictionJKernelOffDiag row N lval flow.Φ s z w *
                  ‖rieszKernel α (position w - position z)‖)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal ((1 / (N : ℝ)) * CD) *
              ENNReal.ofReal
                (predictionJKernelOffDiag row N lval flow.Φ s z w *
                  ‖rieszKernel α (position w - position z)‖) :=
            ENNReal.ofReal_mul (mul_nonneg hcoef0 hCD0)
    calc (∫⁻ w : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            predictionQSubKernelPair α χ row N (signB row N) (z, w))
          ∂(vlasovMeasure f s))
        ≤ ∫⁻ w : Phase, ENNReal.ofReal ((1 / (N : ℝ)) * CD) *
            ENNReal.ofReal
              (predictionJKernelOffDiag row N lval flow.Φ s z w *
                ‖rieszKernel α (position w - position z)‖)
            ∂(vlasovMeasure f s) := lintegral_mono_ae hle_ae
      _ = ENNReal.ofReal ((1 / (N : ℝ)) * CD) *
            ∫⁻ w : Phase, ENNReal.ofReal
              (predictionJKernelOffDiag row N lval flow.Φ s z w *
                ‖rieszKernel α (position w - position z)‖)
              ∂(vlasovMeasure f s) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((1 / (N : ℝ)) * CD) * ENNReal.ofReal Kw :=
          mul_le_mul_right hJw_lin _
      _ = ENNReal.ofReal ((1 / (N : ℝ)) * CD * Kw) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hcoef0 hCD0)]
  calc (∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
          predictionQSubKernelPair α χ row N (signB row N) (z, w))
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s))
      ≤ ∫⁻ _z : Phase, ENNReal.ofReal ((1 / (N : ℝ)) * CD * Kw)
          ∂(vlasovMeasure f s) := lintegral_mono hinner
    _ = ENNReal.ofReal ((1 / (N : ℝ)) * CD * Kw) := by
        rw [lintegral_const, measure_univ, mul_one]

end RieszChaos.ProofsB.S10
