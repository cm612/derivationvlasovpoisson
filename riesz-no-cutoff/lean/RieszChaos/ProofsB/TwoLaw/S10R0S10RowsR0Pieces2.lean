module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Pieces2
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Marg
public import RieszChaos.ProofsB.TwoLaw.S10R0S10RowsR0Pieces1

/-! Version for two laws of
`RieszChaos.ProofsB.S10.R0.S10RowsR0Pieces2`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S10

open RieszChaos

set_option maxHeartbeats 700000 in
lemma lintegral_one_div_kernelPair_le_gen {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure lawD s)]
    (hframe : IsVlasovFrame α T f flow.Φ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (z : Phase) {Kf : ℝ}
    (hJf : ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z'
          ∂(vlasovMeasure lawD s) ≤ Kf) :
    ∫⁻ w : Phase, ENNReal.ofReal
        ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w))
        ∂(vlasovMeasure lawD s) ≤ ENNReal.ofReal ((1 / (N : ℝ)) * Kf) := by
  have hcoef0 : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hker_raw : ∫⁻ w : Phase, ENNReal.ofReal
        (predictionJKernel row N lval flow.Φ s z w)
        ∂(vlasovMeasure lawD s) ≤ ENNReal.ofReal Kf :=
    lintegral_kernel_true_le_gen (lawD := lawD) hframe hs row hrow hN hlval z hJf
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

lemma lintegral_triple_J_K_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    {k p i : Fin N} (hkp : k ≠ p) (hki : k ≠ i) (hpi : p ≠ i)
    {Kf Kr : ℝ} (hKf0 : 0 ≤ Kf)
    (hJf : ∀ z : Phase, ∫ z' : Phase,
        predictionJKernelOffDiag row N lval flow.Φ s z z'
          ∂(vlasovMeasure (lawN N) s) ≤ Kf)
    (hKr : ∀ ζ : Pos,
        Integrable (fun w : Phase => ‖rieszKernel α (position w - ζ)‖)
          (vlasovMeasure (lawN N) s) ∧
        ∫ w : Phase, ‖rieszKernel α (position w - ζ)‖
          ∂(vlasovMeasure (lawN N) s) ≤ Kr) :
    ∫⁻ Z : Config N, ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z p)) *
          rieszKernelPair α (Z k, Z i))
        ∂(productLaw (lawN N) s N) ≤
      ENNReal.ofReal ((1 / (N : ℝ)) * Kf * Kr) := by
  classical
  have hprob : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
    hbase.lawN_prob N _ (profileTimeInterval_subset hs)
  have hlpos_l : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hcoef0 : 0 ≤ (1 / (N : ℝ)) := by positivity
  have hJpair : Measurable (predictionJKernelPair row N lval flow.Φ s) :=
    measurable_predictionJKernelPair flow s row N hN hlpos_l
  have hKpair : Measurable (rieszKernelPair α) := measurable_rieszKernelPair α
  have hJ3 : Measurable (fun q : Phase × Phase × Phase =>
      predictionJKernelPair row N lval flow.Φ s (q.1, q.2.1)) := by
    have hp : Measurable (fun q : Phase × Phase × Phase => (q.1, q.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact hJpair.comp hp
  have hK3 : Measurable (fun q : Phase × Phase × Phase =>
      rieszKernelPair α (q.1, q.2.2)) := by
    have hp : Measurable (fun q : Phase × Phase × Phase => (q.1, q.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    exact hKpair.comp hp
  have hF_meas : Measurable (fun q : Phase × Phase × Phase =>
      ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (q.1, q.2.1)) *
          rieszKernelPair α (q.1, q.2.2))) := by
    have h3 := (hJ3.const_mul (1 / (N : ℝ))).mul hK3
    exact ENNReal.measurable_ofReal.comp h3
  have hmarg := lintegral_triple_productLaw_gen (lawN := lawN) (s := s) hkp hki hpi
    (fun z w u => ENNReal.ofReal
      (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
        rieszKernelPair α (z, u))) hF_meas
  have hgoal_eq : (fun Z : Config N => ENNReal.ofReal
        (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (Z k, Z p)) *
          rieszKernelPair α (Z k, Z i))) =
      fun Z : Config N =>
        (fun z w u => ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            rieszKernelPair α (z, u)))
          (Z k) (Z p) (Z i) := rfl
  rw [hgoal_eq, hmarg]
  have hinner : ∀ z : Phase,
      (∫⁻ w : Phase, ∫⁻ u : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            rieszKernelPair α (z, u))
            ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s)) ≤
        ENNReal.ofReal ((1 / (N : ℝ)) * Kf) * ENNReal.ofReal Kr := by
    intro z
    have hkerz : ∀ w : Phase,
        0 ≤ predictionJKernelPair row N lval flow.Φ s (z, w) := by
      intro w
      rw [predictionJKernelPair_apply]
      exact predictionJKernel_nonneg s row hN hlpos_l z w
    have hker_bound : ∫⁻ w : Phase, ENNReal.ofReal
          ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w))
          ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal ((1 / (N : ℝ)) * Kf) :=
      by
        haveI : IsProbabilityMeasure (vlasovMeasure (lawN N) s) :=
          hbase.lawN_prob N s (profileTimeInterval_subset hs)
        exact lintegral_one_div_kernelPair_le_gen (lawD := lawN N) hframe hs row hrow hN hlval z (hJf z)
    have hK_bound : ∫⁻ u : Phase, ENNReal.ofReal
          (rieszKernelPair α (z, u)) ∂(vlasovMeasure (lawN N) s) ≤ ENNReal.ofReal Kr := by
      have hKint : Integrable (fun u : Phase =>
          ‖rieszKernel α (position u - position z)‖) (vlasovMeasure (lawN N) s) :=
        (hKr (position z)).1
      have hKbd : ∫ u : Phase,
          ‖rieszKernel α (position u - position z)‖ ∂(vlasovMeasure (lawN N) s) ≤ Kr :=
        (hKr (position z)).2
      have hcongr : (fun u : Phase => ENNReal.ofReal (rieszKernelPair α (z, u))) =
          fun u : Phase => ENNReal.ofReal
            ‖rieszKernel α (position u - position z)‖ := by
        funext u
        rw [rieszKernelPair_apply, RieszChaos.Proofs.be_K_norm_comm α (position z) (position u)]
      rw [hcongr]
      exact lintegral_ofReal_le_of_integral_le hKint (fun u => norm_nonneg _) hKbd
    have hinner_eq : (∫⁻ w : Phase, ∫⁻ u : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            rieszKernelPair α (z, u))
            ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s)) =
        (∫⁻ w : Phase, ENNReal.ofReal
            ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w))
            ∂(vlasovMeasure (lawN N) s)) *
          (∫⁻ u : Phase, ENNReal.ofReal
            (rieszKernelPair α (z, u)) ∂(vlasovMeasure (lawN N) s)) := by
      have hstep1 : ∀ w : Phase,
          (∫⁻ u : Phase, ENNReal.ofReal
              (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
                rieszKernelPair α (z, u))
                ∂(vlasovMeasure (lawN N) s)) =
          ENNReal.ofReal ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            (∫⁻ u : Phase, ENNReal.ofReal
              (rieszKernelPair α (z, u)) ∂(vlasovMeasure (lawN N) s)) := by
        intro w
        have hA : 0 ≤ (1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w) :=
          mul_nonneg hcoef0 (hkerz w)
        have hcongr : (fun u : Phase => ENNReal.ofReal
              (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
                rieszKernelPair α (z, u))) =
            fun u : Phase => ENNReal.ofReal
                ((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
              ENNReal.ofReal (rieszKernelPair α (z, u)) := by
          funext u
          rw [ENNReal.ofReal_mul hA]
        rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [hstep1]
      have hKfin : (∫⁻ u : Phase, ENNReal.ofReal
          (rieszKernelPair α (z, u)) ∂(vlasovMeasure (lawN N) s)) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) hK_bound
      rw [lintegral_mul_const' _ _ hKfin]
    rw [hinner_eq]
    exact mul_le_mul' hker_bound hK_bound
  calc (∫⁻ z : Phase,
        ∫⁻ w : Phase, ∫⁻ u : Phase, ENNReal.ofReal
          (((1 / (N : ℝ)) * predictionJKernelPair row N lval flow.Φ s (z, w)) *
            rieszKernelPair α (z, u))
            ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s) ∂(vlasovMeasure (lawN N) s))
      ≤ ∫⁻ _z : Phase,
          ENNReal.ofReal ((1 / (N : ℝ)) * Kf) * ENNReal.ofReal Kr
          ∂(vlasovMeasure (lawN N) s) := lintegral_mono hinner
    _ = ENNReal.ofReal ((1 / (N : ℝ)) * Kf) * ENNReal.ofReal Kr := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal ((1 / (N : ℝ)) * Kf * Kr) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hcoef0 hKf0)]

end RieszChaos.ProofsB.S10
