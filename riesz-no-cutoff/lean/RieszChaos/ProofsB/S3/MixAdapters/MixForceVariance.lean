module

public import RieszChaos.ProofsB.S3.MixAdapters.MixRowMean

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma predictionForcePair_integral_norm_sq_le_of_law {α T : ℝ} {g f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g)
    {s : ℝ} (hprob_s : IsProbabilityMeasure (vlasovMeasure f s))
    (hprob_zero : IsProbabilityMeasure (vlasovMeasure f 0))
    (hback : MeasurePreserving (fun z => flow.Φ 0 s z) (vlasovMeasure f s)
      (vlasovMeasure f 0))
    (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    {η C2 : ℝ} (hη : 0 ≤ η) (hC2 : 0 ≤ C2)
    (hQ2 : ∀ w' : Phase,
      ∫ w : Phase,
        (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + r) 0 w) - position (flow.Φ (s + r) 0 w'))
              (velocity (flow.Φ (s + r) 0 w) - velocity (flow.Φ (s + r) 0 w'))‖)^2
        ∂(vlasovMeasure f 0) ≤ C2 * (N : ℝ) ^ η * signH row N)
    (z : Phase) :
    ∫ z', ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ^ 2
        ∂(vlasovMeasure f s) ≤
      (1 / (N : ℝ)) ^ 2 * (C2 * (N : ℝ) ^ η * signH row N) := by

  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) := hprob_s
  haveI hfin : IsFiniteMeasure (vlasovMeasure f s) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := hprob_zero
  -- pointwise bound after scaling
  set B : ℝ := signH row N * (C_Q * lval ^ (-2 : ℝ)) with hBdef
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have hpow0 : 0 ≤ lval ^ (-2 : ℝ) := Real.rpow_nonneg hl.le _
    positivity
  -- the squared norm of the integrated pair is bounded by the square of the
  -- integral of the pointwise norm, which is measurable and bounded
  have hmeas_norm_sq : Measurable (fun z' : Phase =>
      (∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖) ^ 2) :=
    (measurable_norm_integral_Q_rel hχ row N lval flow s z).pow_const 2
  have hint_norm_sq : Integrable (fun z' : Phase =>
      (∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖) ^ 2) (vlasovMeasure f s) := by
    refine Integrable.of_bound hmeas_norm_sq.aestronglyMeasurable (B ^ 2) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : (∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖) ≤ B := by
      have hfi := intervalIntegrable_norm_of (intervalIntegrable_forceSummand hχ row N lval
        flow hT hs ⟨hhpos.le, le_rfl⟩ hrow hN z z')
      have hmono : (∫ r in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (independentRel flow.Φ s r z z'))
            (velocity (independentRel flow.Φ s r z z'))‖) ≤
          ∫ _ in (0 : ℝ)..(signH row N), (C_Q * lval ^ (-2 : ℝ)) := by
        refine intervalIntegral.integral_mono_on hhpos.le hfi (intervalIntegrable_const (c := C_Q * lval ^ (-2 : ℝ))) ?_
        intro r _
        exact hQb _ _
      calc (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (independentRel flow.Φ s r z z'))
              (velocity (independentRel flow.Φ s r z z'))‖) ≤
          ∫ _ in (0 : ℝ)..(signH row N), (C_Q * lval ^ (-2 : ℝ)) := hmono
        _ = B := by
            rw [intervalIntegral.integral_const, hBdef]
            simp [sub_eq_add_neg, mul_comm]
    have hsq0 : 0 ≤ (∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖) :=
      intervalIntegral.integral_nonneg hhpos.le (fun r _ => norm_nonneg _)
    exact pow_le_pow_left₀ hsq0 hle 2
  -- rewrite the integral over the initial frame
  set w' : Phase := flow.Φ 0 s z with hw'
  have hQ2' := hQ2 w'
  let G : Phase → ℝ := fun w =>
    (∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))
        (velocity (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))‖) ^ 2
  have hGmeas : AEStronglyMeasurable G (vlasovMeasure f 0) :=
    ((measurable_norm_integral_Q_flow0 hχ row N lval flow s w').pow_const 2).aestronglyMeasurable
  have hpush : (∫ z' : Phase,
        (∫ r in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (independentRel flow.Φ s r z z'))
            (velocity (independentRel flow.Φ s r z z'))‖) ^ 2 ∂(vlasovMeasure f s))
      = ∫ w : Phase,
        (∫ r in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))
            (velocity (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))‖) ^ 2
        ∂(vlasovMeasure f 0) := by
    have hmp := hback
    have hEqOn : Set.EqOn
        (fun z' : Phase =>
          (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (independentRel flow.Φ s r z z'))
              (velocity (independentRel flow.Φ s r z z'))‖) ^ 2)
        (fun z' : Phase =>
          (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 (flow.Φ 0 s z')))
              (velocity (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 (flow.Φ 0 s z')))‖) ^ 2)
        (Set.univ : Set Phase) := by
      intro z' _
      apply congrArg (fun x : ℝ => x ^ 2)
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le hhpos.le] at hr
      have hr1 : r ≤ 1 := le_trans hr.2 hh1
      have hsr : s + r ∈ profileTimeInterval T :=
        s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
      have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hT]⟩
      have hcz := flow.characteristic.composition (s + r) hsr 0 h0 s hsprof z
      have hcz' := flow.characteristic.composition (s + r) hsr 0 h0 s hsprof z'
      simp only [independentRel, independentPath, hw']
      rw [hcz, hcz']
    have hG_eq : ∀ z' : Phase,
        (fun z' : Phase =>
          (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (independentRel flow.Φ s r z z'))
              (velocity (independentRel flow.Φ s r z z'))‖) ^ 2) z'
        = (fun w : Phase =>
          (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))
              (velocity (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))‖) ^ 2)
          (flow.Φ 0 s z') := by
      intro z'
      exact hEqOn (Set.mem_univ z')
    have hGmeas_map : AEStronglyMeasurable G
        (Measure.map (flow.Φ 0 s) (vlasovMeasure f s)) := by
      rwa [hmp.map_eq]
    have hcomp := integral_map hmp.measurable.aemeasurable (f := G) hGmeas_map
    rw [hmp.map_eq] at hcomp
    have hEqFun : (fun z' : Phase =>
        (∫ r in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (independentRel flow.Φ s r z z'))
            (velocity (independentRel flow.Φ s r z z'))‖) ^ 2) =
        fun z' => G (flow.Φ 0 s z') := by
      funext z'
      exact hG_eq z'
    rw [hEqFun]
    exact hcomp.symm
  -- pointwise domination before integrating over `z'`
  have hpoint : ∀ z' : Phase,
      ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ^ 2 ≤
        (1 / (N : ℝ)) ^ 2 *
          (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (independentRel flow.Φ s r z z'))
              (velocity (independentRel flow.Φ s r z z'))‖) ^ 2 := by
    intro z'
    unfold predictionForcePair
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfi := intervalIntegrable_norm_of (intervalIntegrable_forceSummand hχ row N lval
      flow hT hs ⟨hhpos.le, le_rfl⟩ hrow hN z z')
    have h1 : ‖∫ r in (0 : ℝ)..u,
        predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖ ≤
        ∫ r in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (independentRel flow.Φ s r z z'))
            (velocity (independentRel flow.Φ s r z z'))‖ :=
      (intervalIntegral.norm_integral_le_integral_norm hu.1).trans
        (intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hu.1 hu.2
          (Filter.Eventually.of_forall fun r => norm_nonneg _) hfi)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hG_swap : G = fun w : Phase =>
      (∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (flow.Φ (s + r) 0 w) - position (flow.Φ (s + r) 0 w'))
          (velocity (flow.Φ (s + r) 0 w) - velocity (flow.Φ (s + r) 0 w'))‖) ^ 2 := by
    funext w
    apply congrArg (fun x : ℝ => x ^ 2)
    apply intervalIntegral.integral_congr
    intro r hr
    let A := flow.Φ (s + r) 0 w
    let B := flow.Φ (s + r) 0 w'
    have h1 : position (B - A) = -position (A - B) := by
      simp [position, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have h2 : velocity (B - A) = -velocity (A - B) := by
      simp [velocity, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    show ‖predictionQ α χ row N lval (position (B - A)) (velocity (B - A))‖ =
      ‖predictionQ α χ row N lval (position (A - B)) (velocity (A - B))‖
    rw [h1, h2]
    exact predictionQ_norm_neg_both hχ row hN hl (position (A - B)) (velocity (A - B))
  calc ∫ z', ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ^ 2
        ∂(vlasovMeasure f s)
      ≤ ∫ z', (1 / (N : ℝ)) ^ 2 *
          (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (independentRel flow.Φ s r z z'))
              (velocity (independentRel flow.Φ s r z z'))‖) ^ 2 ∂(vlasovMeasure f s) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (hint_norm_sq.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = (1 / (N : ℝ)) ^ 2 *
        ∫ z', (∫ r in (0 : ℝ)..(signH row N),
          ‖predictionQ α χ row N lval
            (position (independentRel flow.Φ s r z z'))
            (velocity (independentRel flow.Φ s r z z'))‖) ^ 2 ∂(vlasovMeasure f s) := by
        rw [integral_const_mul]
    _ = (1 / (N : ℝ)) ^ 2 *
        ∫ w : Phase,
          (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))
              (velocity (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))‖) ^ 2
          ∂(vlasovMeasure f 0) := by
        rw [hpush]
    _ ≤ (1 / (N : ℝ)) ^ 2 * (C2 * (N : ℝ) ^ η * signH row N) := by
        gcongr
        change ∫ w : Phase, G w ∂(vlasovMeasure f 0) ≤
          C2 * (N : ℝ) ^ η * signH row N
        rw [hG_swap]
        exact hQ2'



set_option maxHeartbeats 400000 in
lemma predictionCenteredForcePair_integral_norm_sq_le_of_law {α T : ℝ} {g f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g)
    {s : ℝ} (hprob_s : IsProbabilityMeasure (vlasovMeasure f s))
    (hprob_zero : IsProbabilityMeasure (vlasovMeasure f 0))
    (hback : MeasurePreserving (fun z => flow.Φ 0 s z) (vlasovMeasure f s)
      (vlasovMeasure f 0))
    (hT : 0 < T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q C2 η : ℝ} (hCQ : 0 ≤ C_Q) (hC2 : 0 ≤ C2) (hη : 0 ≤ η)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      C_Q * lval ^ (-1 + (row.d : ℝ)))
    (hQ2 : ∀ w' : Phase,
      ∫ w : Phase,
        (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + r) 0 w) - position (flow.Φ (s + r) 0 w'))
              (velocity (flow.Φ (s + r) 0 w) - velocity (flow.Φ (s + r) 0 w'))‖)^2
        ∂(vlasovMeasure f 0) ≤ C2 * (N : ℝ) ^ η * signH row N)
    (z : Phase) :
    ∫ z', ‖predictionCenteredForcePair α χ row N lval flow.Φ s u
        (vlasovMeasure f s) z z'‖ ^ 2 ∂(vlasovMeasure f s) ≤
      4 * ((1 / (N : ℝ)) ^ 2 * (C2 * (N : ℝ) ^ η * signH row N)) := by

  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) := hprob_s
  haveI hfin : IsFiniteMeasure (vlasovMeasure f s) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let A : Phase → Pos := fun z' =>
    predictionForcePair α χ row N lval flow.Φ s u z z'
  have hA_bound : ∀ z', ‖A z'‖ ≤ (1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ))) :=
    fun z' => predictionForcePair_norm_le hχ row hN lval flow hT hs hu hrow z z' (hcap z z')
  have hA_meas : AEStronglyMeasurable A (vlasovMeasure f s) :=
    (measurable_predictionForcePair α hχ row N lval flow s u).comp
      (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable
  have hA_int : Integrable A (vlasovMeasure f s) := by
    refine Integrable.of_bound hA_meas
      ((1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ))))
      (Filter.Eventually.of_forall fun z' => ?_)
    exact hA_bound z'
  have hA2_int : Integrable (fun z' => ‖A z'‖ ^ 2) (vlasovMeasure f s) := by
    refine Integrable.of_bound (hA_meas.norm.pow 2)
      (((1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ)))) ^ 2)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hA_bound z') 2
  have hmean : ∫ z', A z' ∂(vlasovMeasure f s) =
      predictionForcePairMean α χ row N lval flow.Φ s u (vlasovMeasure f s) z := rfl
  have hj := integral_norm_sub_mean_sq_le hA_int hA2_int
  have hsecond := predictionForcePair_integral_norm_sq_le_of_law flow hprob_s hprob_zero hback
    hT hχ row hrow hN hl hs hu hCQ hQb hη hC2 hQ2 z
  have hEq : (fun z' => ‖predictionCenteredForcePair α χ row N lval flow.Φ s u
        (vlasovMeasure f s) z z'‖ ^ 2) =
      fun z' => ‖A z' - ∫ x, A x ∂(vlasovMeasure f s)‖ ^ 2 := by
    funext z'
    simp [predictionCenteredForcePair, hmean, A]
  rw [hEq]
  calc ∫ z', ‖A z' - ∫ x, A x ∂(vlasovMeasure f s)‖ ^ 2 ∂(vlasovMeasure f s)
      ≤ 4 * ∫ z', ‖A z'‖ ^ 2 ∂(vlasovMeasure f s) := hj
    _ ≤ 4 * ((1 / (N : ℝ)) ^ 2 * (C2 * (N : ℝ) ^ η * signH row N)) := by
        gcongr


/-- Second-moment adapter of one integrated force summand under the mixture law. -/
lemma mixture_predictionForcePair_integral_norm_sq_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G) (hGint : Integrable G) (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (flow : IndependentVlasovFlow α T g) (hflow : flow.Φ = Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    {η C2 : ℝ} (hη : 0 ≤ η) (hC2 : 0 ≤ C2)
    (hQ2 : ∀ w' : Phase,
      ∫ w : Phase,
        (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + r) 0 w) - position (flow.Φ (s + r) 0 w'))
              (velocity (flow.Φ (s + r) 0 w) - velocity (flow.Φ (s + r) 0 w'))‖)^2
        ∂(vlasovMeasure (F N) 0) ≤ C2 * (N : ℝ) ^ η * signH row N)
    (z : Phase) :
    ∫ z', ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ^ 2
        ∂(vlasovMeasure (F N) s) ≤
      (1 / (N : ℝ)) ^ 2 * (C2 * (N : ℝ) ^ η * signH row N) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hflat.hT]⟩
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure (F N) s) :=
    mixture_F_probability hα hflat hframe hclamped hGcont hGint hGpos hGmass
      hnonneg hF N hN hsprof
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure (F N) 0) :=
    mixture_F_probability hα hflat hframe hclamped hGcont hGint hGpos hGmass
      hnonneg hF N hN h0
  have hback : MeasurePreserving (fun z => flow.Φ 0 s z) (vlasovMeasure (F N) s)
      (vlasovMeasure (F N) 0) := by
    rw [hflow]
    exact mixture_measurePreserving_backward_zero hα hflat hframe hclamped hGcont hF N hsprof
  refine predictionForcePair_integral_norm_sq_le_of_law flow hprob_s hprob0 hback
    hflat.hT hχ row hrow hN hl hs hu hCQ hQb hη hC2 ?_ z
  intro w'
  simpa [hflow] using hQ2 w'

/-- Centred-second-moment adapter of one integrated force summand under the
mixture law. -/
lemma mixture_predictionCenteredForcePair_integral_norm_sq_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G) (hGint : Integrable G) (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (flow : IndependentVlasovFlow α T g) (hflow : flow.Φ = Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q C2 η : ℝ} (hCQ : 0 ≤ C_Q) (hC2 : 0 ≤ C2) (hη : 0 ≤ η)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      C_Q * lval ^ (-1 + (row.d : ℝ)))
    (hQ2 : ∀ w' : Phase,
      ∫ w : Phase,
        (∫ r in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (flow.Φ (s + r) 0 w) - position (flow.Φ (s + r) 0 w'))
              (velocity (flow.Φ (s + r) 0 w) - velocity (flow.Φ (s + r) 0 w'))‖)^2
        ∂(vlasovMeasure (F N) 0) ≤ C2 * (N : ℝ) ^ η * signH row N)
    (z : Phase) :
    ∫ z', ‖predictionCenteredForcePair α χ row N lval flow.Φ s u
        (vlasovMeasure (F N) s) z z'‖ ^ 2 ∂(vlasovMeasure (F N) s) ≤
      4 * ((1 / (N : ℝ)) ^ 2 * (C2 * (N : ℝ) ^ η * signH row N)) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hflat.hT]⟩
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure (F N) s) :=
    mixture_F_probability hα hflat hframe hclamped hGcont hGint hGpos hGmass
      hnonneg hF N hN hsprof
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure (F N) 0) :=
    mixture_F_probability hα hflat hframe hclamped hGcont hGint hGpos hGmass
      hnonneg hF N hN h0
  have hback : MeasurePreserving (fun z => flow.Φ 0 s z) (vlasovMeasure (F N) s)
      (vlasovMeasure (F N) 0) := by
    rw [hflow]
    exact mixture_measurePreserving_backward_zero hα hflat hframe hclamped hGcont hF N hsprof
  refine predictionCenteredForcePair_integral_norm_sq_le_of_law flow hprob_s hprob0 hback
    hflat.hT hχ row hrow hN hl hs hu hCQ hC2 hη hQb hcap ?_ z
  intro w'
  simpa [hflow] using hQ2 w'

end RieszChaos.ProofsB.MixAdapters
