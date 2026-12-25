module

public import RieszChaos.ProofsB.AssemblyAux
public import RieszChaos.ProofsB.GaussianCLTOperator
public import RieszChaos.ProofsB.BackwardAdjointProof
public import RieszChaos.Proofs.BeOpenPos
public import RieszChaos.ProofsB.GaussianLawIdentities

/-!
# Joint measurability of the empirical `Y` vector in time

The quadratic-loss bound at a time `τ` involves the vector
`gaussPLVectorY D τ φ hφ`.  For the time-averaging step in the finite path-loss
bound we need a version jointly measurable in `(τ, Z₀)` which agrees with it
at every fixed `τ`.  We obtain it from the chosen backward representative,
whose pointwise value is determined by the uniform `C_b^1` bound and `L²`
continuity of `τ ↦ U_{τ,0}^* φ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

noncomputable section

lemma isCbOneBound_lipschitz {a : Phase → ℝ} {A : ℝ} (h : IsCbOneBound a A)
    (z y : Phase) :
    |a z - a y| ≤ A * ‖z - y‖ := by
  have hdiff : ∀ w ∈ (Set.univ : Set Phase), DifferentiableAt ℝ a w := by
    intro w _
    exact (h.2.1.differentiable (by norm_num)) w
  have hfd : ∀ w ∈ (Set.univ : Set Phase), ‖fderiv ℝ a w‖ ≤ A := by
    intro w _
    have h1 := h.2.2 w
    have h0 : 0 ≤ |a w| := abs_nonneg _
    linarith
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (f := a) (C := A) hdiff hfd (Set.mem_univ z) (Set.mem_univ y)
  simpa [Real.norm_eq_abs, abs_sub_comm, norm_sub_rev] using hmv

/-- Sequential Lipschitz-`L²` convergence implies pointwise convergence when the
ambient measure is a probability measure with open positivity. -/
lemma tendsto_of_lipschitz_l2_seq {μ : Measure Phase} [IsFiniteMeasure μ]
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {F : ℕ → Phase → ℝ} {G : Phase → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hFcont : ∀ n, Continuous (F n)) (hGcont : Continuous G)
    (hLip : ∀ n z y, |F n z - F n y| ≤ L * ‖z - y‖)
    (hLipG : ∀ z y, |G z - G y| ≤ L * ‖z - y‖)
    {B : ℝ} (hB0 : 0 ≤ B) (hBd : ∀ n z, |F n z - G z| ≤ B)
    (h2 : Tendsto (fun n => ∫ z, (F n z - G z) ^ 2 ∂μ) atTop (𝓝 0)) :
    ∀ z : Phase, Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
  intro z
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hL0 : L = 0
  · -- `F n - G` is constant in `z`, so its squared integral is its square.
    have hconst : ∀ n w y, |F n w - F n y| ≤ 0 := by
      intro n w y; simpa [hL0] using hLip n w y
    have hconstG : ∀ w y, |G w - G y| ≤ 0 := by
      intro w y; simpa [hL0] using hLipG w y
    have hFGconst : ∀ n w y, F n w - G w = F n y - G y := by
      intro n w y
      have hFwz := hconst n w y
      have hGwz := hconstG w y
      have h1 : F n w - F n y = 0 := abs_eq_zero.mp (le_antisymm hFwz (abs_nonneg _))
      have h2' : G w - G y = 0 := abs_eq_zero.mp (le_antisymm hGwz (abs_nonneg _))
      linarith
    have hEq : ∀ n, ∫ w, (F n w - G w) ^ 2 ∂μ = (F n z - G z) ^ 2 := by
      intro n
      have hpt : ∀ w, (F n w - G w) ^ 2 = (F n z - G z) ^ 2 := by
        intro w; rw [hFGconst n w z]
      rw [show (fun w => (F n w - G w) ^ 2) = fun _ => (F n z - G z) ^ 2 from funext hpt,
        integral_const]
      simp [probReal_univ]
    have hsq : Tendsto (fun n => (F n z - G z) ^ 2) atTop (𝓝 0) := by
      simpa [hEq] using h2
    have habs : Tendsto (fun n => |F n z - G z|) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hsq
      have hfun : (fun n => |F n z - G z|) =
          fun n => Real.sqrt ((F n z - G z) ^ 2) := by
        funext n; rw [Real.sqrt_sq_eq_abs]
      rw [hfun]
      simpa [Function.comp_def, Real.sqrt_zero] using h
    have hres := Metric.tendsto_atTop.mp habs ε hε
    simpa [Real.dist_eq] using hres
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    let r : ℝ := ε / (4 * L)
    have hrpos : 0 < r := by positivity
    let S : Set Phase := Metric.ball z r
    have hSopen : IsOpen S := Metric.isOpen_ball
    have hSne : S.Nonempty := ⟨z, Metric.mem_ball_self hrpos⟩
    have hSpos : μ S ≠ 0 := MeasureTheory.Measure.IsOpenPosMeasure.open_pos S hSopen hSne
    have hSfin : μ S ≠ ⊤ := measure_ne_top μ S
    have hSrealpos : 0 < (μ S).toReal := ENNReal.toReal_pos hSpos hSfin
    have hlow : ∀ n, ε ≤ |F n z - G z| →
        (ε / 2) ^ 2 * (μ S).toReal ≤ ∫ w, (F n w - G w) ^ 2 ∂μ := by
      intro n hn
      have hint : Integrable (fun w : Phase => (F n w - G w) ^ 2) μ := by
        have hmeas : AEStronglyMeasurable (fun w : Phase => (F n w - G w) ^ 2) μ :=
          (((hFcont n).sub hGcont).pow 2).aestronglyMeasurable
        refine Integrable.of_bound hmeas (B ^ 2) ?_
        filter_upwards with w
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hbw : |F n w - G w| ≤ B := hBd n w
        have hsq : (F n w - G w) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs (F n w - G w)]
          exact pow_le_pow_left₀ (abs_nonneg _) hbw 2
        simpa [sq_abs] using hsq
      have hpt : ∀ w ∈ S, (ε / 2) ^ 2 ≤ (F n w - G w) ^ 2 := by
        intro w hw
        have hwdist : ‖w - z‖ < r := by
          simpa [S, Metric.mem_ball, dist_eq_norm] using hw
        have hFw : |F n z - F n w| ≤ L * ‖z - w‖ := hLip n z w
        have hGw : |G w - G z| ≤ L * ‖w - z‖ := hLipG w z
        have htri : |F n z - G z| ≤
            |F n z - F n w| + |F n w - G w| + |G w - G z| := by
          have e : F n z - G z = (F n z - F n w) + (F n w - G w) + (G w - G z) := by ring
          rw [e]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hnorm_eq : ‖z - w‖ = ‖w - z‖ := norm_sub_rev z w
        have h1 : |F n z - F n w| ≤ L * r := by
          refine le_trans hFw ?_
          rw [hnorm_eq]
          exact mul_le_mul_of_nonneg_left hwdist.le hL
        have h2' : |G w - G z| ≤ L * r :=
          le_trans hGw (mul_le_mul_of_nonneg_left hwdist.le hL)
        have h2Lr : 2 * (L * r) = ε / 2 := by
          dsimp [r]; field_simp [hLpos.ne']; ring
        have hsquare : ε / 2 ≤ |F n w - G w| := by linarith
        have hsq : (ε / 2) ^ 2 ≤ |F n w - G w| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsquare 2
        simpa [sq_abs] using hsq
      have hmeasS : MeasurableSet S := measurableSet_ball
      have hconstInt : IntegrableOn (fun _ : Phase => (ε / 2) ^ 2) S μ :=
        (integrable_const _).integrableOn
      have hmono := setIntegral_mono_on hconstInt (hint.integrableOn) hmeasS hpt
      have hval : (∫ w in S, (ε / 2) ^ 2 ∂μ) = (μ S).toReal * (ε / 2) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      rw [hval] at hmono
      have hsubset : (∫ w in S, (F n w - G w) ^ 2 ∂μ) ≤
          ∫ w, (F n w - G w) ^ 2 ∂μ :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun w => sq_nonneg _)
      have hcomm : (ε / 2) ^ 2 * (μ S).toReal = (μ S).toReal * (ε / 2) ^ 2 := by ring
      rw [hcomm]
      exact hmono.trans hsubset
    have hsmall : ∀ᶠ n : ℕ in atTop, (∫ w, (F n w - G w) ^ 2 ∂μ) < (ε / 2) ^ 2 * (μ S).toReal :=
      (tendsto_order.mp h2).2 _ (by positivity)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (∫ w, (F n w - G w) ^ 2 ∂μ) < (ε / 2) ^ 2 * (μ S).toReal := hN n hn
    rw [Real.dist_eq]
    by_contra hnot
    push Not at hnot
    have hge : ε ≤ |F n z - G z| := hnot
    have := hlow n hge
    linarith


/-- Operator-norm Lipschitz continuity of the forward propagator in its time
argument. -/
lemma Ufam_norm_sub_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    {s t MT MU : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hMT0 : 0 ≤ MT) (hMU0 : 0 ≤ MU)
    (hMT : ∀ r ∈ profileTimeInterval T, ‖D.Tfam r‖ ≤ MT)
    (hMU : ∀ r ∈ profileTimeInterval T, ‖D.Ufam r 0‖ ≤ MU) :
    ‖D.Ufam t 0 - D.Ufam s 0‖ ≤ MT * MU * |t - s| := by
  classical
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hmain : ∀ {a b : ℝ}, a ≤ b → a ∈ profileTimeInterval T → b ∈ profileTimeInterval T →
      ‖D.Ufam b 0 - D.Ufam a 0‖ ≤ MT * MU * (b - a) := by
    intro a b hab ha hb
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hinta : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 a :=
      D.propagator.integrable 0 h0 a ha x
    have hintb : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 b :=
      D.propagator.integrable 0 h0 b hb x
    have heqa := D.propagator.integral_eq 0 h0 a ha x
    have heqb := D.propagator.integral_eq 0 h0 b hb x
    have hsub : (D.Ufam b 0 - D.Ufam a 0) x =
        -∫ r in a..b, D.Tfam r (D.Ufam r 0 x) := by
      change D.Ufam b 0 x - D.Ufam a 0 x = _
      rw [heqb, heqa]
      have hdiff := intervalIntegral.integral_interval_sub_left hintb hinta
      -- hdiff : ∫ 0..b - ∫ 0..a = ∫ a..b
      have e : (x - ∫ r in (0 : ℝ)..b, D.Tfam r (D.Ufam r 0 x)) -
          (x - ∫ r in (0 : ℝ)..a, D.Tfam r (D.Ufam r 0 x)) =
          -(∫ r in (0 : ℝ)..b, D.Tfam r (D.Ufam r 0 x)) +
            ∫ r in (0 : ℝ)..a, D.Tfam r (D.Ufam r 0 x) := by abel
      rw [e, ← hdiff]; abel
    have hintab : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hbIoc : IntegrableOn (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) (Set.Ioc 0 b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).mp hintb
      exact hbIoc.mono_set (by
        intro r hr
        exact ⟨lt_of_le_of_lt ha.1 hr.1, hr.2⟩)
    have hstep : ‖∫ r in a..b, D.Tfam r (D.Ufam r 0 x)‖ ≤
        ∫ r in a..b, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hmono : ∫ r in a..b, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
        ∫ _r in a..b, MT * MU * ‖x‖ := by
      refine intervalIntegral.integral_mono_on hab hintab.norm intervalIntegrable_const ?_
      intro r hr
      have hrp : r ∈ profileTimeInterval T := ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
      calc ‖D.Tfam r (D.Ufam r 0 x)‖
          ≤ ‖D.Tfam r‖ * ‖D.Ufam r 0 x‖ := (D.Tfam r).le_opNorm _
        _ ≤ MT * (MU * ‖x‖) := by
            refine mul_le_mul (hMT r hrp) ?_ (norm_nonneg _) hMT0
            calc ‖D.Ufam r 0 x‖ ≤ ‖D.Ufam r 0‖ * ‖x‖ := (D.Ufam r 0).le_opNorm x
              _ ≤ MU * ‖x‖ := mul_le_mul_of_nonneg_right (hMU r hrp) (norm_nonneg _)
        _ = MT * MU * ‖x‖ := by ring
    rw [hsub, norm_neg]
    have hconst : (∫ _r in a..b, MT * MU * ‖x‖) = (b - a) * (MT * MU * ‖x‖) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    calc ‖∫ r in a..b, D.Tfam r (D.Ufam r 0 x)‖
        ≤ ∫ r in a..b, ‖D.Tfam r (D.Ufam r 0 x)‖ := hstep
      _ ≤ ∫ _r in a..b, MT * MU * ‖x‖ := hmono
      _ = (b - a) * (MT * MU * ‖x‖) := hconst
      _ = (MT * MU * (b - a)) * ‖x‖ := by ring
  rcases le_total s t with hst | hts
  · have := hmain (a := s) (b := t) hst hs ht
    simpa [abs_of_nonneg (sub_nonneg.mpr hst), mul_comm, mul_left_comm, mul_assoc] using this
  · have := hmain (a := t) (b := s) hts ht hs
    rw [norm_sub_rev]
    simpa [abs_of_nonpos (sub_nonpos.mpr hts), mul_comm, mul_left_comm, mul_assoc] using this

/-- Operator-norm Lipschitz continuity of the adjoint propagator on a fixed
vector. -/
lemma Ufam_adjoint_norm_sub_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    {s t MT MU : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hMT0 : 0 ≤ MT) (hMU0 : 0 ≤ MU)
    (hMT : ∀ r ∈ profileTimeInterval T, ‖D.Tfam r‖ ≤ MT)
    (hMU : ∀ r ∈ profileTimeInterval T, ‖D.Ufam r 0‖ ≤ MU)
    (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    ‖(D.Ufam t 0).adjoint g - (D.Ufam s 0).adjoint g‖ ≤
      MT * MU * |t - s| * ‖g‖ := by
  have hsub : (D.Ufam t 0).adjoint g - (D.Ufam s 0).adjoint g =
      ((D.Ufam t 0 - D.Ufam s 0).adjoint) g := by
    have h := congrArg (fun A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
        Lp ℝ 2 (vlasovMeasure f 0) => A g)
      (map_sub (ContinuousLinearMap.adjoint (𝕜 := ℝ)) (D.Ufam t 0) (D.Ufam s 0))
    simpa using h.symm
  rw [hsub]
  calc ‖((D.Ufam t 0 - D.Ufam s 0).adjoint) g‖
      ≤ ‖(D.Ufam t 0 - D.Ufam s 0).adjoint‖ * ‖g‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖D.Ufam t 0 - D.Ufam s 0‖ * ‖g‖ := by
        rw [(ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map]
    _ ≤ (MT * MU * |t - s|) * ‖g‖ :=
        mul_le_mul_of_nonneg_right (Ufam_norm_sub_le D hT hs ht hMT0 hMU0 hMT hMU)
          (norm_nonneg g)
    _ = MT * MU * |t - s| * ‖g‖ := by ring


/-- The value at time `0` of the chosen backward test, as a function of the
terminal time `τ`. -/
noncomputable def chosenBackwardZero {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)] {Cb : ℝ}
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    (φ : Phase → ℝ) (A : ℝ) (hφone : IsCbOneBound φ A) (hφs : IsSmoothBounded φ)
    (τ : ℝ) : Phase → ℝ := by
  classical
  exact if hτ : τ ∈ profileTimeInterval T then
    Classical.choose (hbackfun φ A hφone hφs τ hτ) 0
  else fun _ => 0

lemma chosenBackwardZero_spec {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)] {Cb : ℝ}
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {φ : Phase → ℝ} {A : ℝ} (hφone : IsCbOneBound φ A) (hφs : IsSmoothBounded φ)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    IsBackwardTest 2 T f D.Φ (Classical.choose (hbackfun φ A hφone hφs τ hτ)) ∧
    (Classical.choose (hbackfun φ A hφone hφs τ hτ)) τ = φ ∧
    (∀ s ∈ profileTimeInterval T,
      IsCbOneBound (Classical.choose (hbackfun φ A hφone hφs τ hτ) s) (Cb * A)) ∧
    (fun z : Phase => Classical.choose (hbackfun φ A hφone hφs τ hτ) 0 z)
      =ᵐ[vlasovMeasure f 0]
      (fun z : Phase =>
        ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
            Lp ℝ 2 (vlasovMeasure f 0)) z) :=
  Classical.choose_spec (hbackfun φ A hφone hφs τ hτ)

lemma chosenBackwardZero_continuous {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)] {Cb : ℝ}
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {φ : Phase → ℝ} {A : ℝ} (hφone : IsCbOneBound φ A) (hφs : IsSmoothBounded φ)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    Continuous (chosenBackwardZero D hbackfun φ A hφone hφs τ) := by
  classical
  have hspec := chosenBackwardZero_spec D hbackfun hφone hφs hτ
  have hcont : Continuous (fun z : Phase =>
      (Classical.choose (hbackfun φ A hφone hφs τ hτ)) 0 z) :=
    (hspec.2.2.1 0 (by
      refine ⟨le_rfl, ?_⟩
      linarith [hτ.1, hτ.2])).2.1.continuous
  have hfun : chosenBackwardZero D hbackfun φ A hφone hφs τ =
      fun z : Phase => (Classical.choose (hbackfun φ A hφone hφs τ hτ)) 0 z := by
    funext z
    simp [chosenBackwardZero, hτ]
  rw [hfun]
  exact hcont

lemma chosenBackwardZero_lipschitz {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)] {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {φ : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hφone : IsCbOneBound φ A)
    (hφs : IsSmoothBounded φ) {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    ∀ z y : Phase, |chosenBackwardZero D hbackfun φ A hφone hφs τ z -
      chosenBackwardZero D hbackfun φ A hφone hφs τ y| ≤
        (Cb * A) * ‖z - y‖ := by
  classical
  have hspec := chosenBackwardZero_spec D hbackfun hφone hφs hτ
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hτ.2, hτ.1]
  have hb := (hspec.2.2.1 0 h0mem)
  have hfun : chosenBackwardZero D hbackfun φ A hφone hφs τ =
      fun z : Phase => (Classical.choose (hbackfun φ A hφone hφs τ hτ)) 0 z := by
    funext z; simp [chosenBackwardZero, hτ]
  intro z y
  rw [hfun]
  exact isCbOneBound_lipschitz hb z y

/-- Continuity in the terminal time `τ` of the chosen backward value at a
fixed phase point `z`. -/
lemma chosenBackwardZero_continuousOn_terminal {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Cb : ℝ} (hCbpos : 0 < Cb)
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {φ : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hφone : IsCbOneBound φ A)
    (hφs : IsSmoothBounded φ) (z : Phase) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ContinuousOn (fun τ : ℝ => chosenBackwardZero D hbackfun φ A hφone hφs τ z)
      (profileTimeInterval T) := by
  classical
  haveI hμ0prob : IsProbabilityMeasure (vlasovMeasure f 0) := by
    have h := ProofsB.m3_probabilityMeasure_vlasov_zero hbase
    simpa [vlasovMeasure] using h
  haveI hμ0open : (vlasovMeasure f 0).IsOpenPosMeasure := by
    refine Proofs.be_openPos_of_pos ?_ ?_
    · exact hbase.measurable_of_mem (by
        refine ⟨le_rfl, ?_⟩
        linarith [hbase.hT])
    · exact hbase.positive 0 (by
        refine ⟨le_rfl, ?_⟩
        linarith [hbase.hT])
  -- uniform operator bounds
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hbase.hT
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hbase.hT
  let L : ℝ := Cb * A
  have hL0 : 0 ≤ L := mul_nonneg hCbpos.le hA0
  -- establish sequential continuity within the profile interval
  have hseq : ∀ (τs : ℕ → ℝ) (τ : ℝ),
      (∀ n, τs n ∈ profileTimeInterval T) → τ ∈ profileTimeInterval T →
      Tendsto τs atTop (𝓝 τ) →
      Tendsto (fun n => chosenBackwardZero D hbackfun φ A hφone hφs (τs n) z)
        atTop (𝓝 (chosenBackwardZero D hbackfun φ A hφone hφs τ z)) := by
    intro τs τ hτs hτ hlim
    let F : ℕ → Phase → ℝ := fun n =>
      chosenBackwardZero D hbackfun φ A hφone hφs (τs n)
    let G : Phase → ℝ := chosenBackwardZero D hbackfun φ A hφone hφs τ
    have hFcont : ∀ n, Continuous (F n) := fun n =>
      chosenBackwardZero_continuous D hbackfun hφone hφs (hτs n)
    have hGcont : Continuous G := chosenBackwardZero_continuous D hbackfun hφone hφs hτ
    have hLip : ∀ n w y, |F n w - F n y| ≤ L * ‖w - y‖ := fun n =>
      chosenBackwardZero_lipschitz D hCbpos.le hbackfun hA0 hφone hφs (hτs n)
    have hLipG : ∀ w y, |G w - G y| ≤ L * ‖w - y‖ :=
      chosenBackwardZero_lipschitz D hCbpos.le hbackfun hA0 hφone hφs hτ
    have hBd : ∀ n w, |F n w - G w| ≤ 2 * L := by
      intro n w
      have hspecn := chosenBackwardZero_spec D hbackfun hφone hφs (hτs n)
      have hspec := chosenBackwardZero_spec D hbackfun hφone hφs hτ
      have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
        refine ⟨le_rfl, ?_⟩
        linarith [hτ.2, hτ.1]
      have hbn := (hspecn.2.2.1 0 h0mem)
      have hb := (hspec.2.2.1 0 h0mem)
      have hFn : ∀ w, |F n w| ≤ L := by
        intro w
        have hFnfun : F n = fun w => (Classical.choose
            (hbackfun φ A hφone hφs (τs n) (hτs n))) 0 w := by
          funext w; simp [F, chosenBackwardZero, hτs n]
        rw [hFnfun]
        have h1 := hbn.2.2 w
        have h2 : 0 ≤ ‖fderiv ℝ (Classical.choose
            (hbackfun φ A hφone hφs (τs n) (hτs n)) 0) w‖ := norm_nonneg _
        linarith
      have hGw : ∀ w, |G w| ≤ L := by
        intro w
        have hGfun : G = fun w => (Classical.choose
            (hbackfun φ A hφone hφs τ hτ)) 0 w := by
          funext w; simp [G, chosenBackwardZero, hτ]
        rw [hGfun]
        have h1 := hb.2.2 w
        have h2 : 0 ≤ ‖fderiv ℝ (Classical.choose
            (hbackfun φ A hφone hφs τ hτ) 0) w‖ := norm_nonneg _
        linarith
      have htri : |F n w - G w| ≤ |F n w| + |G w| := by
        calc
          |F n w - G w| ≤ |F n w - 0| + |0 - G w| := abs_sub_le _ _ _
          _ = |F n w| + |G w| := by simp
      calc
        |F n w - G w| ≤ |F n w| + |G w| := htri
        _ ≤ L + L := add_le_add (hFn w) (hGw w)
        _ = 2 * L := by ring
    -- L² convergence via the adjoint propagator bound
    let gLp : ℝ → Lp ℝ 2 (vlasovMeasure f 0) := fun t =>
      ((D.Ufam t 0).adjoint) (smoothBoundedLp (vlasovMeasure f 0) φ hφs)
    have h2 : Tendsto (fun n => ∫ w : Phase, (F n w - G w) ^ 2
        ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
      have hnorm : ∀ n, ∫ w : Phase, (F n w - G w) ^ 2 ∂(vlasovMeasure f 0) =
          ‖gLp (τs n) - gLp τ‖ ^ 2 := by
        intro n
        have hspecn := chosenBackwardZero_spec D hbackfun hφone hφs (hτs n)
        have hspec := chosenBackwardZero_spec D hbackfun hφone hφs hτ
        have hFn_ae : F n =ᵐ[vlasovMeasure f 0] gLp (τs n) := by
          have hfun : F n = fun w => (Classical.choose
              (hbackfun φ A hφone hφs (τs n) (hτs n))) 0 w := by
            funext w; simp [F, chosenBackwardZero, hτs n]
          rw [hfun]
          simpa [gLp] using hspecn.2.2.2
        have hG_ae : G =ᵐ[vlasovMeasure f 0] gLp τ := by
          have hfun : G = fun w => (Classical.choose
              (hbackfun φ A hφone hφs τ hτ)) 0 w := by
            funext w; simp [G, chosenBackwardZero, hτ]
          rw [hfun]
          simpa [gLp] using hspec.2.2.2
        have hae : (fun w : Phase => (gLp (τs n) - gLp τ : Lp ℝ 2 (vlasovMeasure f 0)) w) =ᵐ[vlasovMeasure f 0]
            fun w => F n w - G w := by
          filter_upwards [Lp.coeFn_sub (gLp (τs n)) (gLp τ), hFn_ae, hG_ae]
            with w hsub hFnw hGw
          rw [hsub]
          change ((gLp (τs n) : Phase → ℝ) w) - ((gLp τ : Phase → ℝ) w) = F n w - G w
          rw [hFnw, hGw]
        calc ∫ w : Phase, (F n w - G w) ^ 2 ∂(vlasovMeasure f 0)
            = ∫ w : Phase,
                ((gLp (τs n) - gLp τ : Lp ℝ 2 (vlasovMeasure f 0)) w) ^ 2
                ∂(vlasovMeasure f 0) := by
              apply integral_congr_ae
              filter_upwards [hae] with w hw
              rw [hw]
          _ = ‖gLp (τs n) - gLp τ‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq]
              rw [L2.inner_def]
              refine integral_congr_ae (ae_of_all _ fun w => ?_)
              simp [sq]
      have hnorm_tend : Tendsto (fun n => ‖gLp (τs n) - gLp τ‖) atTop (𝓝 0) := by
        have hbound : ∀ n, ‖gLp (τs n) - gLp τ‖ ≤
            (MT * MU * ‖smoothBoundedLp (vlasovMeasure f 0) φ hφs‖) * |τs n - τ| := by
          intro n
          have h := Ufam_adjoint_norm_sub_le D hbase.hT hτ (hτs n) hMT0 hMU0 hMT hMU
            (smoothBoundedLp (vlasovMeasure f 0) φ hφs)
          have h' : ‖gLp (τs n) - gLp τ‖ ≤
              MT * MU * |τs n - τ| * ‖smoothBoundedLp (vlasovMeasure f 0) φ hφs‖ := by
            simpa only [gLp] using h
          calc
            ‖gLp (τs n) - gLp τ‖
                ≤ MT * MU * |τs n - τ| * ‖smoothBoundedLp (vlasovMeasure f 0) φ hφs‖ := h'
            _ = (MT * MU * ‖smoothBoundedLp (vlasovMeasure f 0) φ hφs‖) * |τs n - τ| := by ring
        have habs : Tendsto (fun n => |τs n - τ|) atTop (𝓝 0) := by
          have h := (hlim.sub (tendsto_const_nhds (x := τ) (f := atTop))).norm
          simpa [Real.norm_eq_abs] using h
        have hlim2 : Tendsto (fun n =>
            (MT * MU * ‖smoothBoundedLp (vlasovMeasure f 0) φ hφs‖) * |τs n - τ|)
            atTop (𝓝 0) := by
          simpa using habs.const_mul (MT * MU * ‖smoothBoundedLp (vlasovMeasure f 0) φ hφs‖)
        exact squeeze_zero (fun n => norm_nonneg _) hbound hlim2
      have hsq_tend : Tendsto (fun n => ‖gLp (τs n) - gLp τ‖ ^ 2) atTop (𝓝 0) := by
        have h := hnorm_tend.pow 2
        simpa using h
      simpa [hnorm] using hsq_tend
    exact tendsto_of_lipschitz_l2_seq hL0 hFcont hGcont hLip hLipG (by positivity) hBd h2 z
  -- convert sequential continuity to `ContinuousOn`
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro t0
  change Tendsto ((profileTimeInterval T).domRestrict fun τ =>
    chosenBackwardZero D hbackfun φ A hφone hφs τ z) (𝓝 t0)
    (𝓝 (((profileTimeInterval T).domRestrict fun τ =>
    chosenBackwardZero D hbackfun φ A hφone hφs τ z) t0))
  rw [tendsto_nhds_iff_seq_tendsto]
  intro u hu
  have hval : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t0 : ℝ)) :=
    (continuous_subtype_val.tendsto t0).comp hu
  have hmem : ∀ n, (u n : ℝ) ∈ profileTimeInterval T := fun n => (u n).2
  have hres := hseq (fun n => (u n : ℝ)) (t0 : ℝ) hmem t0.2 (by simpa using hval)
  -- target is on subtype; `domRestrict` evaluates the same function
  simpa [Set.domRestrict, Function.comp_def, t0.2] using hres

/-- Joint continuity on the profile time interval times phase space of the
chosen backward value at time `0`. -/
lemma chosenBackwardZero_jointContinuousOn {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Cb : ℝ} (hCbpos : 0 < Cb)
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {φ : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hφone : IsCbOneBound φ A)
    (hφs : IsSmoothBounded φ) :
    ContinuousOn (fun p : ℝ × Phase =>
      chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2)
      (profileTimeInterval T ×ˢ Set.univ) := by
  classical
  let L : ℝ := Cb * A
  have hL0 : 0 ≤ L := mul_nonneg hCbpos.le hA0
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hpτ : p.1 ∈ profileTimeInterval T := hp.1
  have hτcont : ContinuousWithinAt
      (fun τ : ℝ => chosenBackwardZero D hbackfun φ A hφone hφs τ p.2)
      (profileTimeInterval T) p.1 :=
    (chosenBackwardZero_continuousOn_terminal hbase D hCbpos hbackfun hA0 hφone hφs p.2).continuousWithinAt hpτ
  rw [Metric.continuousWithinAt_iff] at hτcont
  obtain ⟨δ1, hδ1pos, hδ1⟩ := hτcont (ε / 2) (half_pos hε)
  let δ2 : ℝ := ε / (2 * (L + 1))
  have hδ2pos : 0 < δ2 := by
    dsimp [δ2]
    positivity
  refine ⟨min δ1 δ2, lt_min hδ1pos hδ2pos, ?_⟩
  intro q hq hdist
  rw [Prod.dist_eq] at hdist
  have hdistτ : dist q.1 p.1 < min δ1 δ2 :=
    lt_of_le_of_lt (le_max_left _ _) hdist
  have hdistz : dist q.2 p.2 < min δ1 δ2 :=
    lt_of_le_of_lt (le_max_right _ _) hdist
  have hdistτ1 : dist q.1 p.1 < δ1 := lt_of_lt_of_le hdistτ (min_le_left _ _)
  have hdistz2 : dist q.2 p.2 < δ2 := lt_of_lt_of_le hdistz (min_le_right _ _)
  have hτclose : |chosenBackwardZero D hbackfun φ A hφone hφs q.1 p.2 -
      chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2| < ε / 2 := by
    simpa [Real.dist_eq] using hδ1 hq.1 hdistτ1
  have hlip := chosenBackwardZero_lipschitz D hCbpos.le hbackfun hA0 hφone hφs hq.1 q.2 p.2
  have hzsmall : |chosenBackwardZero D hbackfun φ A hφone hφs q.1 q.2 -
      chosenBackwardZero D hbackfun φ A hφone hφs q.1 p.2| < ε / 2 := by
    have hle : |chosenBackwardZero D hbackfun φ A hφone hφs q.1 q.2 -
        chosenBackwardZero D hbackfun φ A hφone hφs q.1 p.2| ≤
        L * dist q.2 p.2 := by
      simpa [L, dist_eq_norm] using hlip
    have hprod : L * dist q.2 p.2 < ε / 2 := by
      by_cases hLz : L = 0
      · rw [hLz]
        simpa using half_pos hε
      · have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLz)
        have h1 : L * dist q.2 p.2 < L * δ2 :=
          mul_lt_mul_of_pos_left hdistz2 hLpos
        have h2 : L * δ2 ≤ (L + 1) * δ2 := by
          refine mul_le_mul_of_nonneg_right ?_ hδ2pos.le
          linarith
        have h3 : (L + 1) * δ2 = ε / 2 := by
          dsimp [δ2]
          field_simp [show L + 1 ≠ 0 by linarith]
        linarith
    linarith
  have hfinal : |chosenBackwardZero D hbackfun φ A hφone hφs q.1 q.2 -
      chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2| < ε := by
    have htri := abs_sub_le
      (chosenBackwardZero D hbackfun φ A hφone hφs q.1 q.2)
      (chosenBackwardZero D hbackfun φ A hφone hφs q.1 p.2)
      (chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2)
    linarith
  simpa [Real.dist_eq] using hfinal

/-- Joint measurability over all real terminal times (defined as `0` off the
profile interval). -/
lemma measurable_chosenBackwardZero_joint {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Cb : ℝ} (hCbpos : 0 < Cb)
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {φ : Phase → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hφone : IsCbOneBound φ A)
    (hφs : IsSmoothBounded φ) :
    Measurable ((profileTimeInterval T ×ˢ Set.univ).indicator
      (fun p : ℝ × Phase =>
        chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2)) := by
  classical
  let Sset : Set (ℝ × Phase) := profileTimeInterval T ×ˢ Set.univ
  have hSmeas : MeasurableSet Sset := measurableSet_Icc.prod MeasurableSet.univ
  have hcont := chosenBackwardZero_jointContinuousOn hbase D hCbpos hbackfun
    hA0 hφone hφs
  have hpiece : Measurable (Sset.piecewise
      (fun p : ℝ × Phase =>
        chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2)
      (fun _ : ℝ × Phase => (0 : ℝ))) :=
    hcont.measurable_piecewise continuousOn_const hSmeas
  have hfun : Sset.piecewise
      (fun p : ℝ × Phase =>
        chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2)
      (fun _ : ℝ × Phase => (0 : ℝ)) =
      Sset.indicator (fun p : ℝ × Phase =>
        chosenBackwardZero D hbackfun φ A hφone hφs p.1 p.2) := by
    funext p
    by_cases hpS : p ∈ Sset
    · simp [Set.piecewise, Set.indicator, hpS]
    · simp [Set.piecewise, Set.indicator, hpS]
  rw [hfun] at hpiece
  exact hpiece

/-- The coordinate vector of an empirical field built from a time-indexed
family of phase functions. -/
noncomputable def jointEmpiricalVector {N l : ℕ}
    (atest : Fin l → ℝ → Phase → ℝ) (τ : ℝ) (Z0 : Config N) : Fin l → ℝ :=
  fun a => empiricalField (fun z : Phase => atest a τ z) Z0

/-- Joint measurability of the chosen-backward empirical vector in
`(τ, Z₀)`. -/
lemma measurable_jointChosenEmpiricalVector {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Cb : ℝ} (hCbpos : 0 < Cb)
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {l : ℕ} {N : ℕ} (φ : Fin l → Phase → ℝ) {A : ℝ}
    (hA0 : 0 ≤ A) (hφone : ∀ a : Fin l, IsCbOneBound (φ a) A)
    (hφs : ∀ a : Fin l, IsSmoothBounded (φ a)) :
    Measurable (fun p : ℝ × Config N =>
      jointEmpiricalVector
        (fun a τ z => chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) τ z)
        p.1 p.2) := by
  classical
  rw [measurable_pi_iff]
  intro a
  have hcoord : (fun p : ℝ × Config N =>
      jointEmpiricalVector
        (fun b τ z => chosenBackwardZero D hbackfun (φ b) A (hφone b) (hφs b) τ z)
        p.1 p.2 a) =
      fun p : ℝ × Config N =>
        (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin N,
            chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) p.1 (p.2 i) := by
    funext p
    simp [jointEmpiricalVector, empiricalField]
  rw [hcoord]
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  have hm : Measurable (fun p : ℝ × Config N => (p.1, p.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hmap := (measurable_chosenBackwardZero_joint hbase D hCbpos hbackfun
    hA0 (hφone a) (hφs a)).comp hm
  have hfun : (((profileTimeInterval T ×ˢ Set.univ).indicator
        (fun q : ℝ × Phase =>
          chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) q.1 q.2)) ∘
      (fun p : ℝ × Config N => (p.1, p.2 i))) =
      fun p : ℝ × Config N =>
        chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) p.1 (p.2 i) := by
    funext p
    by_cases hp : p.1 ∈ profileTimeInterval T
    · simp [Function.comp_def, Set.indicator, chosenBackwardZero, hp]
    · simp [Function.comp_def, Set.indicator, chosenBackwardZero, hp]
  rw [hfun] at hmap
  exact hmap

/-- For every fixed terminal time in the profile interval, the chosen-backward
empirical vector agrees almost surely with `gaussPLVectorY`. -/
lemma jointChosenEmpiricalVector_ae_eq_gaussPLVectorY {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Cb : ℝ}
    (hbackfun : ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A →
      ∀ hφs : IsSmoothBounded φ, ∀ τ ∈ profileTimeInterval T,
        ∃ a : ℝ → Phase → ℝ,
          IsBackwardTest 2 T f D.Φ a ∧ a τ = φ ∧
          (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
          (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
            (fun z : Phase =>
              ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
                (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                  Lp ℝ 2 (vlasovMeasure f 0)) z))
    {l : ℕ} {N : ℕ} (φ : Fin l → Phase → ℝ)
    (hφct : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {A : ℝ} (hφone : ∀ a : Fin l, IsCbOneBound (φ a) A)
    (hφs : ∀ a : Fin l, IsSmoothBounded (φ a))
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    (fun Z0 : Config N =>
        jointEmpiricalVector
          (fun a s z => chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) s z)
          τ Z0)
      =ᵐ[initialProductLaw (f 0) N]
      fun Z0 : Config N => gaussPLVectorY D τ φ hφct Z0 := by
  classical
  have hscalar : ∀ a : Fin l,
      (fun Z0 : Config N =>
        empiricalField (fun z : Phase =>
          chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) τ z) Z0)
        =ᵐ[initialProductLaw (f 0) N]
      (fun Z0 : Config N =>
        empiricalField (fun z : Phase =>
          ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφs a)) :
              Lp ℝ 2 (vlasovMeasure f 0)) z) Z0) := by
    intro a
    have hspec := chosenBackwardZero_spec D hbackfun (hφone a) (hφs a) hτ
    have hchoice_ae : (fun z : Phase =>
        Classical.choose (hbackfun (φ a) A (hφone a) (hφs a) τ hτ) 0 z)
        =ᵐ[vlasovMeasure f 0]
        (fun z : Phase =>
          ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφs a)) :
              Lp ℝ 2 (vlasovMeasure f 0)) z) := hspec.2.2.2
    have hchoice_fun : (fun z : Phase =>
        chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) τ z) =
        fun z : Phase =>
          Classical.choose (hbackfun (φ a) A (hφone a) (hφs a) τ hτ) 0 z := by
      funext z
      simp [chosenBackwardZero, hτ]
    rw [hchoice_fun]
    have hinit : initialProductLaw (f 0) N =
        Measure.pi (fun _ : Fin N => vlasovMeasure f 0) := rfl
    rw [hinit]
    have hall : ∀ᵐ Z0 ∂Measure.pi (fun _ : Fin N => vlasovMeasure f 0),
        ∀ i : Fin N,
          Classical.choose (hbackfun (φ a) A (hφone a) (hφs a) τ hτ) 0 (Z0 i) =
          ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφs a)) :
              Lp ℝ 2 (vlasovMeasure f 0)) (Z0 i) := by
      refine ae_all_iff.mpr fun i => ?_
      exact (measurePreserving_eval (μ := fun _ : Fin N => vlasovMeasure f 0) i).quasiMeasurePreserving.ae
        hchoice_ae
    filter_upwards [hall] with Z0 hZi
    unfold empiricalField
    congr 1
    exact Finset.sum_congr rfl fun i _ => hZi i
  have hallscalar : ∀ᵐ Z0 ∂initialProductLaw (f 0) N, ∀ a : Fin l,
      empiricalField (fun z : Phase =>
        chosenBackwardZero D hbackfun (φ a) A (hφone a) (hφs a) τ z) Z0 =
      empiricalField (fun z : Phase =>
        ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφs a)) :
            Lp ℝ 2 (vlasovMeasure f 0)) z) Z0 :=
    ae_all_iff.mpr hscalar
  filter_upwards [hallscalar] with Z0 hZ
  funext a
  simpa [jointEmpiricalVector, gaussPLVectorY] using hZ a


end

end RieszChaos
