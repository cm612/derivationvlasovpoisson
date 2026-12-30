module

public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOnePropagation
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivExplicit

/-!
# The radius-one good neighbourhood

Combining the factor-two row-sum persistence of `RadiusOnePrelim` with the
canonical explicit order-one force input `orderOneForceDerivInputSignB` and
the explicit uniform independent derivative bound, the full finite-step
local derivative propagation of `testedFamily_local_deriv_bounds_of_good`
holds on the **unit** scaled ball for all sufficiently large `N`, uniformly
over the time `s`, configuration `Z`, iteration count `n` and indices.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos

/-- Row-sum persistence on the unit scaled ball around a configuration good
with constant `1`, assuming the strengthened factor-two majorant threshold. -/
lemma good_rowSum_ball_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hgood : PredictionGood 1 α T f χ flow s N Z)
    {i j start other : Fin N}
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other)
    (hfac2 : signBPrime row N * m2IndependentDerivBound (α := α) (T := T) (f := f) hf *
      (predictionP row + 1) ≤ signB row N / 5) :
    ∀ z ∈ Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
      (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
        2 * predictionTarget row N 0 := by
  intro z hz
  have hbne : signBPrime row N ≠ 0 := (signBPrime_pos' row hN).ne'
  have hhne : signH row N ≠ 0 := (signH_pos'' row hN).ne'
  have hrowcenter := good_rowSum_predictionIndexSet (flow := flow)
    hrow hN (hC := zero_le_one) hgood hstart hother hne
    (jrad := (0 : Fin 2)) (hlval := (predictionRadii_zero row N).symm)
  have hsum2 : (∑ k ∈ predictionIndexSet i j,
      predictionHAt row N (signB row N) flow.Φ s
        (unscalePhase (signBPrime row N) (signH row N) z)
        (unscalePhase (signBPrime row N) (signH row N)
          (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
      2 * (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s (Z start) (Z k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hstep := predictionHAt_le_two_of_mem_ball_one (flow := flow) (C := 1)
      hα hf hrow hd hN hs hT hz hfac2 k
    simpa [unscalePhase_scalePhase hbne hhne] using hstep
  have hcenter_le : (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s (Z start) (Z k)) ≤
      predictionTarget row N 0 := by
    simpa using hrowcenter
  calc (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k))))
      ≤ 2 * (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s (Z start) (Z k)) := hsum2
    _ ≤ 2 * predictionTarget row N 0 := by
        exact mul_le_mul_of_nonneg_left hcenter_le (by norm_num)

/-- **Radius-one local derivative propagation from the good event,
eventually and uniformly.**  For large `N`, every configuration good with
constant `1` has a good row-sum bound and the full tested-family derivative
bound on the unit scaled ball around `scalePhase b' h Z_start`. -/
theorem eventually_testedFamily_local_deriv_bounds_of_good_radius_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (Z : Config N), PredictionGood 1 α T f χ flow s N Z →
      ∀ (n : ℕ) (i j start other : Fin N),
        (start = i ∨ start = j) → (other = i ∨ other = j) → start ≠ other →
        (∀ z ∈ Metric.closedBall
            (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
          (∑ k ∈ predictionIndexSet i j,
            predictionHAt row N (signB row N) flow.Φ s
              (unscalePhase (signBPrime row N) (signH row N) z)
              (unscalePhase (signBPrime row N) (signH row N)
                (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
            2 * predictionTarget row N 0) ∧
        (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
          ∀ z ∈ Metric.closedBall
              (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
            ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤
              m2Dstar (α := α) (T := T) (f := f) hf row N 1
                (forceOrderOneMajorant α χ hχ row)) := by
  let M : ℝ := forceOrderOneMajorant α χ hχ row
  have hM : 0 ≤ M := forceOrderOneMajorant_nonneg hα hχ row hd
  let Dind : ℝ := m2IndependentDerivBound (α := α) (T := T) (f := f) hf
  have hDind0 : 0 ≤ Dind := m2IndependentDerivBound_nonneg (α := α) (T := T) (f := f) hf
  let Dbound : ℝ := max Dind 4
  let P1 : ℝ := predictionP row + 1
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hP1pos : 0 < P1 := by dsimp [P1]; linarith
  -- eventual quantitative conditions
  have hNev : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hbundle : ∀ᶠ N : ℕ in atTop, LocalSmallnessCore row N 1 M M :=
    eventually_local_smallness_bundle row hrow (M := M) (C := 1) zero_le_one
  have hfac2 : ∀ᶠ N : ℕ in atTop,
      signBPrime row N * Dind * (predictionP row + 1) ≤ signB row N / 5 := by
    simpa [Dind, P1, mul_assoc] using
      eventually_signBPrime_mul_le_div row hrow (c := Dind * (predictionP row + 1))
        (mul_nonneg hDind0 hP1pos.le) (d := 5) (by norm_num)
  have hDbound_ev : ∀ᶠ N : ℕ in atTop,
      m2Dstar (α := α) (T := T) (f := f) hf row N 1 M ≤ Dbound :=
    eventually_m2Dstar_le (α := α) (T := T) (f := f) hf row hrow (M := M) hM
  have hderivthr : ∀ᶠ N : ℕ in atTop,
      signBPrime row N * ((Dbound + Dind) * (predictionP row + 1)) ≤
        signB row N / 4 := by
    have hc : 0 ≤ (Dbound + Dind) * (predictionP row + 1) := by
      have hDbound0 : 0 ≤ Dbound := by
        dsimp [Dbound]
        exact le_trans hDind0 (le_max_left _ _)
      positivity
    simpa [mul_assoc] using
      eventually_signBPrime_mul_le_div row hrow
        (c := (Dbound + Dind) * (predictionP row + 1)) hc (d := 4) (by norm_num)
  filter_upwards [hNev, hbundle, hfac2, hDbound_ev, hderivthr]
    with N hN hCore hfac2N hDboundN hderivthrN
  intro s hs hT Z hgood n i j start other hstart hother hne
  let hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1 :=
    orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN
  let hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1 :=
    orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN
  have hCQ : hQ0.C 1 = M ∧ hQ1.C 1 = M :=
    orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN
  have hCore' : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1) :=
    local_smallness_conditions_of_bundle hrow hN (C := 1) zero_le_one
      hQ0 hQ1 (by rw [hCQ.1]) (by rw [hCQ.2]) hCore
  have hRowBall := good_rowSum_ball_one (flow := flow) (s := s) (Z := Z)
    hα hf hrow hd hN hs hT hgood hstart hother hne (by simpa [Dind] using hfac2N)
  constructor
  · exact hRowBall
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · -- `n = 0`: the only iterate is the independent path
      subst hn0
      intro t ht q hq z hz
      have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0
      have hfun : testedFamily α χ row flow.Φ 0 s N i j start Z 0 =
          fun r z => independentPath flow.Φ s r z := by
        funext r z
        exact testedFamily_zero α χ row flow.Φ 0 s N i j start Z r z
      have hbase : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q) z‖ ≤ Dind := by
        have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
        have hhpos : 0 < signH row N := signH_pos'' row hN
        have hhle : signH row N ≤ 1 := signH_le_one'' row hrow hN
        have hble : signBPrime row N ≤ signH row N :=
          (signBPrime_le_signB_le_signH row hrow hN).1.trans
            (signBPrime_le_signB_le_signH row hrow hN).2
        simpa [Dind, m2IndependentDerivBound] using
          independentScaledDerivBoundExplicit_spec (α := α) (T := T) (f := f)
            (Φ := flow.Φ) hf.toBaseProfile flow.characteristic hs hT
            hbpos hhpos hhle hble q hq z
      have hDle : Dind ≤ m2Dstar (α := α) (T := T) (f := f) hf row N 1 M := by
        dsimp [m2Dstar]
        exact le_max_left _ _
      have hfun' : scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ 0 s N i j start Z 0) q =
          scaledPath (signBPrime row N) (signH row N)
            (fun r z => independentPath flow.Φ s r z) q := by
        rw [hfun]
      rw [hfun']
      exact hbase.trans hDle
    · -- `n ≥ 1`: use the good-event closeness and unit-ball propagation
      obtain ⟨hclose0, hBclose⟩ := testedFamily_closeness_of_good (flow := flow)
        (s := s) (C := 1) (N := N) (Z := Z) hα hχ hf hrow hd hN hs hT
        zero_le_one hgood hQ0 hQ1 hstart hother hne hnpos
        hCore'.1 hCore'.2.1 hCore'.2.2.1 hCore'.2.2.2.1
        hCore'.2.2.2.2.1 hCore'.2.2.2.2.2.1
      -- derivative part of the majorant threshold
      have hDstarDind_le : m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) +
          Dind ≤ Dbound + Dind := by
        have hds : m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) ≤ Dbound := by
          simpa [hCQ.1] using hDboundN
        linarith
      have hDstar_nonneg : 0 ≤ m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) := by
        dsimp [m2Dstar]
        exact le_trans hDind0 (le_max_left _ _)
      have hderpart : signBPrime row N *
          (m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) + Dind) *
          (predictionP row + 1) ≤ signB row N / 4 := by
        have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
        have hmul : signBPrime row N *
            (m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) + Dind) *
            (predictionP row + 1) ≤
            signBPrime row N * (Dbound + Dind) * (predictionP row + 1) := by
          have hP1 : 0 ≤ predictionP row + 1 := hP1pos.le
          nlinarith [hbpos, hDstarDind_le, mul_nonneg hbpos.le hP1]
        exact hmul.trans (by simpa [P1, mul_assoc] using hderivthrN)
      let ε₀ : ℝ := 2 * (signB row N / signBPrime row N) *
        (1 * predictionTarget row N 0)
      let εb : ℝ := 2 * (1 * predictionTarget row N 1)
      have hεsmall' : signBPrime row N * (ε₀ + εb) * (predictionP row + 1) ≤
          signB row N / 4 := by
        have hlast := hCore'.2.2.2.2.2.2.2
        simpa [ε₀, εb] using hlast
      have hthresh : signBPrime row N *
          (ε₀ + εb + (m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) +
            m2IndependentDerivBound (α := α) (T := T) (f := f) hf)) *
          (predictionP row + 1) ≤ signB row N / 2 := by
        have hsplit : signBPrime row N *
            (ε₀ + εb + (m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) +
              m2IndependentDerivBound (α := α) (T := T) (f := f) hf)) *
            (predictionP row + 1) =
            signBPrime row N * (ε₀ + εb) * (predictionP row + 1) +
            signBPrime row N *
              (m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) + Dind) *
              (predictionP row + 1) := by
          dsimp [Dind]
          ring
        rw [hsplit]
        linarith
      have hRowBall' : ∀ z ∈ Metric.ball
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
          (∑ k ∈ predictionIndexSet i j,
            predictionHAt row N (signB row N) flow.Φ s
              (unscalePhase (signBPrime row N) (signH row N) z)
              (unscalePhase (signBPrime row N) (signH row N)
                (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
            (1 + 1 : ℝ) * predictionTarget row N 0 := by
        intro z hz
        have hzc := hRowBall z (Metric.ball_subset_closedBall hz)
        simpa [show (1 + 1 : ℝ) = 2 by norm_num] using hzc
      have hderiv := testedFamily_local_deriv_bounds_unit (flow := flow)
        (s := s) (C := 1) (N := N) (Z := Z)
        hα hχ hf hrow hd hdα hN hs hT zero_le_one n i j start other
        hstart hother hne hQ0 hclose0 hBclose hRowBall' hCore'.2.2.2.2.2.2.1 hthresh
      intro t ht q hq z hz
      have hbound_open : ∀ w ∈ Metric.ball
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) w‖ ≤
              m2Dstar (α := α) (T := T) (f := f) hf row N 1 M := by
        intro w hw
        have := hderiv t ht q hq w hw
        simpa [hCQ.1] using this
      obtain ⟨H, _⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
        (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
        n i j start Z hstart
      have hcont : Continuous (fun w : Phase =>
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) w‖) := by
        have hcd := (H t).contDiff q hq
        exact (hcd.continuous_fderiv (by simp)).norm
      exact norm_fderiv_le_closedBall_of_ball hcont hbound_open z hz

/-- **Fixed-`N` radius-one local derivative/good propagation.**  This is the
direct radius-one replacement for `testedFamily_local_deriv_bounds_of_good`
under arbitrary order-one force inputs `hQ0,hQ1` and explicit good-event
constant `C = 1`.  The only additions compared with the old `∃ ρ > 0`
statement are the two explicit unit-ball inequalities `hfac2` (row-sum
persistence) and `hthresh` (majorant threshold on the unit ball). -/
theorem testedFamily_local_deriv_bounds_of_good_radius_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hgood : PredictionGood 1 α T f χ flow s N Z)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other) (hn : 1 ≤ n)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hsmall : 36 * (hQ0.C 1) * 1 * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmall_fine : 18 * (hQ1.C 1) *
      (2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0)) ≤ 1)
    (hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signBPrime row N / 2)
    (hsmall_test1 : 36 * (hQ0.C 1) * (1 * predictionTarget row N 1) ≤
      signB row N / signBPrime row N)
    (hεmaj_test : signBPrime row N *
      (2 * max
        (2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0))
        (2 * (1 * predictionTarget row N 1))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmallK : 9 * (hQ0.C 1) * ((1 + 1) * predictionTarget row N 0) < 1)
    (hfac2 : signBPrime row N * m2IndependentDerivBound (α := α) (T := T) (f := f) hf *
      (predictionP row + 1) ≤ signB row N / 5)
    (hthresh : signBPrime row N *
        (2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0) +
          2 * (1 * predictionTarget row N 1) +
          (m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) +
            m2IndependentDerivBound (α := α) (T := T) (f := f) hf)) *
        (predictionP row + 1) ≤ signB row N / 2) :
    (∀ z ∈ Metric.closedBall
        (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
      (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
        2 * predictionTarget row N 0) ∧
    (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤
          m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1)) := by
  have hRowBall := good_rowSum_ball_one (flow := flow) (s := s) (Z := Z)
    hα hf hrow hd hN hs hT hgood hstart hother hne hfac2
  obtain ⟨hclose0, hBclose⟩ := testedFamily_closeness_of_good (flow := flow)
    (s := s) (C := 1) (N := N) (Z := Z) hα hχ hf hrow hd hN hs hT
    zero_le_one hgood hQ0 hQ1 hstart hother hne hn
    hsmall hεmaj hsmall_fine hεmaj_fine hsmall_test1 hεmaj_test
  constructor
  · exact hRowBall
  · have hRowBall' : ∀ z ∈ Metric.ball
        (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N)
              (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
          (1 + 1 : ℝ) * predictionTarget row N 0 := by
      intro z hz
      have hzc := hRowBall z (Metric.ball_subset_closedBall hz)
      simpa [show (1 + 1 : ℝ) = 2 by norm_num] using hzc
    have hderiv := testedFamily_local_deriv_bounds_unit (flow := flow)
      (s := s) (C := 1) (N := N) (Z := Z)
      hα hχ hf hrow hd hdα hN hs hT zero_le_one n i j start other
      hstart hother hne hQ0 hclose0 hBclose hRowBall' hsmallK (by
        have hε0 : 2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0) +
            2 * (1 * predictionTarget row N 1) =
            2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0) +
              2 * (1 * predictionTarget row N 1) := rfl
        simpa [hε0] using hthresh)
    intro t ht q hq z hz
    have hbound_open : ∀ w ∈ Metric.ball
        (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) w‖ ≤
            m2Dstar (α := α) (T := T) (f := f) hf row N 1 (hQ0.C 1) := by
      intro w hw
      exact hderiv t ht q hq w hw
    obtain ⟨H, _⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
      (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
      n i j start Z hstart
    have hcont : Continuous (fun w : Phase =>
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) w‖) := by
      have hcd := (H t).contDiff q hq
      exact (hcd.continuous_fderiv (by simp)).norm
    exact norm_fderiv_le_closedBall_of_ball hcont hbound_open z hz

end RieszChaos.ProofsB.M2RadiusOne
