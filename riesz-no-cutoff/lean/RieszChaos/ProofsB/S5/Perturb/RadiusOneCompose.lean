module

public import RieszChaos.ProofsB.S5.Perturb.Combined
public import RieszChaos.ProofsB.S5.Perturb.RadiusOnePerturb
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneAll

/-!
# Radius-one perturbation theorem from m2's unit-ball derivative bound

Composes m2's `eventually_testedFamily_local_deriv_bounds_of_good_radius_one`
with the one-step perturbation estimate to get, eventually for all good
configurations, the free-transport derivative perturbation on the **closed**
unit scaled ball, with an explicit `N`-independent derivative constant.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos
open RieszChaos.ProofsB.M2RadiusOne

/-- Eventual form of the radius-one perturbation estimate, uniformly in the
time, configuration, iteration count and indices. -/
theorem eventually_testedFamily_closedBall_one_perturbation_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (Z : Config N), PredictionGood 1 α T f χ flow s N Z →
      ∀ (n : ℕ), 1 ≤ n → ∀ (i j start other : Fin N),
        (start = i ∨ start = j) → (other = i ∨ other = j) → start ≠ other →
        ∀ t : ℕ, 1 ≤ t → t ≤ n →
          ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
            ∀ z ∈ Metric.closedBall
                (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
              ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
                  (testedFamily α χ row flow.Φ n s N i j start Z t) q) z -
                freeScaledCLM (signH row N) q‖ ≤
              9 * forceOrderOneMajorant α χ hχ row *
                max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 *
                (2 * predictionTarget row N 0) := by
  let M : ℝ := forceOrderOneMajorant α χ hχ row
  have hM0 : 0 ≤ M := forceOrderOneMajorant_nonneg hα hχ row hd
  let Dind : ℝ := m2IndependentDerivBound (α := α) (T := T) (f := f) hf
  have hDind0 : 0 ≤ Dind := m2IndependentDerivBound_nonneg (α := α) (T := T) (f := f) hf
  let Dbound : ℝ := max Dind 4
  have hDbound0 : 0 ≤ Dbound := le_trans hDind0 (le_max_left _ _)
  let P1 : ℝ := predictionP row + 1
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hP1pos : 0 < P1 := by dsimp [P1]; linarith
  have hM2 := eventually_testedFamily_local_deriv_bounds_of_good_radius_one
    (flow := flow) hα hχ hf hrow hd hdα
  have hbundle : ∀ᶠ N : ℕ in atTop,
      LocalSmallnessCore row N 1 M M :=
    eventually_local_smallness_bundle_explicit hα hχ row hrow
      (C := 1) zero_le_one
  have hDstar_le : ∀ᶠ N : ℕ in atTop,
      m2Dstar (α := α) (T := T) (f := f) hf row N 1 M ≤ Dbound :=
    eventually_m2Dstar_le (α := α) (T := T) (f := f) hf row hrow hM0
  have hT0ev : ∀ᶠ N : ℕ in atTop,
      2 * (1 : ℝ) * predictionTarget row N 0 * (predictionP row + 1) ≤ 1 / 8 := by
    have hlim : Tendsto (fun N : ℕ =>
        2 * (1 : ℝ) * (predictionP row + 1) * predictionTarget row N 0)
        atTop (𝓝 0) := by
      simpa using (tendsto_predictionTarget_zero_zero row hrow).const_mul
        (2 * (1 : ℝ) * (predictionP row + 1))
    have hle := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    filter_upwards [hle] with N hN
    calc 2 * (1 : ℝ) * predictionTarget row N 0 * (predictionP row + 1)
        = 2 * (1 : ℝ) * (predictionP row + 1) * predictionTarget row N 0 := by ring
      _ ≤ 1 / 8 := hN
  have hT1ev : ∀ᶠ N : ℕ in atTop,
      2 * (1 : ℝ) * (predictionTarget row N 1 *
        (signBPrime row N / signB row N)) * (predictionP row + 1) ≤ 1 / 8 := by
    have hlim : Tendsto (fun N : ℕ =>
        2 * (1 : ℝ) * (predictionP row + 1) *
          (predictionTarget row N 1 * (signBPrime row N / signB row N)))
        atTop (𝓝 0) := by
      simpa using (predictionTarget_one_mul_invRatio_tendsto_zero row hrow).const_mul
        (2 * (1 : ℝ) * (predictionP row + 1))
    have hle := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    filter_upwards [hle] with N hN
    calc 2 * (1 : ℝ) * (predictionTarget row N 1 *
          (signBPrime row N / signB row N)) * (predictionP row + 1)
        = 2 * (1 : ℝ) * (predictionP row + 1) *
            (predictionTarget row N 1 * (signBPrime row N / signB row N)) := by ring
      _ ≤ 1 / 8 := hN
  have hDerThr : ∀ᶠ N : ℕ in atTop,
      signBPrime row N * ((Dbound + Dind) * (predictionP row + 1)) ≤
        signB row N / 4 := by
    have hc : 0 ≤ (Dbound + Dind) * (predictionP row + 1) := by
      positivity
    simpa [mul_assoc] using
      eventually_signBPrime_mul_le_div row hrow
        (c := (Dbound + Dind) * (predictionP row + 1)) hc (d := 4) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hM2, hbundle, hDstar_le,
    hT0ev, hT1ev, hDerThr]
    with N hN hM2N hCore hDle hT0N hT1N hDerN
  intro s hs hT Z hgood n hn i j start other hstart hother hne
    t ht1 ht q hq z hz
  let hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1 :=
    orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN
  let hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1 :=
    orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN
  have hCQ : hQ0.C 1 = M ∧ hQ1.C 1 = M :=
    orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN
  have hCore' : LocalSmallnessCore row N 1 (hQ0.C 1) (hQ1.C 1) :=
    local_smallness_actual_structures hα hχ row hrow hd hdα hN hCore
  obtain ⟨hrowZone, hderZone⟩ := hM2N s hs hT Z hgood n i j start other
    hstart hother hne
  obtain ⟨hclose0, hBclose⟩ := testedFamily_closeness_of_good (flow := flow)
    (s := s) (C := 1) (N := N) (Z := Z) hα hχ hf hrow hd hN hs hT
    zero_le_one hgood hQ0 hQ1 hstart hother hne hn
    hCore'.1 hCore'.2.1 hCore'.2.2.1 hCore'.2.2.2.1
    hCore'.2.2.2.2.1 hCore'.2.2.2.2.2.1
  have hRow : ∀ z' ∈ Metric.closedBall
      (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
      (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z')
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
        (1 + 1 : ℝ) * predictionTarget row N 0 := by
    intro z' hz'
    have := hrowZone z' hz'
    simpa [show (1 + 1 : ℝ) = 2 by norm_num] using this
  have hD : ∀ t' : ℕ, t' ≤ n → ∀ q' ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z' ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t') q') z'‖ ≤
          m2Dstar (α := α) (T := T) (f := f) hf row N 1 M := by
    intro t' ht' q' hq' z' hz'
    have h := hderZone t' ht' q' hq' z' hz'
    simpa [hCQ.1] using h
  have hDind : ∀ q' ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z' ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q') z'‖ ≤ Dind := by
    intro q' hq' z' _hz'
    have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
    have hhpos : 0 < signH row N := signH_pos'' row hN
    have hh1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
    have hbh : signBPrime row N ≤ signH row N :=
      le_trans (signBPrime_le_signB_le_signH row hrow hN).1
        (signBPrime_le_signB_le_signH row hrow hN).2
    simpa [Dind, m2IndependentDerivBound] using
      independentScaledDerivBoundExplicit_spec (α := α) (T := T) (f := f)
        (Φ := flow.Φ) hf.toBaseProfile flow.characteristic hs hT
        hbpos hhpos hh1 hbh q' hq' z'
  have hD0 : 0 ≤ m2Dstar (α := α) (T := T) (f := f) hf row N 1 M := by
    dsimp [m2Dstar]
    exact le_trans hDind0 (le_max_left _ _)
  have hDsum_le : m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind ≤
      Dbound + Dind := by
    have hdle : m2Dstar (α := α) (T := T) (f := f) hf row N 1 M ≤ Dbound := by
      simpa [M] using hDle
    linarith
  have hthresh : signBPrime row N *
      (2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0) +
        2 * (1 * predictionTarget row N 1) +
        (m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind)) *
      (predictionP row + 1) ≤ signB row N / 2 := by
    have hbpos : 0 < signB row N := signB_pos' row hN
    have hbp_pos : 0 < signBPrime row N := signBPrime_pos' row hN
    have hbp_ne : signBPrime row N ≠ 0 := hbp_pos.ne'
    have hb_ne : signB row N ≠ 0 := hbpos.ne'
    -- expand the left side into three terms
    have hexp : signBPrime row N *
        (2 * (signB row N / signBPrime row N) * (1 * predictionTarget row N 0) +
          2 * (1 * predictionTarget row N 1) +
          (m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind)) *
        (predictionP row + 1) =
        2 * predictionTarget row N 0 * signB row N * (predictionP row + 1) +
        2 * predictionTarget row N 1 * signBPrime row N * (predictionP row + 1) +
        signBPrime row N * (m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind) *
          (predictionP row + 1) := by
      field_simp [hbp_ne, hb_ne]
    rw [hexp]
    have hterm1 : 2 * predictionTarget row N 0 * signB row N * (predictionP row + 1) ≤
        signB row N / 8 := by
      calc 2 * predictionTarget row N 0 * signB row N * (predictionP row + 1)
          = signB row N * (2 * (1 : ℝ) * predictionTarget row N 0 *
              (predictionP row + 1)) := by ring
        _ ≤ signB row N * (1 / 8) := mul_le_mul_of_nonneg_left hT0N hbpos.le
        _ = signB row N / 8 := by ring
    have hterm2 : 2 * predictionTarget row N 1 * signBPrime row N *
          (predictionP row + 1) ≤ signB row N / 8 := by
      have hrat : signBPrime row N = signB row N *
          (signBPrime row N / signB row N) := by field_simp [hb_ne]
      calc 2 * predictionTarget row N 1 * signBPrime row N * (predictionP row + 1)
          = signB row N * (2 * (1 : ℝ) * (predictionTarget row N 1 *
              (signBPrime row N / signB row N)) * (predictionP row + 1)) := by
              rw [hrat]
              field_simp [hb_ne]
        _ ≤ signB row N * (1 / 8) := mul_le_mul_of_nonneg_left hT1N hbpos.le
        _ = signB row N / 8 := by ring
    have hterm3 : signBPrime row N *
          (m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind) *
          (predictionP row + 1) ≤ signB row N / 4 := by
      have hmul : signBPrime row N *
          (m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind) *
          (predictionP row + 1) ≤
          signBPrime row N * ((Dbound + Dind) * (predictionP row + 1)) := by
        have h1 : m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind ≤
            Dbound + Dind := hDsum_le
        have h2 : (m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind) *
            (predictionP row + 1) ≤ (Dbound + Dind) * (predictionP row + 1) :=
          mul_le_mul_of_nonneg_right h1 hP1pos.le
        calc signBPrime row N * (m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind) *
              (predictionP row + 1)
            = signBPrime row N * ((m2Dstar (α := α) (T := T) (f := f) hf row N 1 M + Dind) *
                (predictionP row + 1)) := by ring
          _ ≤ signBPrime row N * ((Dbound + Dind) * (predictionP row + 1)) :=
              mul_le_mul_of_nonneg_left h2 hbp_pos.le
      exact hmul.trans (by simpa [M] using hDerN)
    linarith [hterm1, hterm2, hterm3, hbpos]
  have hpert := testedFamily_closedBall_one_perturbation
    (flow := flow) (s := s) (C := 1) (N := N) (Z := Z)
    hα hχ hf hrow hd hdα hN hs hT (hC := zero_le_one)
    n i j start other hstart hother hne hQ0 hD0 hDind0
    hRow hD hDind hclose0 hBclose hthresh
  have h := hpert t ht1 ht q hq z hz
  have hC1 : hQ0.C 1 = M := hCQ.1
  have hDle' : m2Dstar (α := α) (T := T) (f := f) hf row N 1 M ≤ Dbound := by
    simpa [M] using hDle
  -- replace `hQ0.C 1` by `M` and bound `m2Dstar` by `Dbound`
  have hbound : 9 * (hQ0.C 1) * m2Dstar (α := α) (T := T) (f := f) hf row N 1 M *
      ((1 + 1) * predictionTarget row N 0) =
      9 * M * m2Dstar (α := α) (T := T) (f := f) hf row N 1 M *
        ((1 + 1) * predictionTarget row N 0) := by rw [hC1]
  rw [hbound] at h
  have hDbound' : 9 * M * m2Dstar (α := α) (T := T) (f := f) hf row N 1 M *
      ((1 + 1) * predictionTarget row N 0) ≤
      9 * M * Dbound * (2 * predictionTarget row N 0) := by
    have hmul0 : 0 ≤ 9 * M * ((1 + 1) * predictionTarget row N 0) := by
      have ht0 : 0 ≤ predictionTarget row N 0 :=
        (predictionTarget_pos row hrow hN 0).le
      positivity
    have hm := mul_le_mul_of_nonneg_left hDle' hmul0
    calc 9 * M * m2Dstar (α := α) (T := T) (f := f) hf row N 1 M *
          ((1 + 1) * predictionTarget row N 0)
        = (9 * M * ((1 + 1) * predictionTarget row N 0)) *
            m2Dstar (α := α) (T := T) (f := f) hf row N 1 M := by ring
      _ ≤ (9 * M * ((1 + 1) * predictionTarget row N 0)) * Dbound := hm
      _ = 9 * M * Dbound * (2 * predictionTarget row N 0) := by
          have h22 : (1 + 1 : ℝ) = 2 := by norm_num
          rw [h22]; ring
  exact h.trans hDbound'

end RieszChaos.S5Perturb

namespace RieszChaos.S5Perturb

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S5TwoPreimage
open RieszChaos.ProofsB.M2RadiusOne

/-- Explicit `N`-dependent perturbation constant on the radius-one good ball
(after bounding `m2Dstar` by the `N`-independent `max Dind 4`). -/
noncomputable def radiusOneDelta
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (N : ℕ) (C1 : ℝ) : ℝ :=
  9 * C1 * max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 *
    (2 * predictionTarget row N 0)

lemma tendsto_radiusOneDelta_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {C1 : ℝ} :
    Tendsto (fun N : ℕ => radiusOneDelta (α := α) (T := T) hf row N C1)
      atTop (𝓝 0) := by
  have h := (tendsto_predictionTarget_zero_zero row hrow).const_mul
    (9 * C1 * max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 * 2)
  have h' : (fun N : ℕ =>
      9 * C1 * max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 * 2 *
        predictionTarget row N 0) =
      fun N : ℕ => radiusOneDelta (α := α) (T := T) hf row N C1 := by
    funext N
    dsimp [radiusOneDelta]
    ring
  rw [h'] at h
  simpa using h

lemma eventually_radiusOneDelta_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {C1 : ℝ}
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      radiusOneDelta (α := α) (T := T) hf row N C1 ≤ ε :=
  (tendsto_radiusOneDelta_zero (α := α) (T := T) (f := f) hf row hrow).eventually
    (Iic_mem_nhds hε)

lemma tendsto_signH_mul_radiusOneDelta_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {C1 : ℝ}
    (hC1 : 0 ≤ C1) :
    Tendsto (fun N : ℕ => signH row N * radiusOneDelta (α := α) (T := T) hf row N C1)
      atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_radiusOneDelta_zero (α := α) (T := T) (f := f) hf row hrow (C1 := C1))
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
    have hT0 : 0 ≤ predictionTarget row N 0 :=
      (predictionTarget_pos row hrow hN 0).le
    have hD0 : 0 ≤ max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 :=
      le_trans (m2IndependentDerivBound_nonneg (α := α) (T := T) (f := f) hf) (le_max_left _ _)
    dsimp [radiusOneDelta]
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hh0 : 0 ≤ signH row N := (signH_pos'' row hN).le
    have hh1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
    have hδ0 : 0 ≤ radiusOneDelta (α := α) (T := T) hf row N C1 := by
      have hT0 : 0 ≤ predictionTarget row N 0 :=
        (predictionTarget_pos row hrow hN 0).le
      have hD0 : 0 ≤ max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 :=
        le_trans (m2IndependentDerivBound_nonneg (α := α) (T := T) (f := f) hf) (le_max_left _ _)
      dsimp [radiusOneDelta]
      positivity
    exact mul_le_of_le_one_left hδ0 hh1

lemma eventually_signH_mul_radiusOneDelta_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {C1 : ℝ} (hC1 : 0 ≤ C1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      signH row N * radiusOneDelta (α := α) (T := T) hf row N C1 ≤ ε :=
  (tendsto_signH_mul_radiusOneDelta_zero (α := α) (T := T) (f := f) hf row hrow hC1).eventually
    (Iic_mem_nhds hε)

set_option maxHeartbeats 400000 in
/-- **Perturbation on the `fiberGoodZone`.**  For every point in the radius-one
good zone and every positive iterate, the scaled tested-path derivative is
within `radiusOneDelta` of free transport. -/
theorem eventually_fiberGoodZone_perturbation
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ (t : ℕ), 1 ≤ t → t ≤ n →
      ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j j Z t) q)
              (scalePhase (signBPrime row N) (signH row N) z') -
            freeScaledCLM (signH row N) q‖ ≤
          radiusOneDelta (α := α) (T := T) hf row N
            (forceOrderOneMajorant α χ hχ row) := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_testedFamily_closedBall_one_perturbation_of_good
      (flow := flow) hα hχ hf hrow hd hdα] with N hN hEv
  intro s hs hT i j hij Z n hn t ht1 ht q hq z' hz'
  obtain ⟨z, hzgood, hzdist⟩ := hz'
  let W : Config N := Function.update Z j z
  have hgoodW : PredictionGood 1 α T f χ flow s N W := hzgood
  have hWj : W j = z := by simp [W]
  have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hsymm : fiberScaledDist (signBPrime row N) (signH row N) z' z ≤ 1 := by
    rw [fiberScaledDist_symm_m2]
    exact hzdist
  have hmem : scalePhase (signBPrime row N) (signH row N) z' ∈
      Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (W j)) 1 := by
    rw [hWj]
    exact (fiberScaledDist_le_one_iff_mem_closedBall
      (signBPrime row N) (signH row N) hbpos hhpos z' z).mp hsymm
  have hpert := hEv s hs hT W hgoodW n hn i j j i
    (Or.inr rfl) (Or.inl rfl) (Ne.symm hij) t ht1 ht q hq
    (scalePhase (signBPrime row N) (signH row N) z') hmem
  have hfunW : testedFamily α χ row flow.Φ n s N i j j W t =
      testedFamily α χ row flow.Φ n s N i j j Z t := by
    funext r w
    exact testedFamily_update_j (flow := flow) n s N i j Z z t r w
  -- the constant in `hpert` is definitionally `radiusOneDelta`
  simpa [hfunW, radiusOneDelta] using hpert

set_option maxHeartbeats 400000 in
/-- **Exact `S5FiberInput` derivative-field shapes on the radius-one good
zone.**  For every fixed offset `u > 0`, eventually in `N`, the x- and
v-sections of `fiberX` on `fiberGoodZone` satisfy the `1/20` and `u/20`
bounds. -/
theorem eventually_fiberGoodZone_section_deriv_close_twentieth
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {u : ℝ} (hu0 : 0 < u) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T → 0 ≤ T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      u ≤ signH row N →
        ∀ z' ∈ fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          (‖fderiv ℝ (fun x' : Pos =>
              fiberX α χ row flow n s N i j u Z (x', velocity z'))
              (position z') - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ)) ∧
          (‖fderiv ℝ (fun v' : Pos =>
              fiberX α χ row flow n s N i j u Z (position z', v'))
              (velocity z') - u • (1 : Pos →L[ℝ] Pos)‖ ≤ u / 20) := by
  let M : ℝ := forceOrderOneMajorant α χ hχ row
  have hM0 : 0 ≤ M := forceOrderOneMajorant_nonneg hα hχ row hd
  filter_upwards [eventually_ge_atTop 1,
    eventually_fiberGoodZone_perturbation (flow := flow) hα hχ hf hrow hd hdα,
    eventually_radiusOneDelta_le (α := α) (T := T) (f := f) hf row hrow
      (C1 := M) (by norm_num : (0 : ℝ) < 1 / 20),
    eventually_signH_mul_radiusOneDelta_le (α := α) (T := T) (f := f) hf row hrow
      (C1 := M) hM0 (by positivity : (0 : ℝ) < u / 20)]
    with N hN hpert hδ1 hδu
  intro s hs hT i j hij Z n hn huh z' hz'
  have hδ : ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (scalePhase (signBPrime row N) (signH row N) z') -
        freeScaledCLM (signH row N) u‖ ≤
      radiusOneDelta (α := α) (T := T) hf row N M := by
    have htmp := hpert s hs hT i j hij Z n hn n hn le_rfl u
      ⟨hu0.le, huh⟩ z' hz'
    simpa [M] using htmp
  obtain ⟨H, _⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j j Z (Or.inr rfl)
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu0.le, huh⟩
  have hcd : ContDiff ℝ 1 (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u) :=
    (H n).contDiff u huIcc
  have hΓ : HasFDerivAt (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z'))
      (scalePhase (signBPrime row N) (signH row N) z') :=
    (hcd.differentiable (by simp) (scalePhase (signBPrime row N) (signH row N) z')).hasFDerivAt
  have hx := fiberX_x_deriv_close_of_scaled (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  have hv := fiberX_v_deriv_close_of_scaled (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  constructor
  · exact hx.trans hδ1
  · exact hv.trans hδu

end RieszChaos.S5Perturb
