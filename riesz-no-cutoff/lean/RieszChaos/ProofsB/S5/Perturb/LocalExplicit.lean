module

public import RieszChaos.ProofsB.S5.Perturb.StepPerturb
public import RieszChaos.ProofsB.S5.Local.S5IndependentDerivExplicit

/-!
# Explicit local derivative bound and scaled perturbation

Replaces the `Classical.choose`-based independent derivative constant
`independentScaledDerivBound` in `testedFamily_local_deriv_bounds` by the
explicit `independentScaledDerivBoundExplicit`.  On the same local scaled
ball we export:

* the derivative norm bound `≤ Dstar` (with explicit `Dstar`), and
* the free-transport perturbation bound
  `‖fderiv scaledPath - freeScaledCLM‖ ≤ 9 * C1 * Dstar * R`
  for every iterate `1 ≤ t ≤ n`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.S5Perturb

open RieszChaos

/-- Explicit `ScaledPathDerivInput` for the independent characteristic family,
with constant `independentScaledDerivBoundExplicit`. -/
noncomputable def independentScaledPathDerivInputExplicit
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {b h lval : ℝ} (hb : 0 < b) (_hl : 0 < lval) (hhpos : 0 < h) (hh1 : h ≤ 1)
    (hbh : b ≤ h) :
    ScaledPathDerivInput b h lval (fun r z => independentPath Φ s r z) 1 where
  D := fun m => if m = 1 then independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hf.toBaseProfile else 0
  D_nonneg := fun m => by
    by_cases hm : m = 1
    · simp only [hm, ↓reduceIte]
      exact independentScaledDerivBoundExplicit_nonneg (α := α) (T := T) (f := f) hf.toBaseProfile
    · simp [hm]
  contDiff := fun r hr =>
    contDiff_scaledPath_independent hΦ hs hh1 hr
  deriv := fun r hr m hm1 hmj z => by
    have hm : m = 1 := by omega
    subst hm
    simp only [↓reduceIte]
    rw [pow_zero, mul_one, norm_iteratedFDeriv_one]
    exact independentScaledDerivBoundExplicit_spec (α := α) (T := T) (f := f) (Φ := Φ)
      hf.toBaseProfile hΦ hs hT hb hhpos hh1 hbh r hr z

set_option maxHeartbeats 600000 in
/-- Explicit variant of `testedFamily_local_deriv_bounds` with
`independentScaledDerivBoundExplicit` in place of the chosen independent
constant, and with the free-transport derivative perturbation included. -/
theorem testedFamily_local_deriv_bounds_explicit
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {ε₀ εb : ℝ} (_hε₀0 : 0 ≤ ε₀)
    (hclose0 : ∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q
          (scalePhase (signBPrime row N) (signH row N) (Z start)) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z start))‖ ≤ ε₀)
    (hBclose : ∀ k : Fin N, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
          (backgroundPath α χ row flow.Φ n s N i j n k q Z) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z k))‖ ≤ εb)
    (hsmall : 9 * (hQ.C 1) * ((C + 1) * predictionTarget row N 0) < 1)
    (hεsmall : signBPrime row N * (ε₀ + εb) * (predictionP row + 1) ≤
      signB row N / 4) :
    let R : ℝ := (C + 1) * predictionTarget row N 0
    let Dstar : ℝ :=
      max (independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hf.toBaseProfile)
        (2 / (1 - 9 * (hQ.C 1) * R))
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
        (∑ k ∈ predictionIndexSet i j,
          predictionHAt row N (signB row N) flow.Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N)
              (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤ R) ∧
      (∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ Dstar) ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
        ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) ρ,
          ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j start Z t) q) z -
            freeScaledCLM (signH row N) q‖ ≤
            9 * (hQ.C 1) * Dstar * R) := by
  classical
  let b : ℝ := signBPrime row N
  let hsH : ℝ := signH row N
  let S : Finset (Fin N) := predictionIndexSet i j
  let w₂ : Fin N → Phase := fun k => scalePhase b hsH (Z k)
  let R : ℝ := (C + 1) * predictionTarget row N 0
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < hsH := signH_pos'' row hN
  have hhle : hsH ≤ 1 := signH_le_one'' row hrow hN
  have hrowb := signBPrime_le_signB_le_signH row hrow hN
  have hb_le_bc : b ≤ signB row N := hrowb.1
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ hsH := hrowb.2
  have hb_le_h : b ≤ hsH := le_trans hb_le_bc hlh
  have hR0 : 0 ≤ R := by
    have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    dsimp [R]
    positivity
  let Dind : ℝ := independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hf.toBaseProfile
  have hDind0 : 0 ≤ Dind :=
    independentScaledDerivBoundExplicit_nonneg (α := α) (T := T) (f := f) hf.toBaseProfile
  have hDind : ∀ q ∈ Set.Icc (0 : ℝ) hsH, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b hsH (fun r z => independentPath flow.Φ s r z) q) z‖ ≤ Dind :=
    independentScaledDerivBoundExplicit_spec (α := α) (T := T) (f := f)
      (Φ := flow.Φ) hf.toBaseProfile flow.characteristic hs hT
      hbpos hhpos hhle hb_le_h
  let Kloc : ℝ := 9 * (hQ.C 1) * R
  have hK0 : 0 ≤ Kloc := by
    dsimp [Kloc]
    exact mul_nonneg (mul_nonneg (by norm_num) (hQ.C_nonneg 1)) hR0
  have hK1 : Kloc < 1 := by simpa [Kloc, R] using hsmall
  let Dstar : ℝ := max Dind (2 / (1 - Kloc))
  have hDstar0 : 0 ≤ Dstar := le_trans hDind0 (le_max_left _ _)
  have hDind_le : Dind ≤ Dstar := le_max_left _ _
  have hDfix : 2 + Kloc * Dstar ≤ Dstar := by
    have hone : 0 < 1 - Kloc := sub_pos.mpr hK1
    have hge : 2 / (1 - Kloc) ≤ Dstar := le_max_right _ _
    have h2 : 2 ≤ (1 - Kloc) * Dstar := by
      calc (2 : ℝ) = (1 - Kloc) * (2 / (1 - Kloc)) := by field_simp [hone.ne']
        _ ≤ (1 - Kloc) * Dstar := mul_le_mul_of_nonneg_left hge hone.le
    nlinarith
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  let den : ℝ := 8 * signBPrime row N * (predictionP row + 1) * (Dstar + Dind + 1)
  have hdenpos : 0 < den := by
    have hDsumpos : 0 < Dstar + Dind + 1 := by linarith [hDstar0, hDind0]
    have hbp : 0 < signBPrime row N := signBPrime_pos' row hN
    dsimp [den]
    positivity
  obtain ⟨ρrow, hρrowpos, hρrow⟩ := exists_ball_rowSum_good_scaled
    (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
    hrow hN hs hT hC hgood hstart hother hne 0 (predictionRadii_zero row N).symm
  let ρ : ℝ := min ρrow (signB row N / den)
  have hρrow_le : ρ ≤ ρrow := min_le_left _ _
  have hρsmall : ρ ≤ signB row N / den := min_le_right _ _
  have hDsumpos : 0 < Dstar + Dind + 1 := by linarith [hDstar0, hDind0]
  have hρpos : 0 < ρ := by
    refine lt_min hρrowpos ?_
    exact div_pos hlpos hdenpos
  refine ⟨ρ, hρpos, ?_, ?_⟩
  · intro z hz
    have hzrow : z ∈ Metric.ball (scalePhase b hsH (Z start)) ρrow :=
      Metric.ball_subset_ball hρrow_le hz
    have hzsum := hρrow z hzrow
    have hw : ∀ k : Fin N, unscalePhase b hsH (scalePhase b hsH (Z k)) = Z k :=
      fun k => unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z k)
    simpa [b, hsH, S, hw, R] using hzsum
  · obtain ⟨H, hJcontAll⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
      (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
      n i j start Z hstart
    have hScontAll : ∀ t : ℕ, ∀ x : Phase, ContinuousOn (fun q : ℝ =>
        scaledPath b hsH (testedFamily α χ row flow.Φ n s N i j start Z t) q x)
        (Set.Icc (0 : ℝ) hsH) :=
      fun t x => continuousOn_scaledPath_testedFamily (Φ := flow.Φ)
        flow.characteristic hχ hrow hN hs hT n i j start Z t x
    have hBcontAll : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
        backgroundPath α χ row flow.Φ n s N i j n k q Z) (Set.Icc (0 : ℝ) hsH) :=
      fun k => continuousOn_backgroundPath_final (Φ := flow.Φ)
        flow.characteristic hχ hrow hN hs hT n i j Z k
    let H0 : ScaledPathDerivInput b hsH (signB row N)
        (fun r z => independentPath flow.Φ s r z) 1 :=
      independentScaledPathDerivInputExplicit (α := α) (T := T) (f := f)
        (Φ := flow.Φ) hf flow.characteristic hs hT hbpos hlpos hhpos hhle hb_le_h
    have hmain : ∀ t : ℕ, t ≤ n →
        ((∀ q ∈ Set.Icc (0 : ℝ) hsH, ∀ z ∈ Metric.ball (scalePhase b hsH (Z start)) ρ,
          ‖fderiv ℝ (scaledPath b hsH
            (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ Dstar) ∧
         (1 ≤ t → ∀ q ∈ Set.Icc (0 : ℝ) hsH,
          ∀ z ∈ Metric.ball (scalePhase b hsH (Z start)) ρ,
          ‖fderiv ℝ (scaledPath b hsH
              (testedFamily α χ row flow.Φ n s N i j start Z t) q) z -
            freeScaledCLM hsH q‖ ≤ 9 * (hQ.C 1) * Dstar * R)) := by
      intro t
      induction t with
      | zero =>
        intro _
        constructor
        · intro q hq z _hz
          have hfun : testedFamily α χ row flow.Φ n s N i j start Z 0 =
              fun r z => independentPath flow.Φ s r z := by
            funext r z
            exact testedFamily_zero α χ row flow.Φ n s N i j start Z r z
          have hb := hDind q hq z
          have hb' : ‖fderiv ℝ (scaledPath b hsH
              (testedFamily α χ row flow.Φ n s N i j start Z 0) q) z‖ ≤ Dind := by
            simpa [hfun] using hb
          exact hb'.trans hDind_le
        · intro ht
          omega
      | succ t ih =>
        intro ht
        have htle : t ≤ n := Nat.le_of_succ_le ht
        obtain ⟨hDt, _hPt⟩ := ih htle
        have hclose_rel : ∀ k ∈ S, ∀ z' ∈ Metric.ball (scalePhase b hsH (Z start)) ρ,
            ∀ r ∈ Set.Icc (0 : ℝ) hsH,
              ‖scaledRelativePath b hsH
                  (testedFamily α χ row flow.Φ n s N i j start Z t)
                  (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z) r
                  (z', w₂ k) -
                scaledRelativePath b hsH
                  (fun r z => independentPath flow.Φ s r z)
                  (fun r z => independentPath flow.Φ s r z) r (z', w₂ k)‖ ≤
                ε₀ + εb + (Dstar + Dind) * ρ := by
          intro k hk z' hz' r hr
          have hrelbound := scaledRelativePath_close_on_ball
            (Φ := flow.Φ) (s := s) (b := b) (h := hsH) (lval := signB row N)
            (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
            (hindsrc := H0) (h₁ := H t)
            (z₀ := scalePhase b hsH (Z start)) (w₂ := w₂ k) hρpos
            hDstar0 hDind0
            (fun q' hq' z'' hz'' => hDt q' hq' z'' hz'')
            (fun q' hq' z'' hz'' => hDind q' hq' z'')
            (hclose0 t htle)
            (by
              intro q' hq'
              have hbq := hBclose k q' hq'
              simpa [b, hsH, w₂, scaledPath] using hbq)
            hz' r hr
          have hsum : ε₀ + (Dstar + Dind) * ρ + εb =
              ε₀ + εb + (Dstar + Dind) * ρ := by ring
          exact hrelbound.trans_eq hsum
        have hMcomp : ∀ k ∈ S, ∀ z' ∈ Metric.ball (scalePhase b hsH (Z start)) ρ,
            MajorantComparable row N (signB row N) b hsH 9 flow.Φ
              (testedFamily α χ row flow.Φ n s N i j start Z t)
              (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z)
              s (z', w₂ k) := by
          intro k hk z' hz'
          have hbasepos : 0 < 8 * signBPrime row N * (predictionP row + 1) := by
            have hbp := signBPrime_pos' row hN
            positivity
          have hderiv_le : signBPrime row N * (predictionP row + 1) *
              ((Dstar + Dind) * ρ) ≤ signB row N / 8 := by
            have h1 : Dstar + Dind ≤ Dstar + Dind + 1 := by linarith
            have h2 : (Dstar + Dind) * ρ ≤ (Dstar + Dind + 1) * ρ :=
              mul_le_mul_of_nonneg_right h1 hρpos.le
            have h3 : (Dstar + Dind + 1) * ρ ≤
                signB row N / (8 * signBPrime row N * (predictionP row + 1)) := by
              calc (Dstar + Dind + 1) * ρ ≤
                  (Dstar + Dind + 1) * (signB row N / den) :=
                    mul_le_mul_of_nonneg_left hρsmall hDsumpos.le
                _ = signB row N / (8 * signBPrime row N * (predictionP row + 1)) := by
                    dsimp [den]
                    field_simp [hDsumpos.ne', hbasepos.ne']
            have h4 : (Dstar + Dind) * ρ ≤
                signB row N / (8 * signBPrime row N * (predictionP row + 1)) := le_trans h2 h3
            calc signBPrime row N * (predictionP row + 1) * ((Dstar + Dind) * ρ)
                ≤ signBPrime row N * (predictionP row + 1) *
                    (signB row N / (8 * signBPrime row N * (predictionP row + 1))) :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = signB row N / 8 := by
                  have hb'ne : signBPrime row N ≠ 0 := (signBPrime_pos' row hN).ne'
                  have hp1ne : predictionP row + 1 ≠ 0 := by linarith [hPpos]
                  field_simp [hb'ne, hp1ne]
          have hthreshold : signBPrime row N *
              (ε₀ + εb + (Dstar + Dind) * ρ) * (predictionP row + 1) ≤ signB row N / 2 := by
            have hterm1 : signBPrime row N * (ε₀ + εb) * (predictionP row + 1) ≤
                signB row N / 4 := hεsmall
            have hb'pos : 0 < signBPrime row N := signBPrime_pos' row hN
            have hp1pos : 0 < predictionP row + 1 := by linarith [hPpos]
            have hterm2 : signBPrime row N * ((Dstar + Dind) * ρ) * (predictionP row + 1) ≤
                signB row N / 8 := by
              calc signBPrime row N * ((Dstar + Dind) * ρ) * (predictionP row + 1)
                  = signBPrime row N * (predictionP row + 1) * ((Dstar + Dind) * ρ) := by ring
                _ ≤ signB row N / 8 := hderiv_le
            have hexpand : signBPrime row N * (ε₀ + εb + (Dstar + Dind) * ρ) * (predictionP row + 1) =
                signBPrime row N * (ε₀ + εb) * (predictionP row + 1) +
                  signBPrime row N * ((Dstar + Dind) * ρ) * (predictionP row + 1) := by ring
            rw [hexpand]
            linarith [hterm1, hterm2, hlpos]
          exact majorantComparable_of_scaledRelative_close
            (Φ := flow.Φ) hd hrow hN hlpos hlh hthreshold (hclose_rel k hk z' hz')
        have hRowBall : ∀ z' ∈ Metric.ball (scalePhase b hsH (Z start)) ρ,
            (∑ k ∈ S,
              predictionHAt row N (signB row N) flow.Φ s
                (unscalePhase b hsH z') (unscalePhase b hsH (w₂ k))) ≤ R := by
          intro z' hz'
          have hzrow : z' ∈ Metric.ball (scalePhase b hsH (Z start)) ρrow :=
            Metric.ball_subset_ball hρrow_le hz'
          have hzsum := hρrow z' hzrow
          have hw : ∀ k : Fin N, unscalePhase b hsH (w₂ k) = Z k := by
            intro k
            exact unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z k)
          calc (∑ k ∈ S,
                predictionHAt row N (signB row N) flow.Φ s
                  (unscalePhase b hsH z') (unscalePhase b hsH (w₂ k)))
              = ∑ k ∈ predictionIndexSet i j,
                  predictionHAt row N (signB row N) flow.Φ s
                    (unscalePhase b hsH z') (Z k) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [hw k]
            _ ≤ R := by simpa [R] using hzsum
        constructor
        · intro q hq z hz
          have hstep := testedFamily_step_fderiv_bound_local
            (flow := flow) (s := s) (N := N) (Z := Z)
            hα hχ hrow hd hN hs hT n i j start hstart hQ (H t)
            (hScontAll t) (hJcontAll t) hBcontAll
            (z₀ := scalePhase b hsH (Z start)) (ρ := ρ) (D := Dstar) (R := R)
            hDstar0 hR0 hDt hRowBall hMcomp q hq z hz
          have hfix' : 2 + 9 * (hQ.C 1) * Dstar * R ≤ Dstar := by
            have hmul : 9 * (hQ.C 1) * Dstar * R = Kloc * Dstar := by
              dsimp [Kloc]; ring
            rw [hmul]
            exact hDfix
          exact hstep.trans hfix'
        · intro _ q hq z hz
          exact norm_fderiv_testedFamily_succ_sub_freeScaledCLM_le
            (flow := flow) (s := s) (N := N) (Z := Z)
            hα hχ hrow hd hN hs hT n i j start hstart hQ (H t)
            (hScontAll t) (hJcontAll t) hBcontAll
            (z₀ := scalePhase b hsH (Z start)) (ρ := ρ) (D := Dstar) (R := R)
            hDstar0 hR0 hDt hRowBall hMcomp q hq z hz
    constructor
    · intro t ht q hq z hz
      have h := (hmain t ht).1 q hq z hz
      simpa only [b, hsH, Dstar, R, Kloc, Dind] using h
    · intro t ht1 ht q hq z hz
      have h := (hmain t ht).2 ht1 q hq z hz
      simpa only [b, hsH, Dstar, R, Kloc, Dind] using h

end RieszChaos.S5Perturb
