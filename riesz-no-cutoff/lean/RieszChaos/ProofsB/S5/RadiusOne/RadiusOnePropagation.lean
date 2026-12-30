module

public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOneArith
public import RieszChaos.ProofsB.S5.Local.S5LocalGoodChain

/-!
# Finite-step propagation on the unit scaled ball

This is the radius-parametric core of `testedFamily_local_deriv_bounds` with
the radius fixed to `1`, the explicit `N`-independent independent derivative
bound `m2IndependentDerivBound`, and the row-sum persistence and majorant
threshold supplied as explicit hypotheses.  In particular it is *not* an
existential `∃ ρ > 0` statement: the ball is the unit scaled ball, exactly the
one appearing in `S5FiberInput.good_zone`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos

/-- **Unit-ball finite-step local derivative propagation.**  On the unit
scaled ball around the good centre, if the good row sum persists, the
majorant threshold holds at radius one, and the contraction factor is `< 1`,
then every tested iterate `t ≤ n` has first-derivative norm bounded by the
explicit constant `m2Dstar`. -/
theorem testedFamily_local_deriv_bounds_unit
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (hother : other = i ∨ other = j)
    (hne : start ≠ other)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {ε₀ εb : ℝ}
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
    (hRowBall : ∀ z ∈ Metric.ball
        (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
      (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
        (C + 1) * predictionTarget row N 0)
    (hsmall : 9 * (hQ.C 1) * ((C + 1) * predictionTarget row N 0) < 1)
    (hthresh : signBPrime row N *
        (ε₀ + εb + (m2Dstar (α := α) (T := T) (f := f) hf row N C (hQ.C 1) +
          m2IndependentDerivBound (α := α) (T := T) (f := f) hf)) *
        (predictionP row + 1) ≤ signB row N / 2) :
    ∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z ∈ Metric.ball (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤
        m2Dstar (α := α) (T := T) (f := f) hf row N C (hQ.C 1) := by
  classical
  let b : ℝ := signBPrime row N
  let hsH : ℝ := signH row N
  let S : Finset (Fin N) := predictionIndexSet i j
  let R : ℝ := (C + 1) * predictionTarget row N 0
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < hsH := signH_pos'' row hN
  have hhle : hsH ≤ 1 := signH_le_one'' row hrow hN
  have hrowb := signBPrime_le_signB_le_signH row hrow hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ hsH := hrowb.2
  have hb_le_h : b ≤ hsH := le_trans hrowb.1 hrowb.2
  have hR0 : 0 ≤ R := by
    have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    dsimp [R]
    positivity
  let Dind : ℝ := m2IndependentDerivBound (α := α) (T := T) (f := f) hf
  have hDind0 : 0 ≤ Dind := m2IndependentDerivBound_nonneg (α := α) (T := T) (f := f) hf
  have hDind : ∀ q ∈ Set.Icc (0 : ℝ) hsH, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b hsH (fun r z => independentPath flow.Φ s r z) q) z‖ ≤
        Dind := by
    intro q hq z
    simpa [b, hsH, Dind, m2IndependentDerivBound] using
      independentScaledDerivBoundExplicit_spec (α := α) (T := T) (f := f)
        (Φ := flow.Φ) hf.toBaseProfile flow.characteristic hs hT hbpos hhpos hhle hb_le_h
        q hq z
  let Kloc : ℝ := 9 * (hQ.C 1) * R
  have hK0 : 0 ≤ Kloc := by
    have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
    dsimp [Kloc]
    positivity
  have hK1 : Kloc < 1 := by simpa [Kloc, R] using hsmall
  let Dstar : ℝ := max Dind (2 / (1 - Kloc))
  have hDstar_eq : Dstar =
      m2Dstar (α := α) (T := T) (f := f) hf row N C (hQ.C 1) := by
    dsimp [Dstar, m2Dstar, Dind, Kloc, R]
  have hDstar0 : 0 ≤ Dstar := le_trans hDind0 (le_max_left _ _)
  have hDind_le : Dind ≤ Dstar := le_max_left _ _
  have hDfix : 2 + Kloc * Dstar ≤ Dstar := by
    have hone : 0 < 1 - Kloc := sub_pos.mpr hK1
    have hge : 2 / (1 - Kloc) ≤ Dstar := le_max_right _ _
    have h2 : 2 ≤ (1 - Kloc) * Dstar := by
      calc (2 : ℝ) = (1 - Kloc) * (2 / (1 - Kloc)) := by field_simp [hone.ne']
        _ ≤ (1 - Kloc) * Dstar := mul_le_mul_of_nonneg_left hge hone.le
    nlinarith
  rw [← hDstar_eq]
  obtain ⟨H, hJcontAll⟩ := testedFamily_step_inputs_all (α := α) (T := T) (f := f)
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
    independentScaledPathDerivInputUniform hα hf flow.characteristic hs
      hbpos hlpos hhpos hhle hb_le_h
  have hmain : ∀ t : ℕ, t ≤ n →
      ∀ q ∈ Set.Icc (0 : ℝ) hsH, ∀ z ∈ Metric.ball (scalePhase b hsH (Z start)) 1,
        ‖fderiv ℝ (scaledPath b hsH
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ Dstar := by
    intro t
    induction t with
    | zero =>
      intro _ q hq z _hz
      have hfun : testedFamily α χ row flow.Φ n s N i j start Z 0 =
          fun r z => independentPath flow.Φ s r z := by
        funext r z
        exact testedFamily_zero α χ row flow.Φ n s N i j start Z r z
      have hb := hDind q hq z
      have hb' : ‖fderiv ℝ (scaledPath b hsH
          (testedFamily α χ row flow.Φ n s N i j start Z 0) q) z‖ ≤ Dind := by
        simpa [hfun] using hb
      exact hb'.trans hDind_le
    | succ t ih =>
      intro ht q hq z hz
      have htle : t ≤ n := Nat.le_of_succ_le ht
      have hDt : ∀ q' ∈ Set.Icc (0 : ℝ) hsH,
          ∀ z' ∈ Metric.ball (scalePhase b hsH (Z start)) 1,
            ‖fderiv ℝ (scaledPath b hsH
              (testedFamily α χ row flow.Φ n s N i j start Z t) q') z'‖ ≤ Dstar :=
        ih htle
      have hclose_rel : ∀ k ∈ S, ∀ z' ∈ Metric.ball (scalePhase b hsH (Z start)) 1,
          ∀ r ∈ Set.Icc (0 : ℝ) hsH,
            ‖scaledRelativePath b hsH
                (testedFamily α χ row flow.Φ n s N i j start Z t)
                (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z) r
                (z', scalePhase b hsH (Z k)) -
              scaledRelativePath b hsH
                (fun r z => independentPath flow.Φ s r z)
                (fun r z => independentPath flow.Φ s r z) r
                (z', scalePhase b hsH (Z k))‖ ≤
              ε₀ + εb + (Dstar + Dind) := by
        intro k hk z' hz' r hr
        have hrelbound := scaledRelativePath_close_on_ball
          (Φ := flow.Φ) (s := s) (b := b) (h := hsH) (lval := signB row N)
          (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
          (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
          (hindsrc := H0) (h₁ := H t)
          (z₀ := scalePhase b hsH (Z start)) (w₂ := scalePhase b hsH (Z k))
          (ρ := 1) zero_lt_one hDstar0 hDind0
          (fun q' hq' z'' hz'' => hDt q' hq' z'' hz'')
          (fun q' hq' z'' _ => hDind q' hq' z'')
          (hclose0 t htle)
          (by
            intro q' hq'
            have hbq := hBclose k q' hq'
            simpa [b, hsH, scaledPath] using hbq)
          hz' r hr
        have hsum : ε₀ + (Dstar + Dind) * 1 + εb =
            ε₀ + εb + (Dstar + Dind) := by ring
        exact hrelbound.trans_eq hsum
      have hMcomp : ∀ k ∈ S, ∀ z' ∈ Metric.ball (scalePhase b hsH (Z start)) 1,
          MajorantComparable row N (signB row N) b hsH 9 flow.Φ
            (testedFamily α χ row flow.Φ n s N i j start Z t)
            (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z)
            s (z', scalePhase b hsH (Z k)) := by
        intro k hk z' hz'
        have hthresh' : signBPrime row N *
            (ε₀ + εb + (Dstar + Dind)) * (predictionP row + 1) ≤ signB row N / 2 := by
          simpa [b, hsH, Dstar, Dind, m2Dstar, Kloc, R] using hthresh
        refine majorantComparable_of_scaledRelative_close (Φ := flow.Φ)
          (lval := signB row N) hd hrow hN hlpos hlh hthresh' (hclose_rel k hk z' hz')
      have hstep := testedFamily_step_fderiv_bound_local
        (flow := flow) (s := s) (N := N) (Z := Z)
        hα hχ hrow hd hN hs hT n i j start hstart hQ (H t)
        (hScontAll t) (hJcontAll t) hBcontAll
        (z₀ := scalePhase b hsH (Z start)) (ρ := 1) (D := Dstar) (R := R)
        hDstar0 hR0 hDt (by simpa [S, b, hsH] using hRowBall) hMcomp q hq z hz
      have hfix' : 2 + 9 * (hQ.C 1) * Dstar * R ≤ Dstar := by
        have hmul : 9 * (hQ.C 1) * Dstar * R = Kloc * Dstar := by
          dsimp [Kloc]; ring
        rw [hmul]
        exact hDfix
      exact hstep.trans hfix'
  intro t ht q hq z hz
  have htbound := hmain t ht q hq z hz
  simpa [b, hsH] using htbound

end RieszChaos.ProofsB.M2RadiusOne
