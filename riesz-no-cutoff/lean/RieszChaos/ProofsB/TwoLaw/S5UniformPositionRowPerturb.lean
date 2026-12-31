module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.Uniform.PositionRowPerturb
public import RieszChaos.ProofsB.TwoLaw.S5FiniteStepS5FiniteStepGeom01
public import RieszChaos.ProofsB.TwoLaw.S5PerturbLocalExplicit

/-! Version for two laws of
`RieszChaos.ProofsB.S5.Uniform.PositionRowPerturb`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB.M2RadiusOne

set_option maxHeartbeats 600000 in

theorem testedFamily_closedBall_one_position_perturbation_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : GPath α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (n : ℕ) (i j start other : Fin N)
    (hstart : start = i ∨ start = j) (_hother : other = i ∨ other = j)
    (_hne : start ≠ other)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {D Dind : ℝ} (hD0 : 0 ≤ D) (hDind0 : 0 ≤ Dind)
    (hRow : ∀ z ∈ Metric.closedBall
        (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
      (∑ k ∈ predictionIndexSet i j,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N)
            (scalePhase (signBPrime row N) (signH row N) (Z k)))) ≤
        (C + 1) * predictionTarget row N 0)
    (hD : ∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q) z‖ ≤ D)
    (hDind : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q) z‖ ≤ Dind)
    (hclose0 : ∀ t : ℕ, t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row flow.Φ n s N i j start Z t) q
          (scalePhase (signBPrime row N) (signH row N) (Z start)) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z start))‖ ≤
        2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))
    (hBclose : ∀ k : Fin N, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
          (backgroundPath α χ row flow.Φ n s N i j n k q Z) -
        scaledPath (signBPrime row N) (signH row N)
          (fun r z => independentPath flow.Φ s r z) q
          (scalePhase (signBPrime row N) (signH row N) (Z k))‖ ≤
        2 * (C * predictionTarget row N 1))
    (hthresh : signBPrime row N *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
        2 * (C * predictionTarget row N 1) + (D + Dind)) *
      (predictionP row + 1) ≤ signB row N / 2) :
    ∀ t : ℕ, 1 ≤ t → t ≤ n → ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ z ∈ Metric.closedBall
          (scalePhase (signBPrime row N) (signH row N) (Z start)) 1,
        ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
            (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row flow.Φ n s N i j start Z t) q) z -
              freeScaledCLM (signH row N) q)‖ ≤
        (q / signH row N) *
          (9 * (hQ.C 1) * D * ((C + 1) * predictionTarget row N 0)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let S : Finset (Fin N) := predictionIndexSet i j
  let w₂ : Fin N → Phase := fun k => scalePhase b h (Z k)
  let z₀ : Phase := scalePhase b h (Z start)
  let R : ℝ := (C + 1) * predictionTarget row N 0
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ h := (signBPrime_le_signB_le_signH row hrow hN).2
  have hR0 : 0 ≤ R := by
    have htp : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN 0
    dsimp [R]
    positivity
  obtain ⟨H, hJcontAll⟩ := testedFamily_step_inputs_all_gen (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j start Z hstart
  have hScontAll : ∀ t : ℕ, ∀ x : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath b h (testedFamily α χ row flow.Φ n s N i j start Z t) q x)
      (Set.Icc (0 : ℝ) h) :=
    fun t x => continuousOn_scaledPath_testedFamily (Φ := flow.Φ)
      flow.characteristic hχ hrow hN hs hT n i j start Z t x
  have hBcontAll : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
      backgroundPath α χ row flow.Φ n s N i j n k q Z) (Set.Icc (0 : ℝ) h) :=
    fun k => continuousOn_backgroundPath_final (Φ := flow.Φ)
      flow.characteristic hχ hrow hN hs hT n i j Z k
  let H0 : ScaledPathDerivInput b h (signB row N)
      (fun r z => independentPath flow.Φ s r z) 1 :=
    RieszChaos.S5Perturb.independentScaledPathDerivInputExplicit_gen (α := α) (T := T) (f := f)
      (Φ := flow.Φ) hf flow.characteristic hs hT hbpos hlpos hhpos
      (signH_le_one'' row hrow hN) (by
        exact le_trans (signBPrime_le_signB_le_signH row hrow hN).1
          (signBPrime_le_signB_le_signH row hrow hN).2)
  intro t ht1 ht q hq z hz
  rcases t with _ | t
  · omega
  have htle : t ≤ n := Nat.le_of_succ_le ht
  have hD_t : ∀ q' ∈ Set.Icc (0 : ℝ) h,
      ∀ z' ∈ Metric.ball z₀ 1,
        ‖fderiv ℝ (scaledPath b h
          (testedFamily α χ row flow.Φ n s N i j start Z t) q') z'‖ ≤ D := by
    intro q' hq' z' hz'
    exact hD t htle q' hq' z' (Metric.ball_subset_closedBall hz')
  have hRow_ball : ∀ z' ∈ Metric.ball z₀ 1,
      (∑ k ∈ S,
        predictionHAt row N (signB row N) flow.Φ s
          (unscalePhase b h z') (unscalePhase b h (w₂ k))) ≤ R := by
    intro z' hz'
    have hrowz := hRow z' (Metric.ball_subset_closedBall hz')
    simpa [S, R, b, h, w₂] using hrowz
  have hDind_ball : ∀ q' ∈ Set.Icc (0 : ℝ) h,
      ∀ z' ∈ Metric.ball z₀ 1,
        ‖fderiv ℝ (scaledPath b h
          (fun r z => independentPath flow.Φ s r z) q') z'‖ ≤ Dind := by
    intro q' hq' z' hz'
    exact hDind q' hq' z' (Metric.ball_subset_closedBall hz')
  have hthresh' : signBPrime row N *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0) +
        (D + Dind) * 1 +
        2 * (C * predictionTarget row N 1)) *
      (predictionP row + 1) ≤ signB row N / 2 := by
    have hEq : 2 * (signB row N / signBPrime row N) *
          (C * predictionTarget row N 0) + (D + Dind) * 1 +
          2 * (C * predictionTarget row N 1) =
        2 * (signB row N / signBPrime row N) *
            (C * predictionTarget row N 0) +
          2 * (C * predictionTarget row N 1) + (D + Dind) := by ring
    rwa [hEq]
  have hMcomp : ∀ k ∈ S, ∀ z' ∈ Metric.ball z₀ 1,
      MajorantComparable row N (signB row N) b h 9 flow.Φ
        (testedFamily α χ row flow.Φ n s N i j start Z t)
        (fun q _ => backgroundPath α χ row flow.Φ n s N i j n k q Z)
        s (z', w₂ k) := by
    intro k hk z' hz'
    have hrel := scaledRelativePath_close_on_ball
      (Φ := flow.Φ) (s := s) (b := b) (h := h) (lval := signB row N)
      (γ := testedFamily α χ row flow.Φ n s N i j start Z t)
      (B := fun q => backgroundPath α χ row flow.Φ n s N i j n k q Z)
      (hindsrc := H0) (h₁ := H t)
      (z₀ := z₀) (w₂ := w₂ k) (ρ := 1) (by norm_num)
      hD0 hDind0 hD_t hDind_ball
      (hclose0 t htle)
      (by
        intro q' hq'
        have hbq := hBclose k q' hq'
        simpa [b, h, w₂, scaledPath] using hbq)
      hz'
    exact majorantComparable_of_scaledRelative_close
      (Φ := flow.Φ) hd hrow hN hlpos hlh (by simpa [b, h, w₂] using hthresh')
      hrel
  have hopen : ∀ z' ∈ Metric.ball z₀ 1,
      ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderiv ℝ (scaledPath b h
              (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) z' -
            freeScaledCLM h q)‖ ≤
        (q / h) * (9 * (hQ.C 1) * D * R) := by
    intro z' hz'
    have hsucc := norm_fst_comp_fderiv_testedFamily_succ_sub_freeScaledCLM_le
      (flow := flow) (s := s) (N := N) (Z := Z)
      hα hχ hrow hd hN hs hT n i j start hstart hQ (H t)
      (hScontAll t) (hJcontAll t) hBcontAll
      (z₀ := z₀) (ρ := 1) (D := D) (R := R)
      hD0 hR0 hD_t hRow_ball hMcomp q hq z' hz'
    simpa [S, b, h, w₂, R] using hsucc
  have hcont : Continuous (fun z' : Phase =>
      ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
        (fderiv ℝ (scaledPath b h
            (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) z' -
          freeScaledCLM h q)‖) := by
    have hcd : ContDiff ℝ 1 (scaledPath b h
        (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) :=
      (H (t + 1)).contDiff q hq
    have hfdcont : Continuous (fun z' : Phase =>
        fderiv ℝ (scaledPath b h
          (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) z') :=
      hcd.continuous_fderiv (by simp)
    have h1 : Continuous (fun z' : Phase =>
        (ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderiv ℝ (scaledPath b h
            (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) z')) :=
      continuous_const.clm_comp hfdcont
    have hEq : (fun z' : Phase =>
        (ContinuousLinearMap.fst ℝ Pos Pos).comp
          (fderiv ℝ (scaledPath b h
            (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) z' -
            freeScaledCLM h q)) =
        fun z' : Phase =>
          (ContinuousLinearMap.fst ℝ Pos Pos).comp
              (fderiv ℝ (scaledPath b h
                (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) z') -
            (ContinuousLinearMap.fst ℝ Pos Pos).comp (freeScaledCLM h q) := by
      funext z'
      apply ContinuousLinearMap.ext
      intro w
      simp [ContinuousLinearMap.comp_apply]
    have h2 : Continuous (fun z' : Phase =>
        (ContinuousLinearMap.fst ℝ Pos Pos).comp
            (fderiv ℝ (scaledPath b h
              (testedFamily α χ row flow.Φ n s N i j start Z (t + 1)) q) z') -
          (ContinuousLinearMap.fst ℝ Pos Pos).comp (freeScaledCLM h q)) :=
      h1.sub continuous_const
    simpa [hEq] using h2.norm
  have hclosed := RieszChaos.S5Perturb.le_closedBall_of_ball_perturb hcont hopen
  have hfin := hclosed z (by simpa [z₀, b, h] using hz)
  simpa [R, b, h] using hfin

end RieszChaos.ProofsB.S5Uniform
