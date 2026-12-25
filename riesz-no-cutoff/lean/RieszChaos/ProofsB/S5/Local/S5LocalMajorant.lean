module

public import RieszChaos.ProofsB.S5.Local.S5LocalGoodEvent
public import RieszChaos.ProofsB.S4.S4GoodLinks

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos


/-- If a path family `γ` is close to the independent path at the centre of a
ball and both families have first-derivative bound `Dγ`, `Dind` on the ball,
then the scaled relative path with a constant background `B` stays within
`ε₀ + (Dγ + Dind) ρ + εb` of the independent relative path on the whole time
interval. -/
lemma scaledRelativePath_close_on_ball
    {Φ : ℝ → ℝ → Phase → Phase}
    {b h lval : ℝ} {γ : ℝ → Phase → Phase} {B : ℝ → Phase}
    {s : ℝ}
    {hindsrc : ScaledPathDerivInput b h lval
      (fun q w => independentPath Φ s q w) 1}
    (h₁ : ScaledPathDerivInput b h lval γ 1)
    {z₀ w₂ : Phase} {ρ : ℝ} (hρ : 0 < ρ)
    {Dγ Dind ε₀ εb : ℝ} (hDγ0 : 0 ≤ Dγ) (hDind0 : 0 ≤ Dind)
    (hDγ : ∀ q ∈ Set.Icc (0 : ℝ) h, ∀ z ∈ Metric.ball z₀ ρ,
      ‖fderiv ℝ (scaledPath b h γ q) z‖ ≤ Dγ)
    (hDind : ∀ q ∈ Set.Icc (0 : ℝ) h, ∀ z ∈ Metric.ball z₀ ρ,
      ‖fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) q) z‖ ≤ Dind)
    (hclose0 : ∀ q ∈ Set.Icc (0 : ℝ) h,
      ‖scaledPath b h γ q z₀ -
        scaledPath b h (fun q w => independentPath Φ s q w) q z₀‖ ≤ ε₀)
    (hBclose : ∀ q ∈ Set.Icc (0 : ℝ) h,
      ‖scalePhase b h (B q) -
        scaledPath b h (fun q w => independentPath Φ s q w) q w₂‖ ≤ εb)
    {z : Phase} (hz : z ∈ Metric.ball z₀ ρ) :
    ∀ q' ∈ Set.Icc (0 : ℝ) h,
    ‖scaledRelativePath b h γ (fun q _ => B q) q' (z, w₂) -
      scaledRelativePath b h
        (fun q w => independentPath Φ s q w)
        (fun q w => independentPath Φ s q w) q' (z, w₂)‖ ≤
      ε₀ + (Dγ + Dind) * ρ + εb := by
  intro q hq
  let ind : ℝ → Phase → Phase := fun q w => independentPath Φ s q w
  have hz₀ : z₀ ∈ Metric.ball z₀ ρ := Metric.mem_ball_self hρ
  have hconv : Convex ℝ (Metric.ball z₀ ρ) := convex_ball z₀ ρ
  have hγdiff : ∀ w ∈ Metric.ball z₀ ρ,
      DifferentiableAt ℝ (scaledPath b h γ q) w :=
    fun w _ => (h₁.contDiff q hq).differentiable (by simp) w
  have hinddiff : ∀ w ∈ Metric.ball z₀ ρ,
      DifferentiableAt ℝ (scaledPath b h ind q) w :=
    fun w _ => (hindsrc.contDiff q hq).differentiable (by simp) w
  have hdist : ‖z - z₀‖ ≤ ρ := by
    have hz' : ‖z - z₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact hz'.le
  have hγmove : ‖scaledPath b h γ q z - scaledPath b h γ q z₀‖ ≤ Dγ * ρ := by
    have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := scaledPath b h γ q) (C := Dγ) (s := Metric.ball z₀ ρ)
      hγdiff (fun w hw => hDγ q hq w hw) hconv hz₀ hz
    exact hmain.trans (mul_le_mul_of_nonneg_left hdist hDγ0)
  have hindmove : ‖scaledPath b h ind q z₀ - scaledPath b h ind q z‖ ≤ Dind * ρ := by
    have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := scaledPath b h ind q) (C := Dind) (s := Metric.ball z₀ ρ)
      hinddiff (fun w hw => hDind q hq w hw) hconv hz₀ hz
    have hmove : ‖scaledPath b h ind q z - scaledPath b h ind q z₀‖ ≤ Dind * ρ :=
      hmain.trans (mul_le_mul_of_nonneg_left hdist hDind0)
    simpa [norm_sub_rev] using hmove
  have hclose_z : ‖scaledPath b h γ q z - scaledPath b h ind q z‖ ≤
      ε₀ + (Dγ + Dind) * ρ := by
    have hdecomp : scaledPath b h γ q z - scaledPath b h ind q z =
        (scaledPath b h γ q z - scaledPath b h γ q z₀) +
          (scaledPath b h γ q z₀ - scaledPath b h ind q z₀) +
          (scaledPath b h ind q z₀ - scaledPath b h ind q z) := by abel
    rw [hdecomp]
    calc ‖(scaledPath b h γ q z - scaledPath b h γ q z₀) +
            (scaledPath b h γ q z₀ - scaledPath b h ind q z₀) +
            (scaledPath b h ind q z₀ - scaledPath b h ind q z)‖
        ≤ ‖(scaledPath b h γ q z - scaledPath b h γ q z₀) +
            (scaledPath b h γ q z₀ - scaledPath b h ind q z₀)‖ +
            ‖scaledPath b h ind q z₀ - scaledPath b h ind q z‖ := norm_add_le _ _
      _ ≤ (‖scaledPath b h γ q z - scaledPath b h γ q z₀‖ +
            ‖scaledPath b h γ q z₀ - scaledPath b h ind q z₀‖) +
            ‖scaledPath b h ind q z₀ - scaledPath b h ind q z‖ := by
          linarith [norm_add_le (scaledPath b h γ q z - scaledPath b h γ q z₀)
            (scaledPath b h γ q z₀ - scaledPath b h ind q z₀)]
      _ ≤ Dγ * ρ + ε₀ + Dind * ρ := by
          exact add_le_add (add_le_add hγmove (hclose0 q hq)) hindmove
      _ = ε₀ + (Dγ + Dind) * ρ := by ring
  have hBclose' : ‖scaledPath b h (fun q _ => B q) q w₂ -
      scaledPath b h ind q w₂‖ ≤ εb := by
    simpa [scaledPath, ind] using hBclose q hq
  have hrel : scaledRelativePath b h γ (fun q _ => B q) q (z, w₂) -
      scaledRelativePath b h ind ind q (z, w₂) =
      (scaledPath b h γ q z - scaledPath b h ind q z) -
        (scaledPath b h (fun q _ => B q) q w₂ - scaledPath b h ind q w₂) := by
    simp [scaledRelativePath, scaledPath]; abel
  rw [show (fun q w => independentPath Φ s q w) = ind from rfl] at *
  rw [hrel]
  calc ‖(scaledPath b h γ q z - scaledPath b h ind q z) -
          (scaledPath b h (fun q _ => B q) q w₂ - scaledPath b h ind q w₂)‖
      ≤ ‖scaledPath b h γ q z - scaledPath b h ind q z‖ +
          ‖scaledPath b h (fun q _ => B q) q w₂ - scaledPath b h ind q w₂‖ :=
        norm_sub_le _ _
    _ ≤ (ε₀ + (Dγ + Dind) * ρ) + εb := add_le_add hclose_z hBclose'
    _ = ε₀ + (Dγ + Dind) * ρ + εb := by ring

/-- Scale-dependent majorant persistence: the correct `eq:links`
neighbourhood condition is `signBPrime * ε * (p+1) ≤ lval/2`, not a fixed
constant radius.  In particular for the coarse radius `l = b` the allowed
scaled closeness is of order `b/b' = N^{b'-b}`, which is exactly what is
needed for the last (`l = b'`) background update whose scaled displacement is
`O(N^{a_1+κ})`. -/
lemma majorantComparable_of_scaledRelative_close
    {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hd : (row.d : ℝ) < 1) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {s : ℝ} {γ₁ γ₂ : ℝ → Phase → Phase} {w₀ : Phase × Phase} {ε : ℝ}
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2)
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀ -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) r w₀‖ ≤ ε) :
    MajorantComparable row N lval (signBPrime row N) (signH row N) 9 Φ γ₁ γ₂ s w₀ := by
  intro r hr
  let p : Phase := scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀
  let q : Phase := scaledRelativePath (signBPrime row N) (signH row N)
    (fun r z => independentPath Φ s r z)
    (fun r z => independentPath Φ s r z) r w₀
  have hle := predictionMScaled_le_of_close row hd hrow hN hl hlh
    (hclose r hr) hε
  have hq : predictionMScaled row N lval (signBPrime row N) (signH row N) q =
      predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) w₀.1)
        (unscalePhase (signBPrime row N) (signH row N) w₀.2) :=
    (predictionMAt_eq_scaled_ind row N lval Φ s r (signBPrime row N) (signH row N)
      (signBPrime_pos' row hN).ne' (signH_pos'' row hN).ne' w₀).symm
  simpa [p, q, hq] using hle


end RieszChaos
