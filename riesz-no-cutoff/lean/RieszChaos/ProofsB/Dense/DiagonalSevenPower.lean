module

public import RieszChaos.ProofsB.Dense.DiagonalFrameIntegral

/-! # Exact ξ^7 power of the near-diagonal frame integral -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Metric Set
open scoped ENNReal

/-- Anchor position is in a fixed ball, anchor velocity in a ball of
radius 2ξ, and both score differences cost ξ. This is the uncompressed
dominating integral for a same-velocity diagonal block. -/
theorem dense_diagonal_seven_power_of_convolution {τ : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hp : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y v w : Pos) (d : ℝ), 0 < d →
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)))
    (m ξ t R : ℝ) (hm : 2≤m) (hξ : 0<ξ) (hξ1 : ξ≤1) (ht : 0≤t)
    (ht1 : t≤1) (htτ : 2*t≤τ) (hR : 0≤R) (v₀ : Pos) :
    let d := (m^4)⁻¹
    (∫⁻ y in closedBall (0:Pos) R, ∫⁻ v in closedBall v₀ (2*ξ),
      ENNReal.ofReal (ξ^2) *
      (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ w in ball (0:Pos) (4*ξ), ∫⁻ h in Ioc (0:ℝ) t,
        ∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
          (d+‖(Φ (s+h) s (y+z,v+w)).1-(Φ (s+h) s (y,v)).1‖)^2)⁻¹))) ≤
      ENNReal.ofReal ((8*648*224)*Real.pi^2*tbW^2*R^3*t*ξ^7*Real.log m) := by
  let M := (648*224)*Real.pi^2*t*ξ^2*Real.log m
  have hM : 0≤M := by
    dsimp [M]
    have hl : 0≤Real.log m := Real.log_nonneg (by linarith)
    positivity
  have hW := tbW_pos
  calc
    _ ≤ ∫⁻ _y in closedBall (0:Pos) R, ∫⁻ _v in closedBall v₀ (2*ξ),
      ENNReal.ofReal (ξ^2) * ENNReal.ofReal M := by
        apply lintegral_mono
        intro y
        apply lintegral_mono
        intro v
        exact mul_le_mul' le_rfl
          (dense_diagonal_anchor_integral_of_convolution hp m ξ t hm hξ hξ1 ht ht1 htτ y v)
    _ = _ := by
      simp only [lintegral_const,Measure.restrict_apply_univ]
      rw [tb_volume_closedBall v₀ (by positivity),tb_volume_closedBall 0 hR,
        ← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hM),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [M]
      ring

theorem dense_diagonal_seven_power {α T L : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0<T) (hΦ : IsVlasovFrame α T f Φ)
    (hL : 0≤L)
    (hlip : ∀ s ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖rieszField α f s z.1-rieszField α f s z'.1‖≤L*phaseDist z z')
    (m ξ t R : ℝ) (hm : 2≤m) (hξ : 0<ξ) (hξ1 : ξ≤1) (ht : 0≤t)
    (ht1 : t≤1) (htτ : 2*t≤denseFrameHorizon T L) (hR : 0≤R) (v₀ : Pos) :
    let d := (m^4)⁻¹
    (∫⁻ y in closedBall (0:Pos) R, ∫⁻ v in closedBall v₀ (2*ξ),
      ENNReal.ofReal (ξ^2) *
      (∫⁻ s in Ioc (0:ℝ) t, ∫⁻ w in ball (0:Pos) (4*ξ), ∫⁻ h in Ioc (0:ℝ) t,
        ∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
          (d+‖(Φ (s+h) s (y+z,v+w)).1-(Φ (s+h) s (y,v)).1‖)^2)⁻¹))) ≤
      ENNReal.ofReal ((8*648*224)*Real.pi^2*tbW^2*R^3*t*ξ^7*Real.log m) := by
  exact dense_diagonal_seven_power_of_convolution
    (dense_frame_two_time_convolution_uniform hT hΦ L hL hlip)
    m ξ t R hm hξ hξ1 ht ht1 htτ hR v₀

end RieszChaos.ProofsB
