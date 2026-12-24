module
public import RepulsiveChaos.Blocks.EndgameDefs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set

/-- (EC3) Algebra: with `V ≤ C₁ (m₀³ s + (1+m₀)(m₀ Cfar H + Y + m₀ ε H))`, `V = C₀ H` (velocity trigger)
and `C₀ := 4 C₁ (1+m₀)(m₀ Cfar+m₀+1)+1`, `s ≤ H/(4 C₁ m₀³)`, `ε ≤ 1`, we get `H ≤ 4 C₁(1+m₀) Y`. -/
theorem charge_arith (C₁ m₀ Cfar s H Y V ε C₀ : ℝ) (hC₁ : 0 < C₁) (hm : 1 ≤ m₀) (hCf : 0 < Cfar) (hH : 0 < H) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs' : C₁*m₀^3*s ≤ H/4) (hV : V ≤ C₁*(m₀^3*s+(1+m₀)*(m₀*Cfar*H+Y+m₀*ε*H))) (hC₀ : 4*C₁*(1+m₀)*(m₀*Cfar+m₀+1)+1 ≤ C₀) (hVe : C₀*H ≤ V) :
    H ≤ 4*C₁*(1+m₀)*Y := by
  have hm0 : (0:ℝ) ≤ m₀ := by linarith
  have hK : 0 ≤ C₁*(1+m₀) := mul_nonneg hC₁.le (by linarith)
  have hε' : m₀*ε*H ≤ m₀*H := by
    have : m₀*ε ≤ m₀ := mul_le_of_le_one_right hm0 hε1
    nlinarith
  have hsplit : C₁*(m₀^3*s+(1+m₀)*(m₀*Cfar*H+Y+m₀*ε*H))
      = C₁*m₀^3*s + C₁*(1+m₀)*(m₀*Cfar*H+Y+m₀*ε*H) := by ring
  have h2 : C₁*(1+m₀)*(m₀*Cfar*H+Y+m₀*ε*H) ≤ C₁*(1+m₀)*(m₀*Cfar*H+Y+m₀*H) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have hmain : C₀*H ≤ H/4 + C₁*(1+m₀)*(m₀*Cfar*H+Y+m₀*H) := by
    have := hVe.trans hV
    rw [hsplit] at this
    linarith
  have hlow : (4*C₁*(1+m₀)*(m₀*Cfar+m₀+1)+1)*H ≤ C₀*H := mul_le_mul_of_nonneg_right hC₀ hH.le
  have hnn1 : 0 ≤ C₁*(1+m₀)*m₀*Cfar*H := by positivity
  have hnn2 : 0 ≤ C₁*(1+m₀)*m₀*H := by positivity
  have hcore : (3/4)*H ≤ C₁*(1+m₀)*Y := by
    nlinarith
  have hKY : 0 ≤ C₁*(1+m₀)*Y := by linarith
  have hfin : H ≤ 4/3*(C₁*(1+m₀)*Y) := by linarith
  have : 4/3*(C₁*(1+m₀)*Y) ≤ 4*C₁*(1+m₀)*Y := by nlinarith
  linarith

end RepulsiveChaos
