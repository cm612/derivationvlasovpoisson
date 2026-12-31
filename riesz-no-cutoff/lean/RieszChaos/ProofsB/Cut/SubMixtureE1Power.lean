module

public import RieszChaos.ProofsB.Mid.MidIndependentScaleAlgebra

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos

set_option maxHeartbeats 540000 in
theorem cut_sub_mix_e1_power (sc : MidScales) {N : ℕ} (hN : 0 < N)
    {Q J A W P G K : ℝ} (hQ : 1 ≤ Q) (hJ : 0 ≤ J) (hJQ : J ≤ Q)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hAQ : A ≤ Q*midD sc N) (hWQ : W ≤ Q*(sc.r N)^sc.d)
    (hPQ : P ≤ Q*(Real.sqrt (sc.h N)*(sc.r N)^sc.d))
    (hGQ : G ≤ Q*midG sc N) (hKQ : K+1 ≤ Q)
    (hr : 0 < sc.r N) (hh : 0 < sc.h N) (hh₁ : sc.h N ≤ 1)
    (hc : 0 < sc.c N) (hB : 0 < sc.B N) (hL : 0 < sc.L N) (he : 0 < sc.e N) (hν : 0 < sc.nu N) :
    Q*((sc.h N)^(-(1:ℝ)/2)*(sc.r N)^sc.d) +
      (W+A+(K+1)*P+G*(sc.B N)^(-(1:ℝ)/2+sc.d)/Real.sqrt (N:ℝ)+
        (N:ℝ)*A*((sc.c N)^(1+sc.d)+J*(sc.nu N)^3*(sc.B N)^(1+sc.d))) ≤
      2*Q^5*midRawResidualScale sc N := by
  have hQ₀ : 0 ≤ Q := by linarith
  have hQ₂ : 1 ≤ Q^2 := one_le_pow₀ hQ
  have hQQ : Q ≤ Q^2 := le_self_pow₀ hQ (by omega)
  have hC := mid_independent_scale_algebra sc N hN (d₀ := sc.d) hQ hJ hJQ hA hG hW
    hAQ hGQ hWQ hr hh hh₁ hc hB hL he hν
    (le_mul_of_one_le_left (by positivity) hQ)
    (le_mul_of_one_le_left (by positivity) hQ)
    (le_mul_of_one_le_left (by positivity) hQ)
    (le_mul_of_one_le_left (by positivity) hQ)
  let V := (sc.h N)^(-(1:ℝ)/2)*(sc.r N)^sc.d
  let R := Real.sqrt (sc.h N)*(sc.r N)^sc.d
  let T₁ := G*(sc.B N)^(-(1:ℝ)/2+sc.d)/Real.sqrt (N:ℝ)
  let T₂ := (N:ℝ)*A*((sc.c N)^(1+sc.d)+J*(sc.nu N)^3*(sc.B N)^(1+sc.d))
  have hVR : Q*V ≤ Q^2*V := mul_le_mul_of_nonneg_right hQQ (by dsimp [V]; positivity)
  have hPR : (K+1)*P ≤ Q^2*R := by
    calc
      _ ≤ Q*(Q*R) := mul_le_mul hKQ hPQ hP hQ₀
      _ = _ := by ring
  have hsmall : W+A+T₁+T₂ ≤ Q^2*(W+A+T₁+T₂) :=
    le_mul_of_one_le_left (by dsimp [T₁,T₂]; positivity) hQ₂
  change Q*V + (W+A+(K+1)*P+T₁+T₂) ≤ _
  calc
    _ ≤ Q^2*(V+W+A+R+T₁+T₂) := by linarith only [hVR,hPR,hsmall]
    _ ≤ Q^2*(2*Q^3*midRawResidualScale sc N) :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    _ = _ := by ring

end RieszChaos.ProofsB
