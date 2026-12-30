module
public import RieszChaos.ProofsB.Mid.MidZScaleAlgebra
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- The N5 terms have the same three derivative costs as N4,
divided by h, with one direct i projection. The factors L/h ≤ 1
pay for the N4 pieces, with the i projection retained verbatim. -/
theorem mid_N5_scale_algebra (sc : MidScales) (N : ℕ) (hN : 0<N)
    {d₀ J Q G M₂ M₁ C : ℝ} (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hJ : 0 ≤ J) (hJQ : J+1 ≤ Q)
    (hG : 0 ≤ G) (hM₂ : 0 ≤ M₂) (hM₁ : 0 ≤ M₁)
    (hg : sc.h N*G ≤ Q*midG sc N) (hm₂ : sc.h N*M₂ ≤ Q*midM2 sc N) (hm₁ : sc.h N*M₁ ≤ Q*midM1 sc N)
    (hB : 0<sc.B N) (hL : 0<sc.L N) (hr : 0<sc.r N) (hh : 0<sc.h N) (hLh : sc.L N ≤ sc.h N)
    (hBd : sc.B N^d₀ ≤ Q*sc.B N^sc.d) (hrd : sc.r N^d₀ ≤ Q*sc.r N^sc.d)
    (hBplus : sc.B N^(1+d₀) ≤ Q*sc.B N^(1+sc.d)) :
    C*G*Real.sqrt (sc.L N)*J*sc.B N^d₀/Real.sqrt (N:ℝ)+
      C*G*sc.L N*J*sc.B N^(1+d₀)+C*sc.L N*J^2*sc.B N^(2*d₀)*M₂/(N:ℝ)+
      Real.sqrt (N:ℝ)*(C*sc.L N*J^2*sc.B N^(2*d₀)*M₁/(N:ℝ)) ≤
    C*Q^5*(midU sc N+(sc.L N/sc.h N)*midG sc N*sc.B N^(1+sc.d)) := by
  let A := C*G*Real.sqrt (sc.L N)*J*sc.B N^d₀/Real.sqrt (N:ℝ)+
    C*sc.L N*J^2*sc.B N^(2*d₀)*M₂/(N:ℝ)+
    Real.sqrt (N:ℝ)*(C*sc.L N*J^2*sc.B N^(2*d₀)*M₁/(N:ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have hG0 : 0 ≤ midG sc N := by unfold midG; positivity
  have hM := mid_Z_scale_algebra sc N hN hQ hC hJ hJQ (mul_nonneg hh.le hG) (mul_nonneg hh.le hM₂) (mul_nonneg hh.le hM₁)
    hg hm₂ hm₁ hB hL hr hh hBd hrd
  have hA' : sc.h N*A ≤ C*Q^5*sc.L N*midU sc N := by
    refine le_trans ?_ hM
    have h : 0 ≤ C*(J+1)*sc.L N^2*sc.B N^d₀*Real.sqrt (sc.h N)*sc.r N^d₀ := by positivity
    calc
      _ ≤ sc.h N*A+C*(J+1)*sc.L N^2*sc.B N^d₀*Real.sqrt (sc.h N)*sc.r N^d₀ := le_add_of_nonneg_right h
      _ = _ := by unfold A; ring
  have hU : 0 ≤ midU sc N := by simp only [midU,midG,midC2,midM2,midM1,midD]; positivity
  have hA'' : A ≤ C*Q^5*midU sc N := by
    have H : A ≤ (C*Q^5*sc.L N*midU sc N)/sc.h N := (le_div_iff₀ hh).mpr (by rwa [mul_comm])
    refine H.trans ?_
    apply (div_le_iff₀ hh).mpr
    have hcoef : 0 ≤ C*Q^5*midU sc N := by positivity
    calc _ = (C*Q^5*midU sc N)*sc.L N := by ring
      _  ≤  (C*Q^5*midU sc N)*sc.h N := mul_le_mul_of_nonneg_left hLh hcoef
  have hG' : G ≤ Q*midG sc N/sc.h N := (le_div_iff₀ hh).mpr (by rwa [mul_comm])
  have hJ' : J ≤ Q := by linarith
  have hQ' : Q^3 ≤ Q^5 := pow_le_pow_right₀ hQ (by norm_num)
  have H : C*G*sc.L N*J*sc.B N^(1+d₀) ≤ C*Q^5*((sc.L N/sc.h N)*midG sc N*sc.B N^(1+sc.d)) := by
    calc _  ≤  C*(Q*midG sc N/sc.h N)*sc.L N*Q*(Q*sc.B N^(1+sc.d)) := by gcongr
      _ = C*Q^3*((sc.L N/sc.h N)*midG sc N*sc.B N^(1+sc.d)) := by ring
      _  ≤  _ := by gcongr
  calc
    _ = A+C*G*sc.L N*J*sc.B N^(1+d₀) := by unfold A; ring
    _  ≤  _ := (add_le_add hA'' H).trans_eq (by ring)
end RieszChaos.ProofsB
