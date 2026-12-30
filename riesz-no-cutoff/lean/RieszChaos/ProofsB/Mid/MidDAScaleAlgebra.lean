module
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Exact D'A scale arithmetic with factor Q. The common-force rate
is N^(-(1+d)/3), and the weighted impulse derivative carries the
true B^d and ν^-1 B^(2d) terms. -/
theorem mid_DA_scale_algebra (sc : MidScales) (N : ℕ)
    (hr : 0<sc.r N) (hh : 0<sc.h N) (hc : 0<sc.c N) (hB : 0<sc.B N) (hL : 0<sc.L N) (hL1 : sc.L N ≤ 1)
    (he : 0<sc.e N) (hν : 0<sc.nu N) (hN : 0<N)
    {Q D W R Rw F E : ℝ} (hQ : 1 ≤ Q) (hD : 0 ≤ D) (hW : 0 ≤ W) (hR : 0 ≤ R) (hRw : 0 ≤ Rw) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hD0 : D ≤ Q*midD sc N) (hW0 : W ≤ Q*sc.r N^sc.d)
    (hR0 : R ≤ Q^2*sc.L N^2*sc.B N^sc.d)
    (hRw0 : Rw ≤ Q^2*(sc.B N^sc.d+(sc.nu N)⁻¹*sc.B N^(2*sc.d)+sc.L N^2*sc.B N^sc.d))
    (hF0 : F ≤ Q*(N:ℝ)^(-(1+sc.d)/3)) (hE0 : E ≤ Q) :
    2*((N:ℝ)*F*(D*R)+W*R+D*Rw+3*E*(D*R)) ≤ 10*Q^4*midRawResidualScale sc N := by
  have hQ0 : 0 ≤ Q := by linarith
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hD' : 0 ≤ midD sc N := by unfold midD; positivity
  have hQ3 : Q^3 ≤ Q^4 := by exact pow_le_pow_right₀ hQ (by norm_num)
  have hLsq : sc.L N^2 ≤ 1 := pow_le_one₀ hL.le hL1
  let R₀ := sc.L N^2*sc.B N^sc.d
  let W₀ := sc.B N^sc.d+(sc.nu N)⁻¹*sc.B N^(2*sc.d)+R₀
  have hR₀ : 0 ≤ R₀ := by unfold R₀; positivity
  have hW₀ : 0 ≤ W₀ := by unfold W₀ R₀; positivity
  have hR₀' : R₀ ≤ sc.B N^sc.d := mul_le_of_le_one_left (by positivity) hLsq
  have h1 : (N:ℝ)*F*(D*R) ≤ Q^4*((N:ℝ)^((2-sc.d)/3)*midD sc N*R₀) := by
    calc
      _ ≤  (N:ℝ)*(Q*(N:ℝ)^(-(1+sc.d)/3))*((Q*midD sc N)*(Q^2*R₀)) := by
        gcongr
        exact hR0.trans_eq (by unfold R₀; ring)
      _ = _ := by
        rw [show (2-sc.d)/3=1+(-(1+sc.d)/3) by ring,Real.rpow_add hn,Real.rpow_one]
        ring
  have h2 : W*R ≤ Q^4*(sc.r N^sc.d*R₀) := by
    calc
      _ ≤  (Q*sc.r N^sc.d)*(Q^2*R₀) := by gcongr; exact hR0.trans_eq (by unfold R₀; ring)
      _ = Q^3*(sc.r N^sc.d*R₀) := by ring
      _  ≤  _ := by gcongr
  have h3 : D*Rw ≤ Q^4*(midD sc N*W₀) := by
    calc
      _ ≤  (Q*midD sc N)*(Q^2*W₀) := by gcongr
      _ = Q^3*(midD sc N*W₀) := by ring
      _  ≤  _ := by gcongr
  have h4 : 3*E*(D*R) ≤ 3*Q^4*(midD sc N*R₀) := by
    calc
      _ ≤  3*Q*((Q*midD sc N)*(Q^2*R₀)) := by gcongr; exact hR0.trans_eq (by unfold R₀; ring)
      _ = _ := by ring
  have hm : midD sc N*R₀ ≤ midD sc N*sc.B N^sc.d := mul_le_mul_of_nonneg_left hR₀' hD'
  have hbase :
      (N:ℝ)^((2-sc.d)/3)*midD sc N*R₀+sc.r N^sc.d*R₀+
      midD sc N*W₀+3*(midD sc N*R₀) ≤ 5*midRawResidualScale sc N := by
    unfold W₀ R₀ at *
    have hU := (mid_residual_scale_positive sc N hr hh hc hB hL he hν).2
    have h1' : 0 ≤ mid1First sc N := by unfold mid1First midD; positivity
    have h2' : 0 ≤ mid1Second sc N := by unfold mid1Second midG; positivity
    have h3' : 0 ≤ mid2First sc N := by simp only [mid2First,midU,midM2,midM1,midG,midD,midC2,midX]; positivity
    have h4' : 0 ≤ mid2Second sc N := by simp only [mid2Second,midKappa,midM2,midM1,midG,midD,midC2,midC1,midX]; positivity
    have h5' : 0 ≤ sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d := by positivity
    have h6' : 0 ≤ midC1 sc N*sc.h N*sc.r N^(-1+sc.d) := by unfold midC1; positivity
    have h7' : 0 ≤ (N:ℝ)^(-(3:ℝ)/2)*midM2 sc N*midC2 sc N*sc.B N^(-2+sc.d) := by simp only [midM2,midG,midC2]; positivity
    have h8' : 0 ≤ midD sc N*(sc.nu N)⁻¹*sc.B N^(2*sc.d) := by unfold midD; positivity
    have h9' : 0 ≤ midC1 sc N*midM1 sc N := by simp only [midC1,midM1,midD]; positivity
    have h10' : 0 ≤ sc.r N^sc.d := by positivity
    have h11' : 0 ≤ Real.sqrt (sc.h N)*sc.r N^sc.d := by positivity
    have h12' : 0 ≤ sc.r N^sc.d*sc.L N^2*sc.B N^sc.d := by positivity
    have h13' : 0 ≤ (N:ℝ)^((2-sc.d)/3)*midD sc N*sc.L N^2*sc.B N^sc.d := by unfold midD; positivity
    have h14' : 0 ≤ midD sc N*sc.B N^sc.d := by unfold midD; positivity
    unfold midRawResidualScale mid3
    linarith only [h1',h2',h3',h4',h5',h6',h7',h8',h9',h10',h11',h12',h13',h14',hm]
  calc
    _  ≤  2*Q^4*((N:ℝ)^((2-sc.d)/3)*midD sc N*R₀+sc.r N^sc.d*R₀+midD sc N*W₀+3*(midD sc N*R₀)) := by linarith only [h1,h2,h3,h4]
    _  ≤  2*Q^4*(5*midRawResidualScale sc N) := mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = _ := by ring
end RieszChaos.ProofsB
