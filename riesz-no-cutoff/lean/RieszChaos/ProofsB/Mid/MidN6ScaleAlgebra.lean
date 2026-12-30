module
public import RieszChaos.ProofsB.Mid.MidResidualScalePositive
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- N6 exact coefficient bookkeeping. One arbitrary loss factor
covers each derivative row, annulus count, and exponent conversion.
The quadratic term incurs no additional fixed N exponent. -/
theorem mid_N6_scale_algebra (sc : MidScales) (N : ℕ) (hN : 0<N)
    {d₀ Q J H M C : ℝ} (hQ : 1 ≤ Q) (hC : 0 ≤ C) (hJ : 0 ≤ J) (hJQ : J ≤ Q) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hHr : H ≤ Q*midM1 sc N) (hMr : M ≤ Q*(sc.h N/sc.r N)*midM1 sc N)
    (hB : 0<sc.B N) (hL : 0<sc.L N) (hr : 0<sc.r N) (hh : 0<sc.h N) (he : 0<sc.e N)
    (hBd : sc.B N^d₀ ≤ Q*sc.B N^sc.d) (hed : sc.e N^(1+d₀) ≤ Q*sc.e N^(1+sc.d)) :
    C*sc.e N^(1+d₀)*H*Real.sqrt (N:ℝ)*Real.sqrt (sc.L N)*J*sc.B N^d₀+
    C*sc.e N^(1+d₀)*M*sc.L N*J^2*sc.B N^(2*d₀) ≤
      C*Q^6*((N:ℝ)*sc.e N^(1+sc.d)*midM1 sc N*(midC2 sc N/Real.sqrt (N:ℝ)+midX sc N)) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hsN : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos hn
  have hM₁ : 0 ≤ midM1 sc N := by unfold midM1 midD; positivity
  have hM₂ : 0 ≤ sc.h N/sc.r N*midM1 sc N := by positivity
  have hQ0 : 0 ≤ Q := by linarith
  have hQ4 : Q^4 ≤ Q^6 := pow_le_pow_right₀ hQ (by norm_num)
  have hBd2 : sc.B N^(2*d₀) ≤ Q^2*sc.B N^(2*sc.d) := by
    rw [show 2*d₀=d₀+d₀ by ring,show 2*sc.d=sc.d+sc.d by ring,Real.rpow_add hB,Real.rpow_add hB]
    calc _  ≤  (Q*sc.B N^sc.d)*(Q*sc.B N^sc.d) := by gcongr
      _ = _ := by ring
  have h1 : C*sc.e N^(1+d₀)*H*Real.sqrt (N:ℝ)*Real.sqrt (sc.L N)*J*sc.B N^d₀ ≤
    C*Q^6*((N:ℝ)*sc.e N^(1+sc.d)*midM1 sc N*(midC2 sc N/Real.sqrt (N:ℝ))) := by
    calc
      _  ≤  C*(Q*sc.e N^(1+sc.d))*(Q*midM1 sc N)*Real.sqrt (N:ℝ)*Real.sqrt (sc.L N)*Q*(Q*sc.B N^sc.d) := by gcongr
      _ = C*Q^4*((N:ℝ)*sc.e N^(1+sc.d)*midM1 sc N*(midC2 sc N/Real.sqrt (N:ℝ))) := by
        unfold midC2
        field_simp
        rw [Real.sq_sqrt hn.le]
      _  ≤  _ := by unfold midC2; gcongr
  have h2 : C*sc.e N^(1+d₀)*M*sc.L N*J^2*sc.B N^(2*d₀) ≤
    C*Q^6*((N:ℝ)*sc.e N^(1+sc.d)*midM1 sc N*midX sc N) := by
    calc
      _  ≤  C*(Q*sc.e N^(1+sc.d))*(Q*(sc.h N/sc.r N)*midM1 sc N)*sc.L N*Q^2*(Q^2*sc.B N^(2*sc.d)) := by gcongr
      _ = _ := by
        unfold midX midC2
        rw [mul_pow,Real.sq_sqrt hL.le,←Real.rpow_natCast (sc.B N^sc.d) 2,←Real.rpow_mul hB.le]; norm_num; rw [mul_comm sc.d 2]
        field_simp
  exact (add_le_add h1 h2).trans_eq (by ring)
end RieszChaos.ProofsB
