module
public import RieszChaos.ProofsB.Mid.MidResidualBudget
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Independent residual scale with no additional assumptions:
the extra D term is at most r^d because h ≤ 1. Every loss factor
has at most cubic degree in the arbitrary factor Q. -/
theorem mid_independent_scale_algebra (sc : MidScales) (N : ℕ) (hN : 0<N)
    {d₀ J Q D G W : ℝ} (hQ : 1 ≤ Q) (hJ : 0 ≤ J) (hJQ : J ≤ Q)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hW : 0 ≤ W)
    (hDa : D ≤ Q*midD sc N) (hGa : G ≤ Q*midG sc N) (hWa : W ≤ Q*sc.r N^sc.d)
    (hr : 0<sc.r N) (hh : 0<sc.h N) (hh1 : sc.h N ≤ 1)
    (hc : 0<sc.c N) (hB : 0<sc.B N) (hL : 0<sc.L N) (he : 0<sc.e N) (hν : 0<sc.nu N)
    (hrd : sc.r N^d₀ ≤ Q*sc.r N^sc.d)
    (hcd : sc.c N^(1+d₀) ≤ Q*sc.c N^(1+sc.d))
    (hBd : sc.B N^(1+d₀) ≤ Q*sc.B N^(1+sc.d))
    (hBneg : sc.B N^(-(1:ℝ)/2+d₀) ≤ Q*sc.B N^(-(1:ℝ)/2+sc.d)) :
    sc.h N^(-(1:ℝ)/2)*sc.r N^d₀+W+D+Real.sqrt (sc.h N)*sc.r N^d₀+
      G*sc.B N^(-(1:ℝ)/2+d₀)/Real.sqrt (N:ℝ)+(N:ℝ)*D*(sc.c N^(1+d₀)+J*sc.nu N^3*sc.B N^(1+d₀))
     ≤  2*Q^3*midRawResidualScale sc N := by
  have hQ0 : 0 ≤ Q := by linarith
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hq2 : Q ≤ Q^3 := by nlinarith [mul_nonneg (show 0 ≤ Q-1 by linarith) (show 0 ≤ Q^2+Q by positivity)]
  have hq3 : Q^2 ≤ Q^3 := by nlinarith [mul_nonneg (show 0 ≤ Q-1 by linarith) (sq_nonneg Q)]
  have hD' : D ≤ Q*sc.r N^sc.d := hDa.trans (mul_le_mul_of_nonneg_left (by
    unfold midD
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hh.le hh1)) hQ0)
  have h1 : sc.h N^(-(1:ℝ)/2)*sc.r N^d₀ ≤ Q^3*(sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d) := by
    calc _  ≤  sc.h N^(-(1:ℝ)/2)*(Q*sc.r N^sc.d) := by gcongr
      _ = Q*(sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d) := by ring
      _  ≤  _ := by gcongr
  have h2 : W+D ≤ Q^3*(2*sc.r N^sc.d) := by
    calc _  ≤  Q*sc.r N^sc.d+Q*sc.r N^sc.d := add_le_add hWa hD'
      _ = Q*(2*sc.r N^sc.d) := by ring
      _  ≤  _ := by gcongr
  have h3 : Real.sqrt (sc.h N)*sc.r N^d₀ ≤ Q^3*(Real.sqrt (sc.h N)*sc.r N^sc.d) := by
    calc _  ≤  Real.sqrt (sc.h N)*(Q*sc.r N^sc.d) := by gcongr
      _ = Q*(Real.sqrt (sc.h N)*sc.r N^sc.d) := by ring
      _  ≤  _ := by gcongr
  have h4 : G*sc.B N^(-(1:ℝ)/2+d₀)/Real.sqrt (N:ℝ) ≤ Q^3*mid1Second sc N := by
    have hg0 : 0 ≤ midG sc N := by unfold midG; positivity
    calc _  ≤  Q*midG sc N*(Q*sc.B N^(-(1:ℝ)/2+sc.d))/Real.sqrt (N:ℝ) := by gcongr
      _ = Q^2*mid1Second sc N := by
        unfold mid1Second
        rw [show -(1:ℝ)/2=-(1/2) by ring,Real.rpow_neg hn.le,←Real.sqrt_eq_rpow]
        ring
      _  ≤  _ := by unfold mid1Second; gcongr
  have h5 : (N:ℝ)*D*(sc.c N^(1+d₀)+J*sc.nu N^3*sc.B N^(1+d₀)) ≤ Q^3*mid1First sc N := by
    have hd0 : 0 ≤ midD sc N := by unfold midD; positivity
    have hcy : Q*sc.c N^(1+sc.d) ≤ Q^2*sc.c N^(1+sc.d) := by
      gcongr
      exact le_self_pow₀ hQ (by norm_num)
    calc _  ≤  (N:ℝ)*(Q*midD sc N)*(Q*sc.c N^(1+sc.d)+Q*sc.nu N^3*(Q*sc.B N^(1+sc.d))) := by gcongr
      _  ≤  (N:ℝ)*(Q*midD sc N)*(Q^2*sc.c N^(1+sc.d)+Q*sc.nu N^3*(Q*sc.B N^(1+sc.d))) := by gcongr
      _ = Q^3*mid1First sc N := by unfold mid1First; ring
  have hrem : 0 ≤ mid2First sc N+mid2Second sc N+mid3 sc N+midD sc N*sc.B N^sc.d+
      sc.r N^sc.d*sc.L N^2*sc.B N^sc.d+midC1 sc N*midM1 sc N := by
    simp only [mid2First,mid2Second,mid3,midU,midD,midG,midM1,midM2,midC1,midC2,midKappa,midX]
    positivity
  have hbase : sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d+2*sc.r N^sc.d+Real.sqrt (sc.h N)*sc.r N^sc.d+
      mid1Second sc N+mid1First sc N ≤ 2*midRawResidualScale sc N := by
    unfold midRawResidualScale
    have hA : 0 ≤ sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d := by positivity
    have hB : 0 ≤ Real.sqrt (sc.h N)*sc.r N^sc.d := by positivity
    have hM1 : 0 ≤ mid1First sc N := by unfold mid1First midD; positivity
    have hM2 : 0 ≤ mid1Second sc N := by unfold mid1Second midG; positivity
    linarith
  calc
    _  ≤  Q^3*(sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d+2*sc.r N^sc.d+Real.sqrt (sc.h N)*sc.r N^sc.d+mid1Second sc N+mid1First sc N) := by linarith only [h1,h2,h3,h4,h5]
    _  ≤  Q^3*(2*midRawResidualScale sc N) := mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = _ := by ring
end RieszChaos.ProofsB
