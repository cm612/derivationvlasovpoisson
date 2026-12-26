module
public import RieszChaos.ProofsB.Mid.MidRawCertificate
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Quantitative conversion of the four exact Z rows into L U.
All loss factors are explicit; in particular the two-shell factor
and the doubled exponent loss cost at most the fourth power of
the arbitrary loss parameter. -/
theorem mid_Z_scale_algebra (sc : MidScales) (N : ℕ) (hN : 0<N)
    {d₀ J Q G M₂ M₁ C : ℝ} (hQ : 1 ≤ Q) (hC : 0 ≤ C)
    (hJ : 0 ≤ J) (hJQ : J+1 ≤ Q)
    (hG : 0 ≤ G) (hM₂ : 0 ≤ M₂) (hM₁ : 0 ≤ M₁)
    (hg : G ≤ Q*midG sc N) (hm₂ : M₂ ≤ Q*midM2 sc N) (hm₁ : M₁ ≤ Q*midM1 sc N)
    (hB : 0<sc.B N) (hL : 0<sc.L N) (hr : 0<sc.r N) (hh : 0<sc.h N)
    (hBd : sc.B N^d₀ ≤ Q*sc.B N^sc.d) (hrd : sc.r N^d₀ ≤ Q*sc.r N^sc.d) :
    C*G*Real.sqrt (sc.L N)*J*sc.B N^d₀/Real.sqrt (N:ℝ)+
    C*(J+1)*(sc.L N)^2*sc.B N^d₀*Real.sqrt (sc.h N)*sc.r N^d₀+
    C*sc.L N*J^2*sc.B N^(2*d₀)*M₂/(N:ℝ)+
    Real.sqrt (N:ℝ)*(C*sc.L N*J^2*sc.B N^(2*d₀)*M₁/(N:ℝ))  ≤
      C*Q^5*sc.L N*midU sc N := by
  have hQ0 : 0 ≤ Q := by linarith
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hsn : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos hn
  have hj : J ≤ Q := by linarith
  have hG0 : 0  ≤  midG sc N := by unfold midG; positivity
  have hM20 : 0  ≤  midM2 sc N := by unfold midM2; positivity
  have hM10 : 0  ≤  midM1 sc N := by unfold midM1 midD; positivity
  have hB2 : sc.B N^(2*d₀) ≤ Q^2*sc.B N^(2*sc.d) := by
    rw [show 2*d₀=d₀+d₀ by ring,show 2*sc.d=sc.d+sc.d by ring,Real.rpow_add hB,Real.rpow_add hB]
    calc _  ≤  (Q*sc.B N^sc.d)*(Q*sc.B N^sc.d) := by gcongr
      _ = _ := by ring
  have h1 : C*G*Real.sqrt (sc.L N)*J*sc.B N^d₀/Real.sqrt (N:ℝ)  ≤
    C*(Q*midG sc N)*Real.sqrt (sc.L N)*Q*(Q*sc.B N^sc.d)/Real.sqrt (N:ℝ) := by gcongr
  have h2 : C*(J+1)*(sc.L N)^2*sc.B N^d₀*Real.sqrt (sc.h N)*sc.r N^d₀  ≤
    C*Q*(sc.L N)^2*(Q*sc.B N^sc.d)*Real.sqrt (sc.h N)*(Q*sc.r N^sc.d) := by gcongr
  have h3 : C*sc.L N*J^2*sc.B N^(2*d₀)*M₂/(N:ℝ)  ≤
    C*sc.L N*Q^2*(Q^2*sc.B N^(2*sc.d))*(Q*midM2 sc N)/(N:ℝ) := by gcongr
  have h4 : Real.sqrt (N:ℝ)*(C*sc.L N*J^2*sc.B N^(2*d₀)*M₁/(N:ℝ))  ≤
    Real.sqrt (N:ℝ)*(C*sc.L N*Q^2*(Q^2*sc.B N^(2*sc.d))*(Q*midM1 sc N)/(N:ℝ)) := by gcongr
  have hq : Q^3 ≤ Q^5 := by exact pow_le_pow_right₀ hQ (by norm_num)
  have hA : 0  ≤  midG sc N*Real.sqrt (sc.L N)*sc.B N^sc.d/Real.sqrt (N:ℝ) := by unfold midG; positivity
  have hB' : 0 ≤ sc.L N^2*sc.B N^sc.d*Real.sqrt (sc.h N)*sc.r N^sc.d := by positivity
  have h1' : C*(Q*midG sc N)*Real.sqrt (sc.L N)*Q*(Q*sc.B N^sc.d)/Real.sqrt (N:ℝ) ≤
      C*Q^5*(midG sc N*Real.sqrt (sc.L N)*sc.B N^sc.d/Real.sqrt (N:ℝ)) := by
    calc _ = C*Q^3*(midG sc N*Real.sqrt (sc.L N)*sc.B N^sc.d/Real.sqrt (N:ℝ)) := by ring
      _  ≤  _ := by gcongr
  have h2' : C*Q*sc.L N^2*(Q*sc.B N^sc.d)*Real.sqrt (sc.h N)*(Q*sc.r N^sc.d) ≤
      C*Q^5*(sc.L N^2*sc.B N^sc.d*Real.sqrt (sc.h N)*sc.r N^sc.d) := by
    calc _ = C*Q^3*(sc.L N^2*sc.B N^sc.d*Real.sqrt (sc.h N)*sc.r N^sc.d) := by ring
      _  ≤  _ := by gcongr
  refine (add_le_add (add_le_add (add_le_add (h1.trans h1') (h2.trans h2')) h3) h4).trans_eq ?_
  unfold midU midC2
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring
end RieszChaos.ProofsB
