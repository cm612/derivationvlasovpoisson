module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryClock

/-! # Stability and spectral margins are uniform in the oscillation frequency -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem fixed_oscillatory_clock_budgets {τ₀ K B₀ : ℝ}
    (hτ₀ : 0<τ₀) (hK : 0≤K) (hB₀ : 0<B₀) :
    ∃ τcap : ℝ,0<τcap ∧ τcap≤τ₀ ∧
      ∀ τ,0<τ→τ≤τcap→
      (8*Real.pi*K+2)*B₀*Real.exp ((1+K)*τ)*τ≤1/2 ∧
      ∀ L E : ℝ,1≤L→0≤E→E≤1→
        let T := τ/L
        let Kgen := L*(1+E)*(K*(4*Real.pi)+1+K)
        T≤1 ∧ Kgen*Real.exp (Kgen*T)*T≤1/2 := by
  let A := (8*Real.pi*K+2)*B₀*Real.exp (1+K)
  let U := 2*(K*(4*Real.pi)+1+K)
  have hA : 0<A := by dsimp [A]; positivity [Real.pi_pos]
  have hU : 0<U := by dsimp [U]; positivity [Real.pi_pos]
  let τcap := min (min τ₀ 1) (min (1/(2*A)) (1/(2*U*Real.exp U)))
  have hτcap : 0<τcap := by dsimp [τcap]; positivity
  refine ⟨τcap,hτcap,(min_le_left _ _).trans (min_le_left _ _),?_⟩
  intro τ hτ hτ'
  have hτ1 : τ≤1 := hτ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτA : τ≤1/(2*A) := hτ'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτU : τ≤1/(2*U*Real.exp U) := hτ'.trans ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · have hE : Real.exp ((1+K)*τ)≤Real.exp (1+K) :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hτ1)
    calc
      _ ≤ A*τ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hE (by positivity [Real.pi_pos])) hτ.le
      _ ≤ 1/2 := by have hh := (le_div_iff₀ (by positivity : 0<2*A)).mp hτA; nlinarith
  · intro L E hL hE hE1 T Kgen
    have hL' : 0<L := zero_lt_one.trans_le hL
    have hT : 0≤T := div_nonneg hτ.le hL'.le
    have hUl : Kgen≤U*L := by
      dsimp [Kgen,U]
      calc
        _ ≤ L*2*(K*(4*Real.pi)+1+K) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hE1]) hL'.le) (by positivity [Real.pi_pos])
        _ = _ := by ring
    have hUT : Kgen*T≤U*τ := (mul_le_mul_of_nonneg_right hUl hT).trans_eq (by dsimp [T]; field_simp)
    have hUE : Real.exp (Kgen*T) ≤ Real.exp U :=
      Real.exp_le_exp.mpr (hUT.trans (mul_le_of_le_one_right hU.le hτ1))
    refine ⟨(div_le_self hτ.le hL).trans hτ1,?_⟩
    have h0 : 0≤Kgen*T := mul_nonneg (by dsimp [Kgen]; positivity [Real.pi_pos]) hT
    calc
      _ = (Kgen*T)*Real.exp (Kgen*T) := by ring
      _ ≤ (U*τ)*Real.exp U := mul_le_mul hUT hUE (Real.exp_nonneg _) (by positivity)
      _ ≤ 1/2 := by
        have hh := (le_div_iff₀ (by positivity : 0<2*U*Real.exp U)).mp hτU
        nlinarith

end RieszChaos.ProofsB
