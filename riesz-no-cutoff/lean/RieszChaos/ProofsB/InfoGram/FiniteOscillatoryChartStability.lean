module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryChart
public import RieszChaos.ProofsB.InfoData.PerturbNonlinearParamLip

/-! # Compare two Coulomb charts on an inverse-frequency horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped NNReal

theorem fixed_oscillatory_chart_stability {τ K L B e : ℝ} {g h : Phase→ℝ}
    (hτ : 0<τ) (hK : 0≤K) (hL : 1≤L) (hB : 0≤B) (he : 0≤e)
    (P : FiniteOscillatoryChart (τ/L) K L g) (Q : FiniteOscillatoryChart (τ/L) K L h)
    (hLogLip : ∀ z w,|Real.log (g z)-Real.log (g w)|≤(B*L)*‖z-w‖)
    (hLog : ∀ z,|Real.log (g z)-Real.log (h z)|≤e)
    (hSmall : (8*Real.pi*K+2)*B*Real.exp ((1+K)*τ)*τ≤1/2) :
    ∀ t∈fixedTimeInterval (τ/L),∀ z,|Real.log (P.f t z)-Real.log (Q.f t z)|≤2*e := by
  have hL' : 0<L := zero_lt_one.trans_le hL
  let V : NNReal := ⟨K*L,by positivity⟩
  let W : NNReal := ⟨(1+K)*L,by positivity⟩
  have hG t : LipschitzWith V (selfField 1 P.f t) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (P.fieldDifferentiable t)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm,←w1_riesz_coulomb_field]
    exact (P.caps t x).2.2
  have hF t : LipschitzWith W (vlasovField (selfField 1 P.f) t) := by
    have hVW : max 1 V≤W := by
      rw [max_le_iff]
      constructor
      · rw [←NNReal.coe_le_coe]
        change (1:ℝ) ≤ (1+K)*L
        nlinarith [mul_nonneg hK hL'.le]
      · rw [←NNReal.coe_le_coe]
        change K*L ≤ (1+K)*L
        linarith
    intro x y
    refine (lipschitzWith_vlasovField hG t x y).trans ?_
    gcongr
  have eq : (8*Real.pi*K+2)*(B*L)*Real.exp ((W:ℝ)*(τ/L))*(τ/L)=
      (8*Real.pi*K+2)*B*Real.exp ((1+K)*τ)*τ := by
    have he : (W:ℝ)*(τ/L)=(1+K)*τ := by
      change ((1+K)*L)*(τ/L)=(1+K)*τ
      field_simp
    rw [he]
    field_simp
  exact (w1_nonlinear_log_stability (div_pos hτ hL').le hK (mul_nonneg hB hL'.le) he
    P.classical Q.classical P.characteristic Q.characteristic hF (fun t _=>P.positive t) (fun t _=>Q.positive t)
    (fun t _=>P.mass t) (fun t _=>Q.mass t) P.transport Q.transport
    (fun t _ x=>(P.caps t x).1) (fun t _ x=>(Q.caps t x).1)
    (fun t _ x=>(P.caps t x).2.1) (fun t _ x=>(Q.caps t x).2.1)
    hLogLip hLog (eq ▸ hSmall)).2.2

end RieszChaos.ProofsB
