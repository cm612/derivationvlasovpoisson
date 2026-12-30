module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryChart

/-! # The zero-dimensional physical chart gives an actual finite regularity datum -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

theorem fixed_oscillatory_chart_datum {M m ell : ℕ} {C : ℕ→ℝ} {a K L τ : ℝ}
    {B : Phase→ℝ} {h : Fin ell→Phase→ℝ} (hI : W1PerturbInput M m ell a C B h)
    {η : ParameterSpace ell} (hη : η∈doubledParameterBox a ell)
    (hτ : 0<τ) (hL : 1≤L) (hK : 0<K)
    (P : FiniteOscillatoryChart (τ/L) K L (w1PerturbDatum L B h η))
    (S : ∀ N : ℕ,ℝ→Config N→Config N) (hS : ∀ N,IsRieszParticleFlow 2 (S N)) :
    IsFiniteFixedDatum M (τ/L) (w1PerturbDatum L B h η,P.f,S) := by
  have hL' : 0<L := zero_lt_one.trans_le hL
  have hT := div_pos hτ hL'
  obtain ⟨hReg,hDecay,Ls,hLs,hLip⟩ := w1_phase_bootstrap M C L (τ/L) hL hT m ell a B h hI η hη
    P.f P.φ P.initial P.classical P.characteristic P.transport P.positive P.mass
    P.fieldContinuous P.fieldDifferentiable P.fieldDerivativeContinuous ⟨K,hK,P.caps⟩
  have hScore := w1_perturb_score_on_flow hI η hη L τ K hL hτ hK
    P.f P.φ P.characteristic P.transport P.positive P.fieldContinuous P.fieldDifferentiable P.fieldDerivativeContinuous
    (fun t x=>(P.caps t x).2.1) (fun t x=>(P.caps t x).2.2)
  let R := (2+3*|C 1|)*Real.exp ((1+K)*τ)+(1+K)*Real.exp ((1+K)*τ)+K
  have hR : 0≤R := by dsimp [R]; positivity
  have hUniform : ∀ t∈fixedTimeInterval (τ/L),∀ z,‖velocityScore P.f t z‖≤R*(1+τ*L)+L := by
    intro t ht z
    let v := (L*Real.cos (L*(velocity z) 0)) • EuclideanSpace.single (0:Fin 3) (1:ℝ)
    have hv : ‖v‖ ≤ L := by
      unfold v
      simp only [norm_smul,PiLp.norm_single,Real.norm_eq_abs,abs_one,mul_one,abs_mul,abs_of_nonneg hL'.le]
      exact mul_le_of_le_one_right hL'.le (Real.abs_cos_le_one _)
    exact (norm_le_insert' (velocityScore P.f t z) v).trans (by
      linarith [show ‖velocityScore P.f t z-v‖ ≤ R*(1+τ*L) from hScore t ht z])
  exact ⟨⟨hT,P.initial,fun t _=>P.positive t,P.classical,fun t _=>P.mass t,
      w1_field_boundedLipschitz hK.le hL'.le P.fieldDifferentiable
        (fun t x=>(P.caps t x).2.1) (fun t x=>(P.caps t x).2.2),
      ⟨⟨R*(1+τ*L)+L,by positivity,hUniform⟩,Ls,hLs,hLip⟩,hS⟩,
    (w1_perturb_contDiff hI η L).of_le (by exact_mod_cast (show M≤M+10 by omega)),hReg,hDecay⟩

end RieszChaos.ProofsB
