module

public import RieszChaos.ProofsB.VariantSub.FixedProfileKernelStability
public import RieszChaos.ProofsB.VariantSub.VariantFieldStability
public import RieszChaos.ProofsB.VariantSub.WeightedTransportDifference
public import CoulombCutoff.Infra.VP.LocalFlow

/-! # Stability of the actual fixed point under a change of force -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory CoulombCutoff
open scoped NNReal Topology

set_option maxHeartbeats 1000000 in
theorem variant_inverse_kernel_stability :
    ∃ C : ℝ,0 ≤ C ∧
    ∀ {T R B B₁ W ε α ρ : ℝ} {χ : ℝ → ℝ},
      0 ≤ T  →  (hR : 0 ≤ R)  →  0 ≤ B  →  0 ≤ B₁  →  0 ≤ W  →  0 ≤ ε  → 
      VariantTailCutoff χ  →  1<α  →  α ≤ 2  →  0 ≤ ρ  → 
    ∀ {g : Phase  →  ℝ},Differentiable ℝ g  → 
      (∀ z,‖g z‖ ≤ B*w1PhaseWeight z)  → 
      (∀ z,‖fderiv ℝ g z‖ ≤ B₁*w1PhaseWeight z)  → 
    ∀ (Φ Φ₀ : ℝ → ℝ → Phase → Phase) (E₀ : ℝ → Pos → Pos),
      let U (s : ℝ) (z : Phase) := Φ 0 (clampLE T s) z
      let U₀ (s : ℝ) (z : Phase) := Φ₀ 0 (clampLE T s) z
      let f (s : ℝ) (z : Phase) := g (U s z)
      let f₀ (s : ℝ) (z : Phase) := g (U₀ s z)
      let E := variantRieszField α ρ χ f
      let K : NNReal := ⟨R,hR⟩
      let M := Real.exp ((max (1:NNReal) K:ℝ)*T)*T
      M*C*(2*B+B₁*3^10)*W ≤ 1/2  → 
      (∀ s,Continuous (U s))  →  (∀ s,Continuous (U₀ s))  → 
      (∀ s z,w1PhaseWeight (U s z) ≤ W*w1PhaseWeight z)  → 
      (∀ s z,w1PhaseWeight (U₀ s z) ≤ W*w1PhaseWeight z)  → 
      (∀ s x,‖E s x‖ ≤ R ∧ ‖E₀ s x‖ ≤ R)  → 
      (∀ s,LipschitzWith K (E s))  → 
      IsTimeDepFlow (CoulombCutoff.vlasovField E) Φ  → 
      IsTimeDepFlow (CoulombCutoff.vlasovField E₀) Φ₀  → 
      (∀ s x,‖variantRieszField α ρ χ f₀ s x-E₀ s x‖ ≤ ε)  → 
      ∀ t z,‖U t z-U₀ t z‖ ≤ 2*M*ε := by
  obtain ⟨C,hC,H⟩ := variant_weighted_field_stability
  refine ⟨C,hC,?_⟩
  intro T R B B₁ W ε α ρ χ hT hR hB hB₁ hW hε hχ hα hα₂ hρ g hg hg₀ hg₁
    Φ Φ₀ E₀ U U₀ f f₀ E K M hShort hc hc₀ hWt hW₀ hBound hLip hΦ hΦ₀ hEps
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hJ (s : ℝ) : |clampLE T s| ≤ T := abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hFlow (d : ℝ) (hd : 0 ≤ d) (h : ∀ s x,‖E s x-E₀ s x‖ ≤ d)
      (t : ℝ) (z : Phase) : ‖U t z-U₀ t z‖ ≤ M*d := by
    have hh := timedepFlow_sub_le (lipschitzWith_vlasovField hLip) hΦ hΦ₀
      (continuous_const (y:=d)) (s:=(0:ℝ)) (t:=clampLE T t)
      (fun s _ x=>by rw [norm_vlasovField_sub]; exact h s x.1) z
    rw [zero_sub,abs_neg,intervalIntegral.integral_const,smul_eq_mul,zero_sub,abs_mul,abs_neg,
      abs_of_nonneg hd] at hh
    refine hh.trans ((mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hJ t) (by positivity)))
      (mul_le_mul_of_nonneg_right (hJ t) hd) (by positivity) (Real.exp_pos _).le).trans_eq ?_)
    change Real.exp ((max (1:NNReal) K:ℝ)*T)*(T*d) = (Real.exp ((max (1:NNReal) K:ℝ)*T)*T)*d
    ring
  have hCoarse (t : ℝ) (z : Phase) : ‖U t z-U₀ t z‖ ≤ M*(2*R) :=
    hFlow _ (by positivity) (fun s x=>(norm_sub_le _ _).trans (by linarith [(hBound s x).1,(hBound s x).2])) t z
  let S := Set.range (fun p : ℝ×Phase=>‖U p.1 p.2-U₀ p.1 p.2‖)
  let d := sSup S
  have hS : BddAbove S := ⟨M*(2*R),by rintro _ ⟨p,rfl⟩; exact hCoarse p.1 p.2⟩
  have hdU (t : ℝ) (z : Phase) : ‖U t z-U₀ t z‖ ≤ d := le_csSup hS ⟨(t,z),rfl⟩
  have hd : 0 ≤ d := (norm_nonneg _).trans (hdU 0 0)
  let D := (2*B+B₁*3^10)*W*d
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hForce (s : ℝ) (x : Pos) : ‖E s x-E₀ s x‖ ≤ C*D+ε := by
    have h₁ (z : Phase) : ‖f s z‖ ≤ (B*W)*(japaneseBracket z^10)⁻¹ :=
      (hg₀ _).trans ((mul_le_mul_of_nonneg_left (hWt s z) hB).trans_eq (by unfold w1PhaseWeight; ring))
    have h₂ (z : Phase) : ‖f₀ s z‖ ≤ (B*W)*(japaneseBracket z^10)⁻¹ :=
      (hg₀ _).trans ((mul_le_mul_of_nonneg_left (hW₀ s z) hB).trans_eq (by unfold w1PhaseWeight; ring))
    have h₃ (z : Phase) : ‖f s z-f₀ s z‖ ≤ D*(japaneseBracket z^10)⁻¹ :=
      (variant_weighted_transport_difference hg hB hB₁ hg₀ hg₁
        (U s) (U₀ s) hW hd (hWt s) (hW₀ s) (hdU s) z).trans_eq
        (by unfold D w1PhaseWeight; ring)
    have h := H hχ hα hα₂ hρ (f s) (f₀ s) (hg.continuous.comp (hc s)) (hg.continuous.comp (hc₀ s))
      (mul_nonneg hB hW) (mul_nonneg hB hW) hD h₁ h₂ h₃ x
    exact (norm_sub_le_norm_sub_add_norm_sub (E s x) (variantRieszField α ρ χ f₀ s x) (E₀ s x)).trans
      (add_le_add h (hEps s x))
  have hSmall : d ≤ M*(C*D+ε) := by
    apply csSup_le (show S.Nonempty from ⟨_,⟨(0,0),rfl⟩⟩)
    rintro _ ⟨p,rfl⟩
    exact hFlow _ (by positivity) hForce p.1 p.2
  have hAbsorb : d ≤ 2*M*ε := by
    dsimp only [D] at hSmall
    nlinarith [mul_le_mul_of_nonneg_right hShort hd]
  exact fun t z=>(hdU t z).trans hAbsorb

end RieszChaos.ProofsB
