module
public import ChaosF.Section7.Proofs.SignedIncrAbsolute
public import ChaosF.Section7.Proofs.SignedIncrLinearPointwise
public import ChaosF.Section7.Proofs.SignedIncrVarianceAssembly

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The third frozen moment is the checked absolute first moment
times the checked displacement-linear uniform cap. -/
theorem signed_incr_variance_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0<C' ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C*logScale N^m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C*logScale N^m) Zh S M →
      ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n) (ω : Fin n → Pos × Pos),
      (∫ x, (Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e)^2 ∂(F.pairLaw L.I.a Zh M e)) ≤ 
        (C'*logScale N)*(charge N/F.E.ε N^2*(charge N/scRf N^2)*(dpair F L χ Zh M e)^2) := by
  obtain ⟨Ca,hCa,Na,ha⟩ := signed_incr_absolute_proof P hP Bs T pad Cf cf χ A C m Cl ml
  obtain ⟨Cp,hCp,Np,hp⟩ := signed_incr_linear_pointwise_proof P hP Bs T pad Cf cf χ A C m Cl ml
  obtain ⟨_,_,_,_,Nd,hD⟩ := signed_incr_offset_density P hP Bs T pad Cf cf
  obtain ⟨Nε,hε⟩ := cap_scales Cf
  refine ⟨Ca*Cp,by positivity,max Na (max Np (max Nd Nε)),?_⟩
  intro F N L hn h ho Zh S hS n M hM ξ C₁ e ω
  let μ := F.pairLaw L.I.a Zh M e
  let X := fun x => Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e
  let d := dpair F L χ Zh M e
  have hd : 0 ≤ d := signed_dpair_nonneg F L χ Zh M e
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hlog : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le h.two
  have hrho := (hε N (by omega) F.E.β h.env.beta).2.2.2.2.2.1
  obtain ⟨G,hG,_,hE⟩ := signed_incr_conditional_kernel L χ Zh P Bs T pad Cf cf h hpF ho.1 hrho M ξ C₁ ω e
  let τ := (volume : Measure ℝ).restrict (Icc L.I.b L.T')
  have hXm : Measurable X := by
    have he : X = fun x => ∫ t,G (x,t) ∂τ := funext hE
    rw [he]
    exact (hG.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
  letI : IsProbabilityMeasure (F.offLaw N L.I.a (Zh (M e).1)) := (hD (by omega : Nd ≤ N) h _).1
  letI : IsProbabilityMeasure (F.offLaw N L.I.a (Zh (M e).2)) := (hD (by omega : Nd ≤ N) h _).1
  letI : IsProbabilityMeasure μ := by unfold μ Pred.pairLaw; infer_instance
  have hc : ∀ᵐ x ∂μ, |X x| ≤ Cp*(charge N/F.E.ε N^2*d) :=
    ae_of_all _ fun x => by
      simpa only [X,d,mul_assoc] using hp F N L (by omega) h ho Zh S hS n M hM ξ C₁ e (Function.update ω e x)
  have hA := ha F N L (by omega) h ho Zh S hS n M hM ξ C₁ e ω
  exact (signed_incr_variance_from_absolute μ X hXm.aemeasurable (Ca*logScale N) Cp (charge N)
    (scRf N) (F.E.ε N) d (mul_nonneg hCa.le (zero_le_one.trans hlog)) hCp.le hq hd hc hA).trans_eq (by ring)

end ChaosF.S7
