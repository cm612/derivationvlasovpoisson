module
public import RieszChaos.ProofsB.InfoData.VariantActualDatum
public import RieszChaos.ProofsB.InfoData.PerturbFixedQParam
public import RieszChaos.ProofsB.InfoData.PerturbInitialParam

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff

/-- The actual variant law with N-dependent Vlasov profiles satisfies the
exact posterior regularity, uniformly over both candidate references and
all admissible population kernels. -/
theorem w1_variant_posterior_regularity (M : ℕ) (hM : 6≤M) (C : ℕ→ℝ) :
    ∃ τ : ℝ,0<τ ∧ ∀ L : ℝ,1≤L→∃ K_L : ℝ,0<K_L ∧
    ∀ (α ρ : ℕ→ℝ) (χ : ℝ→ℝ),VariantTailCutoff χ→
      (∀ N≥2,1<α N ∧ α N≤2)→(∀ N≥2,0≤ρ N)→
    ∀ (m ell : ℕ) (a : ℝ) (B : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput M m ell a C B h →
      ∃ x : ParameterSpace ell→VariantDatumRaw,
      (∀ η∈doubledParameterBox a ell,variantDatumInitial (x η)=w1PerturbDatum L B h η ∧
        IsFiniteVariantDatum M (τ/L) α ρ χ (x η)) ∧
      ∀ N≥2,∀ t∈fixedTimeInterval (τ/L),∀ choice : FixedQChoice,
        PosteriorDerivativeBounds
          ⟨w1PerturbDatum L B h,fun n t η=>fixedQ choice (variantDatumProfile (x η) n) n t⟩
          a N t m K_L := by
  obtain ⟨τ,hτ,H⟩ := w1_variant_actual_datum M hM C
  obtain ⟨K₀,hK₀,H₀⟩ := w1_perturb_initial_param (M:=M) C
  refine ⟨τ,hτ,?_⟩
  intro L hL
  obtain ⟨K,hK,HK⟩ := H L hL
  refine ⟨K₀+6*K^3,by positivity,?_⟩
  intro α ρ χ hχ hα hρ m ell a B h Hinput
  obtain ⟨x,hx,hjets⟩ := HK α ρ χ hχ hα hρ m ell a B h Hinput
  refine ⟨x,hx,?_⟩
  intro N hN t ht choice
  exact w1_perturb_posterior_from_jets Hinput.a_pos hK₀.le hK t
    (f:=fun η=>variantDatumProfile (x η) N)
    (fun η hη z=>(hx η hη).2.positive N hN t ht z)
    (H₀ L m ell a B h Hinput) (hjets N hN t ht) choice N (by omega)

end RieszChaos.ProofsB
