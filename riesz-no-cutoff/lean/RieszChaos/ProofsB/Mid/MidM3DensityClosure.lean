module
public import RieszChaos.ProofsB.Mid.MidShiftedDensityClosure
public import RieszChaos.ProofsB.Mid.MidUniformIndependentActual
public import RieszChaos.ProofsB.Mid.MidPhysicalCertificate
public import RieszChaos.ProofsB.Mid.MidConditionalClosure
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Exact frozen lemma_mid conclusion from the primitive M3 rows and
the single extended first-norm estimate of the genuine shifted density.
The independent residual and all integrability obligations are now discharged. -/
theorem lemma_mid_of_M3_and_shifted_density {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α     ≤     2) (hdα : ∀ z∈K,(sc z).d     ≤     2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N,IsRieszParticleFlow α (S N))
    (hrows : ∀ η : ℝ,0<η→∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let p := shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s
      let g := midPrimitiveG p
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ B₀ : ℝ,0 ≤ B₀ ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N)^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
      (∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (position j-ζ)‖) ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).r N)^(sc z).d)))
    (hD : ∀ η : ℝ,0<η→∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      (∫⁻ X : Config N,ENNReal.ofReal |midPhysicalE2Density α T f Φ χ (sc z) s X| ∂(productLaw f s N))  ≤
        ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|)) :
    ∃ P : ℝ → (N : ℕ) → ConfigObservable N,
      (∀ z ∈ K, ∀ N s (τ : Equiv.Perm (Fin N)) Z,
        P z N s (Z ∘ τ) = P z N s Z) ∧
      (∀ z ∈ K, ∀ N, Measurable (Function.uncurry (P z N))) ∧
      (∀ z ∈ K, ∀ N, TransportDifferentiable T (S N) (P z N)) ∧
      (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s) ∧
      (∃ B : ℝ → ℕ → ℝ,
        (∀ z ∈ K, ∀ N s, s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
          |P z N s Z|    ≤    B z N) ∧
        ∃ η : ℝ, 0 < η ∧ UniformLittlePowerWith K η B (fun _ _ => 1)) ∧
      UniformShellTimeStarBound K T
        (fun z N s => configL1Norm f s (P z N s))
        (fun z N => Real.sqrt ((sc z).h N) * (sc z).r N ^ (sc z).d +
          (sc z).L N * (sc z).H N) ∧
      ∃ σ : ℝ, 0 < σ ∧ UniformShellTimeStarBound K T
        (fun z N s => midResidualL1 T f (S N) (P z N)
          (shellSymmetrisedKernel α χ ((sc z).r N) f) s)
        (fun z N => (sc z).h N ^ (-(1 : ℝ) / 2) * (sc z).r N ^ (sc z).d +
          (N : ℝ) ^ (-σ) * (sc z).H N) := by
  have hI := mid_uniform_independent_actual hsc hα hα2 hdα hb.toBaseProfile hframe hχ hS
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hrows η hη
      exact ⟨C,hC,H.mono (fun N h z hz s hs=>⟨(h z hz s hs).2.2.2.2.2.2.1,(h z hz s hs).2.2.2.1,(h z hz s hs).2.2.2.2.2.2.2⟩)⟩)
  have hW := mid_uniform_T_actual hsc hα hα2 hdα hb.toBaseProfile hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hrows η hη
      exact ⟨C,hC,H.mono (fun N h z hz s hs=>(h z hz s hs).2.2.2.1)⟩)
  have hZ := mid_uniform_Z_actual hsc hα hα2 hdα hb hframe hχ
    (fun η hη=>by
      obtain ⟨C,hC,H⟩ := hrows η hη
      refine ⟨C,hC,H.mono (fun N h z hz s hs=>?_ )⟩
      obtain ⟨h1,h2,h3,h4,h5,h6,_,_⟩ := h z hz s hs
      exact ⟨h1,h2,h3,h4,h5,h6⟩)
  exact lemma_mid_of_shifted_density hsc hα hα2 hdα hb hframe hχ S hS hZ hW hI hD
end RieszChaos.ProofsB
