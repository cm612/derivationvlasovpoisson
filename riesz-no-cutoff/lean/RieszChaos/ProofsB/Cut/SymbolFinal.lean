module

public import RieszChaos.ProofsB.Cut.SymbolExtension
public import RieszChaos.ProofsB.Cut.SymbolTrial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs

theorem cut_symbol_at_of_mid (hmid : cut_symbol_mid) (h8a : cut_E8a) (h8b : cut_E8b)
    {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    (hp : UniformPolynomialLogDerivativeBounds T f)
    (a : ℝ → Phase → Pos) (ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N)) :
    cut_symbol_at T f a S ∧ ∀ s ∈ Icc 0 T, IsProbabilityMeasure (vlasovMeasure f s) := by
  obtain ⟨χ,hχ⟩ := pr_cutoff_exists
  obtain ⟨D,hα,hr,rfl,rfl,rfl,_,hF,hA⟩ := cut_symbol_trial hf hp a ha χ hχ S hS
  obtain ⟨M,hM⟩ := cut_symbol_mid_data_of_mid hmid D hf hp ha hS hF hA
  obtain ⟨U,hU⟩ := cut_symbol_small_witness D hr h8a h8b
  refine ⟨cut_symbol_assemble D hα hr hf ha hF hA hM hU (cut_symbol_outer_bound D hf ha hF hA),?_⟩
  intro s hs
  have h := D.prob 1 le_rfl s (profileTimeInterval_subset hs)
  rwa [hF] at h

theorem cut_symbol_end (hmid : cut_symbol_mid) (h8a : cut_E8a) (h8b : cut_E8b) :
  ∀ {T : ℝ} {f : ℝ → Phase → ℝ}
    (_hbase : BaseProfile 2 T f) (_hpoly : UniformPolynomialLogDerivativeBounds T f)
    (a : ℝ → Phase → Pos) (_ha : UniformPolynomialSymbolBounds T a)
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (_hS : ∀ N, IsRieszParticleFlow 2 (S N)),
    ∃ P : (N : ℕ) → SymbolCorrectionFamily N,
      (∀ N, Measurable (Function.uncurry (P N f a))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N f a)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        ∀ Z : Config N, |P N f a s Z| ≤ C) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T,
        Integrable (Function.uncurry (symbolKernel 2 a s))
          ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
        IsSeparatelyCentred (vlasovMeasure f s)
          (separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s))) ∧
      (∀ N s, s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (S N) (P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) s) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Icc 0 T, microCoulombError T f (S N) (P N f a)
          (fun r => separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) s ≤ C * (N : ℝ)^ε) ∧
      (∀ (N : ℕ) (f' : ℝ → Phase → ℝ) (a' : ℝ → Phase → Pos) s,
        s ∈ Set.Icc (0 : ℝ) T →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), f t = f' t) →
        (∀ t ∈ Set.Icc (0 : ℝ) (s + (N : ℝ) ^ (-2 * coulombOmega)), a t = a' t) →
        ∀ r ∈ Set.Icc (0 : ℝ) s,
          P N f a r = P N f' a' r ∧
          ∀ Z : Config N, IsCollisionFree Z →
            particleTransportDerivative T (S N) (P N f a) r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f r) (symbolKernel 2 a r)) Z =
            particleTransportDerivative T (S N) (P N f' a') r Z +
              pairKernelAverage
                (separatelyCentredKernel (vlasovMeasure f' r) (symbolKernel 2 a' r)) Z) := by
  intro T f hf hp a ha S hS
  obtain ⟨h,hpμ⟩ := cut_symbol_at_of_mid hmid h8a h8b hf hp a ha S hS
  refine ⟨cut_symbol_extension T S f a,?_⟩
  simp only [cut_symbol_extension_self]
  have hsel : cut_symbol_selector T S f a = Classical.choose h := by
    unfold cut_symbol_selector
    rw [dite_eq_left h]
  obtain ⟨hm,ht,hb,hi,he⟩ := Classical.choose_spec h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rwa [hsel]
  · rwa [hsel]
  · rwa [hsel]
  · intro s hs
    have h' := profileTimeInterval_subset hs
    let _ := hpμ s hs
    obtain ⟨hi,hj⟩ := cut_symbol_rows hf ha h'
    exact ⟨hj,(cut_symbol_center (cut_symbol_symm a s) (cut_symbol_meas ha h') hi hj).2.2⟩
  · rwa [hsel]
  · rwa [hsel]
  · intro N g b s hs hfg hab r hr
    have hu := cut_symbol_extension_local S N hs hfg hab r hr
    dsimp only at hu
    rw [cut_symbol_extension_self] at hu
    exact ⟨hu.1,fun Z _ => hu.2 Z⟩

end RieszChaos.ProofsB
