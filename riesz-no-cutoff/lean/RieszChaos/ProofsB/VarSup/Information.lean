module

public import RieszChaos.ProofsB.VarSup.FisherGap
public import RieszChaos.ProofsB.VarSup.Average

/-! # Information from encounter data on all active parameter boxes -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

variable {ι : Type} {ell : ℕ → ℕ}

/-- Per-parameter analytic and geometric assumptions. The reference error is
zero for the pure law when its score transport identity is exact. -/
def VarSupEncounter {n : ℕ} (α τ L H E S a b K : ℝ) (m N : ℕ)
    (P : ParameterizedLaw n) (r t : ℝ) (η : ParameterSpace n) : Prop :=
  ∃ (f : ℝ → Phase → ℝ) (D : LinearisedPropagatorData α τ f),
    BaseProfile α τ f ∧
    (∀ u ∈ profileTimeInterval τ, ∀ x y : Phase,
      ‖rieszField α f u (position x) - rieszField α f u (position y)‖ ≤ L * phaseDist x y) ∧
    (∀ u ∈ profileTimeInterval τ, ∀ z, japaneseBracket z ^ 8 * ‖f u z‖ ≤ H) ∧
    (∀ u ∈ profileTimeInterval τ, ∀ z : Phase, ‖rieszField α f u (position z)‖ ≤ E) ∧
    (∀ u ∈ profileTimeInterval τ, ∀ z : Phase, ‖velocityScore f u z‖ ≤ S) ∧
    ∃ v : Fin n → Lp ℝ 2 (vlasovMeasure f 0),
      fisherInitial P r η = varSupGram v ∧
      matrixHSSq (fisherTime P r N t η - varSupGram (fun i => D.Ufam t 0 (v i))) ≤ K ∧
      ∃ s : Finset (Fin n × Fin n), a*(m:ℝ)^10 ≤ s.card ∧
        ∀ p ∈ s, b*(m:ℝ)^(α-7) ≤ |inner ℝ (v p.1) (J_t D.Tfam t (v p.2))|

/-- The block conditions use the same observation slab and the same mesh
range as the posterior theorem. Only the geometric input uses a single scale. -/
def VarSupBlockData (α τ L H E S a b K T c C D Cstar : ℝ) (m₀ : ℕ)
    (f : VarSupParameters ell → Phase → ℝ)
    (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → m₀ ≤ 2^j →
    ((2^j : ℕ) : ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) →
    (N:ℝ)^(-(1:ℝ)/100) ≤ varSupAmplitude D j →
    (ell j:ℝ) ≤ C * ((2^j : ℕ) : ℝ)^6 ∧
    ∀ i, ∀ t ∈ Icc (T/2) T, ∀ p, VarSupBox ell D p →
      let P := varSupActive f q i j p
      let r := varSupAmplitude D j
      FisherSpectralBounds P r N t c C ∧ PosteriorDerivativeBounds P r N t (2^j) Cstar ∧
      PosteriorDensityAssumptions P r N t ∧
      ∀ η ∈ doubledParameterBox r (ell j), VarSupEncounter α τ L H E S a b K (2^j) N P r t η

/-- Choose the window before the scale-count and entry constants. This allows
both constants to depend on the lower endpoint of the observation slab. -/
theorem varSup_information_window {α τ : ℝ} (hα : 2 < α ∧ α < 3) (hτ : 0 < τ)
    (L H E S : ℝ) (hL : 0 ≤ L) (hH : 0 ≤ H) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    ∃ δ ∈ Ioc 0 τ, ∀ T ∈ Ioc 0 δ, ∀ a b K c C D Cstar : ℝ,
      0 < a → 0 < b → 0 < C → ∀ m₀ : ℕ, ∃ m₁ : ℕ,
      ∀ (f : VarSupParameters ell → Phase → ℝ)
        (q : ℕ → ι → ℝ → VarSupParameters ell → Phase → ℝ),
        VarSupBlockData α τ L H E S a b K T c C D Cstar m₀ f q →
        VarSupInformation α T c C D (a*b^2/4) Cstar m₁ f q := by
  obtain ⟨δ,hδ,hgap⟩ := varSup_gap_window hα hτ L H E S hL hH hE hS
  refine ⟨δ,hδ,?_⟩
  intro T ht a b K c C D Cstar ha hb hC m₀
  obtain ⟨m₂,hg⟩ := hgap a b C K ha hb hC.le
  refine ⟨max m₀ m₂,?_⟩
  intro f q h
  unfold VarSupBlockData at h
  unfold VarSupInformation
  filter_upwards [h] with N hN
  intro j hj hm hscale hamp
  obtain ⟨h₀,h₂⟩ := max_le_iff.mp hm
  obtain ⟨hd,hblock⟩ := hN j hj h₀ hscale hamp
  refine ⟨hd,?_⟩
  intro i t hu p hp
  obtain ⟨hspec,hder,hden,henc⟩ := hblock i t hu p hp
  refine ⟨hspec,hder,hden,?_⟩
  intro η hη
  obtain ⟨g,A,hg₀,hlip,hdec,hfield,hscore,v,hv,hk,s,hs,he⟩ := henc η hη
  have htime : t ∈ Icc 0 δ := ⟨by linarith [ht.1,hu.1],hu.2.trans ht.2⟩
  exact hg (2^j) h₂ hg₀ A hlip hdec hfield hscore t htime
    (varSupActive f q i j p) (varSupAmplitude D j) N η v hv (hspec η hη).1.2 hk s hs he

end RieszChaos.ProofsB
