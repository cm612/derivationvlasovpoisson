module
public import RepulsiveChaos.Infra.Flow
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- F4: reference one-mark law. Its probability and transport properties
follow from RepulsiveData and referenceFlow_exists. -/
noncomputable def markLaw (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  CoulombCutoff.initialMeasure (f t)

/-- The paper's spatial force convolution, not a prescribed mean field. -/
noncomputable def forceMean (K : Pos → Pos) (f : ℝ → Phase → ℝ)
    (t : ℝ) (x : Pos) : Pos :=
  ∫ z, K (x-z.1) ∂markLaw f t

noncomputable def pairScore (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (t : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (score f t z-score f t z') (K (z.1-z'.1))

noncomputable def centreKernel (μ : Measure Phase) (U : Phase → Phase → ℝ)
    (z z' : Phase) : ℝ :=
  U z z' - (∫ a, U z a ∂μ) - (∫ a, U a z' ∂μ) +
    (∫ a, ∫ b, U a b ∂μ ∂μ)

noncomputable def centredScore (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (t : ℝ) : Phase → Phase → ℝ :=
  centreKernel (markLaw f t) (pairScore f K t)

noncomputable def pairSum {N : ℕ} (S : Finset (Fin N))
    (U : Phase → Phase → ℝ) (Z : Config N) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), U (Z i) (Z j)

noncomputable def scoreSum {N : ℕ} (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (t : ℝ) (Z : Config N) : ℝ :=
  charge N * pairSum Finset.univ (centredScore f K t) Z

noncomputable def likelihoodRate {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, inner ℝ (score f t (Z i)) (force δ σ Z i-E f t (Z i).1)

/-- F4: probability and measurable joint density of the one-mark reference law. -/
theorem markLaw_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, IsProbabilityMeasure (markLaw f t) ∧
      (∀ N : ℕ, productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t)) := by
  sorry

/-- F4: pointwise velocity integration by parts, including integrability. -/
theorem score_velocity_cancel {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, ∀ x : Pos,
      Integrable (fun v : Pos => f t (x,v) • score f t (x,v)) volume ∧
      (∫ v : Pos, f t (x,v) • score f t (x,v)) = 0 := by
  sorry

/-- F4: exact symmetric projection formula for any bounded odd force.
Uses score_velocity_cancel. Joint measurability and boundedness guarantee
all centring integrals are genuine; no derivative of the particle density. -/
theorem centredScore_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) (K : Pos → Pos)
    (hKm : Measurable K) (hKodd : ∀ x, K (-x) = -K x)
    (hKb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖K x‖ ≤ M) :
    ∀ t ∈ paddedWindow T pad,
      Measurable (Function.uncurry (centredScore f K t)) ∧
      (∀ z, Integrable (pairScore f K t z) (markLaw f t) ∧
        (∫ z', pairScore f K t z z' ∂markLaw f t) =
          inner ℝ (score f t z) (forceMean K f t z.1)) ∧
      (∫ z, ∫ z', pairScore f K t z z' ∂markLaw f t ∂markLaw f t) = 0 ∧
      (∀ z z', centredScore f K t z z' = centredScore f K t z' z) ∧
      (∀ z, Integrable (centredScore f K t z) (markLaw f t) ∧
        (∫ z', centredScore f K t z z' ∂markLaw f t) = 0) ∧
      (∀ {N : ℕ} (Z : Config N), 1 ≤ N →
        scoreSum f K t Z =
          (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j)) -
          (1-charge N) * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)) := by
  sorry

/-- F4: cutoff bias from oddness and gradient of the spatial density. -/
theorem cutoff_mean_bias (T pad C c : ℝ) :
    ∃ B : ℝ, 0 < B ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ t ∈ paddedWindow T pad, ∀ ε σ : ℝ, 0 < ε → ε ≤ 1 → 0 < σ → σ < 1 →
      ∀ x, Integrable (fun z => coreForce ε σ (x-z.1)) (markLaw f t) ∧
        ‖forceMean (coreForce ε σ) f t x-E f t x‖ ≤ B*ε^2 := by
  sorry

/-- F4: exact derivative from the density version (F3) and VP equation, then O(1)
bias from cutoff_mean_bias; uniform in the absolute velocities and N. -/
theorem likelihood_identity (δ σ T pad C c : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) :
    ∃ B : ℝ, 0 < B ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ N : ℕ, 1 ≤ N →
      (∀ Z : Config N, likelihood δ σ f 0 Z = 0) ∧
      (∀ (Z : Config N), Z ∈ goodInitial δ σ →
        ∀ t ∈ Icc 0 T,
          HasDerivAt (fun u => likelihood δ σ f u Z)
            (likelihoodRate δ σ f t (particleFlow δ σ t Z)) t) ∧
      (∀ t ∈ Icc 0 T, ∀ Z : Config N,
        |likelihoodRate δ σ f t Z -
           scoreSum f (coreForce (coreRadius δ N) σ) t Z| ≤ B) ∧
      (∀ (Z : Config N), ∀ t ∈ Icc 0 T,
        |likelihood δ σ f t Z| ≤ B * (N:ℝ) * (coreRadius δ N)⁻¹^2 * t) := by
  sorry

end RepulsiveChaos
