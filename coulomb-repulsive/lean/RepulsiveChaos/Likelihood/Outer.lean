module
public import RepulsiveChaos.Likelihood.Outer.MiddleKernel

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

noncomputable def forceRow {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (Z : Config N) (i j : Fin N) : Pos :=
  if i = j then 0 else
    charge N • coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1) -
      ((N:ℝ)-1)⁻¹ • E f t (Z i).1

noncomputable def middleGrad (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (z z' : Phase) : Pos :=
  gradient (fun v : Pos =>
    primitiveP f φ (middleForce χ δ σ N) N (avgTau δ N) t (z.1,v) z') z.2

noncomputable def tripleForceError {N : ℕ} (χ : ℝ → ℝ) (δ σ : ℝ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    ∑ k ∈ Finset.univ.filter (fun k => k ≠ i),
      inner ℝ (middleGrad χ δ σ N f φ t (Z i) (Z j)) (forceRow δ σ f t Z i k)

/-- A04: outer forcing test with constant independent of confidence a
(N₀ may depend on a). This quantifier order is required in the stop argument. -/
theorem outermost_test (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T,
        productLaw f t N {Z | C*a*likelihoodScale δ N <
          |scoreSum f (outerForce χ δ σ N) t Z|} ≤
          ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
  exact outermost_test_proof δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'

/-- A05: velocity derivative of the smooth middle kernel, separately centred
in the fresh mark. Both absolute rows are bounded; derivatives are genuine
off the physical core because R≫ε. A02, A03, F4, S3. -/
theorem middleGrad_bounds (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t ∈ Icc 0 T,
      let g := middleGrad χ δ σ N f φ t
      Measurable (Function.uncurry g) ∧
      (∀ z z', ‖g z z'‖ ≤ C*logScale N^K*charge N*avgTau δ N/(radiusR δ N)^2) ∧
      (∀ z, Integrable (g z) (markLaw f t) ∧ (∫ z', g z z' ∂markLaw f t) = 0 ∧
        Integrable (fun z' => ‖g z' z‖) (markLaw f t) ∧
        (∫ z', ‖g z z'‖ ∂markLaw f t) + (∫ z', ‖g z' z‖ ∂markLaw f t) ≤
          C*logScale N^K*charge N*(avgTau δ N)^2) := by
  sorry

/-- A05: exact actual-path chain rule for the middle primitive sum. -/
theorem middle_primitive_chain (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ Z : Config N, Z ∈ goodInitial δ σ → ∀ t ∈ Icc 0 T,
      let K := middleForce χ δ σ N
      let Zt := particleFlow δ σ t Z
      HasDerivAt (fun u => pairSum Finset.univ
        (primitiveP f φ K N (avgTau δ N) u) (particleFlow δ σ u Z))
        (-scoreSum f K t Zt +
          pairSum Finset.univ (primitiveB f φ K N (avgTau δ N) t) Zt +
          tripleForceError χ δ σ f φ t Zt) t := by
  sorry

/-- A06: near pair and repeated source price, with strict gain in p.
The small core part is factored through the signed g-row before taking
absolute values. A05, disjoint_tuple_test and S3. -/
theorem middle_near_repeated_test (δ σ T pad Cdata cdata a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        let g := middleGrad χ δ σ N f φ t
        let D := forceRow δ σ f t Z
        let s2 := (scatterS δ N)^2
        |∑ i, inner ℝ
          (∑ j ∈ Finset.univ.filter (fun j => j ≠ i), g (Z i) (Z j))
          (∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ ‖(Z i).1-(Z k).1‖ ≤ s2), D i k)| +
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ s2 < ‖(Z i).1-(Z j).1‖),
          |inner ℝ (g (Z i) (Z j)) (D i j)|) ≤ likelihoodScale δ N*(N:ℝ)^(-γ) := by
  sorry

/-- A07: distinct triple sum on r>s² with signed conditional centring,
fixed colour fibres and conditional_signed_test. -/
theorem middle_distinct_test (δ σ T pad Cdata cdata a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        |∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
            ∑ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧
              (scatterS δ N)^2 < ‖(Z i).1-(Z k).1‖),
              inner ℝ (middleGrad χ δ σ N f φ t (Z i) (Z j)) (forceRow δ σ f t Z i k)|
            ≤ likelihoodScale δ N*(N:ℝ)^(-γ) := by
  sorry

noncomputable def likelihoodEnvelope {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ)
    (Z : Config N) (u : ℝ) : ℝ :=
  likelihoodScale δ N + max 0 (likelihood δ σ f u Z)

/-- A08 (I:out): actual exterior integral, coefficient C independent of B.
A01–A07, transfer of fixed-time likelihood slices and exceptional lengths F5.
No likelihood bound is assumed beyond the stopping definition. -/
theorem exterior_integral (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B →
      ∃ C_B c_B γ : ℝ, 0 < C_B ∧ 0 < c_B ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        ∃ G : Set (Config N), SampleGood δ c_B C_B (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
          IntegrableOn (fun u =>
            scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x)
              u (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |∫ u in Icc 0 t,
            scoreSum f (fun x => coreForce (coreRadius δ N) σ x-nearForce χ δ σ N x)
              u (particleFlow δ σ u Z)| ≤
            C_B*likelihoodScale δ N*(N:ℝ)^(-γ) +
              C*(∫ u in Icc 0 t, likelihoodEnvelope δ σ f Z u) := by
  sorry

end RepulsiveChaos
