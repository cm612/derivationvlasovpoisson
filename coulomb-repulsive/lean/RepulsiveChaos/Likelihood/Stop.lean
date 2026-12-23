module
public import RepulsiveChaos.Likelihood.Identity

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- First positive likelihood hit, defaulting to T. The set contains T;
under the data conditions it is bounded below, so sInf is genuine. -/
noncomputable def stopTime {N : ℕ} (δ σ T B : ℝ) (f : ℝ → Phase → ℝ)
    (Z : Config N) : ℝ :=
  sInf ({T} ∪ {t ∈ Icc 0 T | B*likelihoodScale δ N ≤ likelihood δ σ f t Z})

def SampleGood {N : ℕ} (δ c C : ℝ) (μ : Measure (Config N))
    (G : Set (Config N)) : Prop :=
  MeasurableSet G ∧ μ Gᶜ ≤ ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N))

/-- F5: compact first-hit set, measurable stop and exact hit when before T.
Uses likelihood_identity (F4) and particleFlow_facts (F3). -/
theorem stopTime_facts (δ σ T pad C c B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    (N : ℕ) (hN : 1 ≤ N) :
    Measurable (stopTime (N := N) δ σ T B f) ∧
    (∀ Z : Config N, stopTime δ σ T B f Z ∈ Icc 0 T) ∧
    (∀ Z : Config N, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
      likelihood δ σ f t Z ≤ B*likelihoodScale δ N) ∧
    (∀ Z : Config N, stopTime δ σ T B f Z < T →
      likelihood δ σ f (stopTime δ σ T B f Z) Z = B*likelihoodScale δ N) := by
  sorry

/-- F5: fixed deterministic-time change of measure, restricted to pre-stop
initial labels. F3 supplies pushforward and density, F4/F5 likelihood control. -/
theorem likelihood_transfer {δ σ T pad C c B : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : Set (Config N)) (hA : MeasurableSet A) :
    productLaw f 0 N {Z | t ≤ stopTime δ σ T B f Z ∧ particleFlow δ σ t Z ∈ A}
      ≤ ENNReal.ofReal (Real.exp (B*likelihoodScale δ N)) * productLaw f t N A := by
  sorry

/-- F5: transfer of polynomially many prescribed grid times, together with
an exceptional-time test. An input test A(t,Z) has failure probability e^-ap
under the product law at each deterministic t. No test at a random stop. -/
theorem transferred_tests (δ σ T pad Cdata cdata B a : ℝ) (K : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) (ha : B+3 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ times : Finset ℝ, (∀ t ∈ times, t ∈ Icc 0 T) → times.card ≤ N^K →
      ∀ A : Set (ℝ × Config N), MeasurableSet A →
      (∀ t ∈ Icc 0 T, productLaw f t N {Z | (t,Z) ∈ A} ≤
        ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N))) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        ∀ Z ∈ G,
          (∀ t ∈ times, t ≤ stopTime δ σ T B f Z →
            (t,particleFlow δ σ t Z) ∉ A) ∧
          volume {t ∈ Icc 0 (stopTime δ σ T B f Z) |
            (t,particleFlow δ σ t Z) ∈ A} ≤
              ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := by
  sorry

/-- F5: uniform velocity/position polynomial bound for exceptional-length
integration. The sharper speed cap uses a deterministic mesh and transfer. -/
theorem preStop_path_caps (δ σ T pad Cdata cdata B : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1)
    (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ t ∈ Icc 0 (stopTime δ σ T B f Z),
          ∀ i, ‖(particleFlow δ σ t Z i).2‖ ≤ C*likelihoodScale δ N ∧
            ‖(particleFlow δ σ t Z i).1‖ ≤ C*(N:ℝ)^3 := by
  sorry

end RepulsiveChaos
