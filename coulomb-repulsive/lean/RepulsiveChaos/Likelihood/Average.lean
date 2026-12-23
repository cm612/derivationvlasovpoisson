module
public import RepulsiveChaos.Likelihood.Stop
public import RepulsiveChaos.Infra.Scales
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- A fixed smooth scalar radial cutoff as in L254, with constant inner and
outer plateaux. It is constructed in radialCutoff_exists. -/
structure RadialCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) χ
  range : ∀ r, 0 ≤ χ r ∧ χ r ≤ 1
  inner : ∀ r ≤ 1, χ r = 1
  outer : ∀ r ≥ 2, χ r = 0

theorem radialCutoff_exists : ∃ χ : ℝ → ℝ, RadialCutoff χ := by
  refine ⟨fun r => Real.smoothTransition (2 - r), ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  · intro r
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro r hr
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

noncomputable def radialForce (χ : ℝ → ℝ) (K : Pos → Pos) (r : ℝ) (x : Pos) : Pos :=
  χ (‖x‖/r) • K x

noncomputable def nearForce (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) : Pos → Pos :=
  radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)

noncomputable def middleForce (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (x : Pos) : Pos :=
  radialForce χ (coreForce (coreRadius δ N) σ) (avgTau δ N) x -
    nearForce χ δ σ N x

noncomputable def outerForce (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (x : Pos) : Pos :=
  coreForce (coreRadius δ N) σ x -
    radialForce χ (coreForce (coreRadius δ N) σ) (avgTau δ N) x

/-- Reference transport data supplied by referenceFlow_exists (S2/F3).
Every estimate quantifies over this witness, not an arbitrary path. -/
def TransportsReference (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ReferenceFlow T pad f φ ∧
  ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
    (markLaw f t).map (φ s t) = markLaw f s

def averagingWindow (T pad τ t : ℝ) : Prop :=
  t ∈ Icc 0 T ∧ Icc t (t+τ) ⊆ paddedWindow T pad ∧ 0 < τ

noncomputable def primitiveP (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (K : Pos → Pos) (N : ℕ) (τ t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc 0 τ, (1-u/τ) *
    centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')

noncomputable def primitiveB (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (K : Pos → Pos) (N : ℕ) (τ t : ℝ) (z z' : Phase) : ℝ :=
  charge N * ∫ u in Icc 0 τ, τ⁻¹ *
    centredScore f K (t+u) (φ (t+u) t z) (φ (t+u) t z')

/-- A01: both primitive kernels are centred and satisfy their exact derivative
on reference paths. The force is continuous bounded odd, which includes true
soft core. F4 supplies cancellation; S2 supplies transport. -/
theorem primitive_transport {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ)
    (K : Pos → Pos) (hK : Continuous K) (hodd : ∀ x, K (-x) = -K x)
    (hKb : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖K x‖ ≤ B)
    (N : ℕ) (τ t : ℝ) (ht : averagingWindow T pad τ t) :
    (∀ Q ∈ ({primitiveP f φ K N τ t, primitiveB f φ K N τ t} :
        Set (Phase → Phase → ℝ)), Measurable (Function.uncurry Q) ∧
        (∀ z z', Q z z' = Q z' z) ∧
        ∀ z, Integrable (Q z) (markLaw f t) ∧
          (∫ z', Q z z' ∂markLaw f t) = 0) ∧
    ∀ z z', HasDerivAt (fun u =>
      primitiveP f φ K N τ u (φ u t z) (φ u t z'))
      (-charge N * centredScore f K t z z' + primitiveB f φ K N τ t z z') t := by
  sorry

/-- A02: co-moving visit estimate (no bound on absolute initial speeds).
The proof is uniform on padded short intervals. -/
theorem characteristic_visit (T pad C c Cball : ℝ) (hb : 0 < Cball) :
    ∃ Cvis τ₀ : ℝ, 0 < Cvis ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ z z' : Phase,
        (∫ u in Icc 0 τ, (if ‖(φ (t+u) t z).1-(φ (t+u) t z').1‖ ≤ Cball*r then
          min 1 (r+‖(φ (t+u) t z).2-(φ (t+u) t z').2‖) else 0)) ≤ Cvis*r := by
  sorry

/-- A03: shell estimates for both weighted primitive kernels, including projections.
A shell K is supported in the ball Cr, bounded by C/r² and odd continuous;
this also includes the physical ball at epsilon. -/
theorem primitive_shell_bounds (T pad C c Cball CK : ℝ)
    (hb : 0 < Cball) (hCK : 0 < CK) :
    ∃ B τ₀ : ℝ, 0 < B ∧ 0 < τ₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ t τ r : ℝ, averagingWindow T pad τ t → τ ≤ τ₀ → 0 < r → r ≤ τ →
      ∀ K : Pos → Pos, Continuous K → (∀ x, K (-x) = -K x) →
        (∀ x, Cball*r < ‖x‖ → K x = 0) → (∀ x, ‖K x‖ ≤ CK/r^2) →
      ∀ N : ℕ, 1 ≤ N →
      ∀ Q ∈ ({primitiveP f φ K N τ t, fun z z' => τ*primitiveB f φ K N τ t z z'} :
          Set (Phase → Phase → ℝ)),
        (∀ z z', |Q z z'| ≤ B*charge N/r) ∧
        (∀ z, Integrable (fun z' => |Q z z'|) (markLaw f t) ∧
          (∫ z', |Q z z'| ∂markLaw f t) ≤ B*charge N*τ*r) := by
  sorry

/-- A03: separate centred GLZ bounds with a strict gain. P and B use the
near and middle physical forces, not arbitrary kernels. A02/A03 and P4. -/
theorem primitive_product_test (δ σ T pad Cdata cdata confidence : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < confidence) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t ∈ Icc 0 T, averagingWindow T pad (avgTau δ N) t ∧
      ∃ G : Set (Config N), SampleGood δ confidence 1 (productLaw f t N) G ∧
        ∀ Z ∈ G,
          ∀ K ∈ ({nearForce χ δ σ N,middleForce χ δ σ N} : Set (Pos → Pos)),
            |pairSum Finset.univ (primitiveP f φ K N (avgTau δ N) t) Z| ≤
              likelihoodScale δ N * avgTau δ N * (N:ℝ)^(-γ) ∧
            |pairSum Finset.univ (primitiveB f φ K N (avgTau δ N) t) Z| ≤
              likelihoodScale δ N * (N:ℝ)^(-γ) := by
  sorry

end RepulsiveChaos
