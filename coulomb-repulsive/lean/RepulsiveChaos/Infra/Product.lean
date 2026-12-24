module

public import RepulsiveChaos.Setting.Basic
public import RepulsiveChaos.Infra.Product.P1
public import RepulsiveChaos.Infra.Product.P2
public import RepulsiveChaos.Infra.Product.P3
public import RepulsiveChaos.Infra.Product.P5
public import CoulombCutoff.Infra.Probability.Undecouple

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

universe u v

/-- P1: kernels on a finite collection of tuples of at most d labels; support may have
different cardinalities. The single exceptional set works for all weights, even adaptive. -/
theorem disjoint_tuple_test {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {ι : Type v} [Fintype ι] (support : ι → Finset (Fin N))
    (hcard : ∀ a, (support a).card ≤ d)
    (T : ι → (Fin N → α) → ℝ)
    (hTm : ∀ a, Measurable (T a)) (hT0 : ∀ a Z, 0 ≤ T a Z)
    (hint : ∀ a, Integrable (T a) (Measure.pi fun _ : Fin N => μ))
    (hdep : ∀ a Z Z', (∀ i ∈ support a, Z i = Z' i) → T a Z = T a Z') :
    let P := Measure.pi (fun _ : Fin N => μ)
    let m := ∑ a, ∫ Z, T a Z ∂P
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      P Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) ∧
      ∀ Z ∈ G, ∀ w : ι → ℝ, (∀ a, 0 ≤ w a ∧ w a ≤ 1) →
      ∀ J : ℝ, 0 ≤ J →
        (∀ i, (∑ a ∈ Finset.univ.filter (fun a => i ∈ support a), w a * T a Z) ≤ J) →
        (∑ a, w a * T a Z) ≤ 2 * Real.exp 1 * m + 2 * (n : ℝ) * d * J := by
  exact disjoint_tuple_test_proof μ hd hn support hcard T hTm hT0 hint hdep

/-- P2: measurable retained list with bounds for rows from *all* centres.
    The threshold may depend on confidence and fixed logarithmic powers, not on N or kernel. -/
theorem omit_rows {α : Type u} [MeasurableSpace α] (θ A B : ℝ) (k : ℕ)
    (hθ : 0 < θ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (U : α → α → ℝ),
      Measurable (Function.uncurry U) →
      (∀ z z', 0 ≤ U z z' ∧ U z z' ≤ 1) →
      (∀ z, (N : ℝ) * (∫ z', U z z' ∂μ) ≤ B * logScale N ^ k) →
      ∃ removed : (Fin N → α) → Finset (Fin N),
        (∀ i : Fin N, MeasurableSet {Z | i ∈ removed Z}) ∧
        ∃ G : Set (Fin N → α), MeasurableSet G ∧
        (Measure.pi fun _ : Fin N => μ) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-A * (N : ℝ)^θ)) ∧
        ∀ Z ∈ G,
          ((removed Z).card : ℝ) ≤ C * (N : ℝ)^θ * logScale N ^ K ∧
          ∀ i, (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ removed Z), U (Z i) (Z j))
            ≤ C * logScale N ^ K := by
  exact omit_rows_proof θ A B k hθ hA hB

/-- P3: two-time conditional joint spatial mass (transport from S2/referenceFlow_exists).
    The fixed marked path is arbitrary, not bounded in absolute speed. -/
theorem two_time_mass (T pad C c : ℝ) :
    ∃ B u₀ : ℝ, 0 < B ∧ 0 < u₀ ∧
      ∀ (f : ℝ → Phase → ℝ), RepulsiveData T pad C c f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      (∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
        (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
          CoulombCutoff.initialMeasure (f s)) →
      ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
      0 < s-t → s-t ≤ u₀ →
      ∀ (z : Phase) (y r : ℝ), 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {z' | ‖z.1-z'.1‖ ≤ y ∧ ‖(φ s t z).1-(φ s t z').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y^3) (r^3)) (y^3*r^3/(s-t)^3)) := by
  exact two_time_mass_proof T pad C c

/-- P4: direct use of the checked generic Part A inequality. Sup bound is finite. -/
theorem pair_glz :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α]
      (μ : Measure α) [IsProbabilityMeasure μ] (N : ℕ), 1 ≤ N →
      ∀ (p : ℝ), 2 ≤ p → ∀ H : α → α → ℝ,
      Measurable (Function.uncurry H) → (∀ z z', H z z' = H z' z) →
      (∀ z, Integrable (H z) μ ∧ ∫ z', H z z' ∂μ = 0) →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ z z', |H z z'| ≤ M) →
      eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j))
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal C *
        (ENNReal.ofReal (Real.sqrt p) * CoulombCutoff.HNorm2 μ H +
          ENNReal.ofReal p * CoulombCutoff.opNormL2 μ H +
          ENNReal.ofReal (p^(3/2 : ℝ)/Real.sqrt N) * CoulombCutoff.rowNorm μ H +
          ENNReal.ofReal (p^2/N) * CoulombCutoff.supNorm H) := by
  obtain ⟨C, hC, h⟩ := CoulombCutoff.glz_undecoupled_moment.{u}
  exact ⟨C, hC, fun α _ μ _ N hN p hp H hm hs hc _ =>
    h α μ N hN p hp H hm hs (fun z => (hc z).2)⟩

/-- P5 signed case: fixed conditional fibre, no truncation of centring/variance.
    Smallness premises are for the fibre, and max restriction only the tested sample.
    Independent coordinate variables can have different laws. -/
theorem conditional_signed_test (a γ θ : ℝ) (hγ : 0 < γ) (hθ : 0 < θ) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (α : Type u) [MeasurableSpace α] (μ : Fin N → Measure α)
      [∀ j, IsProbabilityMeasure (μ j)] (X : Fin N → α → ℝ) (b : ℝ), 0 < b →
      (∀ j, Measurable (X j) ∧ Integrable (X j) (μ j) ∧
        Integrable (fun x => (X j x)^2) (μ j) ∧ (∫ x, X j x ∂(μ j)) = 0) →
      (∑ j, ∫ x, (X j x)^2 ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b^2 →
      (Measure.pi μ)
        {Z | (∀ j, |X j (Z j)| ≤ b*(N : ℝ)^(-γ)) ∧
          b*(N : ℝ)^(θ-η) ≤ |∑ j, X j (Z j)|} ≤
        ENNReal.ofReal (Real.exp (-a*(N : ℝ)^(θ+η))) := by
  exact conditional_signed_test_proof a γ θ hγ hθ ha

/-- P5 nonnegative case, same event logic. -/
theorem conditional_nonnegative_test (a γ θ : ℝ) (hγ : 0 < γ) (hθ : 0 < θ) (ha : 0 < a) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ (α : Type u) [MeasurableSpace α] (μ : Fin N → Measure α)
      [∀ j, IsProbabilityMeasure (μ j)] (X : Fin N → α → ℝ) (b : ℝ), 0 < b →
      (∀ j, Measurable (X j) ∧ Integrable (X j) (μ j) ∧ ∀ x, 0 ≤ X j x) →
      (∑ j, ∫ x, X j x ∂(μ j)) ≤ (N : ℝ)^(θ-γ)*b →
      (Measure.pi μ)
        {Z | (∀ j, X j (Z j) ≤ b*(N : ℝ)^(-γ)) ∧
          b*(N : ℝ)^(θ-η) ≤ ∑ j, X j (Z j)} ≤
        ENNReal.ofReal (Real.exp (-a*(N : ℝ)^(θ+η))) := by
  exact conditional_nonnegative_test_proof a γ θ hγ hθ ha

/-- P5: almost all fixed colourings succeed on a single configuration, from
    the product-measure test bound; this is ordinary Markov over finite uniform colours. -/
theorem bad_colour_fraction {α : Type u} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι]
    (B : ι → Set α) (hB : ∀ i, MeasurableSet (B i))
    (p ε : ℝ) (hp : 0 ≤ p) (hε : 0 < ε)
    (hprob : ∀ i, μ (B i) ≤ ENNReal.ofReal p) :
    μ {z | ε * (Fintype.card ι : ℝ) ≤
      ((Finset.univ.filter (fun i : ι => z ∈ B i)).card : ℝ)} ≤
      ENNReal.ofReal (p/ε) := by
  classical
  exact bad_colour_fraction_proof μ B hB p ε hp hε hprob

end RepulsiveChaos
