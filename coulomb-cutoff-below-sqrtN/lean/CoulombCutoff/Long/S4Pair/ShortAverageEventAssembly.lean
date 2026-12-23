module

public import CoulombCutoff.Long.S4Pair.ShortAverageClosure
public import CoulombCutoff.Long.S4Pair.ShortAverageSpacetimeBudget
public import CoulombCutoff.Long.S4Pair.ShortAverageTestUnion

/-! The two kinds of exceptions in the stopped remainder estimate are
different: exceptional initial configurations and exceptional times on
each remaining trajectory. The latter are charged inside the integral. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

theorem shortAvg_stopped_shell_event
    {Ω ι κ jdx : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) (T : ℝ) (Stop : Ω → ℝ → Prop) (cost : Ω → ℝ → ℝ)
    (F : Set Ω) (E : Set (ℝ × Ω)) {δ Q : ℝ≥0∞}
    (hcert : ∀ᵐ Z ∂μ, Z ∉ F → ∀ ts ∈ Icc (0 : ℝ) T, Stop Z ts →
      ∃ (M : ℝ) (A : ℝ≥0∞) (blocks : Finset jdx) (shells : Finset κ)
        (a b : jdx → ℝ) (H : jdx → Finset ι)
        (major : jdx → κ → ι × ι → ℝ → ℝ≥0∞) (B : jdx → κ → ℝ≥0∞),
      let E' := {t | t ∈ Icc (0 : ℝ) ts ∧ (t, Z) ∈ E}
      MeasurableSet E' ∧
      (∀ j ∈ blocks, ∀ k ∈ shells, ∀ p ∈ H j ×ˢ H j, Measurable (major j k p)) ∧
      (∀ j ∈ blocks, ∀ k ∈ shells, ∀ p ∈ H j ×ˢ H j,
        (∫⁻ t in Icc (a j) (b j), major j k p t) ≤ B j k) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts), t ∉ E' →
        ∃ j ∈ blocks, t ∈ Icc (a j) (b j) ∧ ENNReal.ofReal (cost Z t) ≤ A +
          ∑ k ∈ shells, ∑ p ∈ H j ×ˢ H j, major j k p t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), cost Z t ≤ M) ∧
      A * ENNReal.ofReal T + ENNReal.ofReal M * δ +
        ∑ j ∈ blocks, (↑(H j).card : ℝ≥0∞)^2 * ∑ k ∈ shells, B j k ≤ Q) :
    μ {Z | ∃ ts ∈ Icc (0 : ℝ) T, Stop Z ts ∧
        Q < ∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (cost Z t)} ≤
      μ F + μ (shortAvgTimeBudgetBad T Stop E δ) := by
  let G := shortAvgTimeBudgetBad T Stop E δ
  let P := fun Z => Z ∉ F → ∀ ts ∈ Icc (0 : ℝ) T, Stop Z ts →
    (∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (cost Z t)) ≤ Q ∨ Z ∈ G
  have hP : ∀ᵐ Z ∂μ, P Z := by
    filter_upwards [hcert] with Z hZ hF ts ht hStop
    by_cases hG : Z ∈ G
    · exact Or.inr hG
    have hδ : volume {t | t ∈ Icc (0 : ℝ) ts ∧ (t, Z) ∈ E} ≤ δ := by
      apply le_of_not_gt
      intro hlarge
      exact hG ⟨ts, ht, hStop, hlarge⟩
    obtain ⟨M, A, blocks, shells, a, b, H, major, B, hmeas, hm, hb, hg, hp, hQ⟩ :=
      hZ hF ts ht hStop
    exact Or.inl ((shortAvg_spacetime_shell_budget ht.2 hmeas blocks shells
      a b H major B (cost Z) hm hb hg hp hδ).trans hQ)
  have hn : μ {Z | ¬ P Z} = 0 := ae_iff.1 hP
  let R := {Z | ∃ ts ∈ Icc (0 : ℝ) T, Stop Z ts ∧
    Q < ∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (cost Z t)}
  have hsub : R ⊆ (F ∪ G) ∪ {Z | ¬ P Z} := by
    intro Z hZ
    obtain ⟨ts, ht, hStop, hbig⟩ := hZ
    by_cases hPZ : P Z
    · by_cases hF : Z ∈ F
      · exact Or.inl (Or.inl hF)
      · rcases hPZ hF ts ht hStop with hQ | hG
        · exact (not_lt_of_ge hQ hbig).elim
        · exact Or.inl (Or.inr hG)
    · exact Or.inr hPZ
  calc
    μ R ≤ μ ((F ∪ G) ∪ {Z | ¬ P Z}) := measure_mono hsub
    _ ≤ μ (F ∪ G) + μ {Z | ¬ P Z} := measure_union_le _ _
    _ ≤ μ F + μ G := by rw [hn, add_zero]; exact measure_union_le _ _

/-- The stopped likelihood and trajectory conditions used by rev3. -/
def shortAvgStop {ω T β c C₀ κ Cb cc c₁ σ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} {N : ℕ}
    (q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N)
    (B Cs : ℝ) (Z₀ : Config N) (ts : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) ts,
    logRatio q.Φ (referenceDensity ϕ Cg W fin q.φ N) fin t Z₀ ≤ B * pLong β κ N ∧
    ∀ i, phaseDist (q.Φ t Z₀ i) (q.φ t 0 (Z₀ i)) ≤ Cs * etaScale β N

/-- The actual remainder along the shifted particle trajectory. -/
noncomputable def shortAvgCost {ω T β c C₀ κ Cb cc c₁ σ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} {N : ℕ}
    (q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N)
    (Z₀ : Config N) (t : ℝ) : ℝ :=
  let e : PairEnv := ⟨ω, β, κ, χ, q.f, referenceDensity ϕ Cg W fin q.φ N, q.φ, q.Kε, q.ob⟩
  e.Rlong Cb N t (q.tl t (q.Φ t Z₀))
    (fun i => e.eVelPath (fun s => q.tl s (q.Φ s Z₀)) t i) (q.good t (q.tl t (q.Φ t Z₀)))

theorem shortAvgBadEvent_eq_stopped_integral
    {ω T β c C₀ κ Cb cc c₁ σ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} {N : ℕ}
    (q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N) (B Cs a C : ℝ) :
    shortAvgBadEvent q B Cs a C =
      {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T, shortAvgStop q B Cs Z₀ ts ∧
        ENNReal.ofReal (C * lScale N ^ (-a) * pLong β κ N) <
          ∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (shortAvgCost q Z₀ t)} := rfl

end CoulombCutoff
