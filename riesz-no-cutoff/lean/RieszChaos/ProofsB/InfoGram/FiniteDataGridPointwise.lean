module

public import RieszChaos.ProofsB.InfoGram.FiniteDataGrid
public import RieszChaos.ProofsB.InfoData.AffinityModulus

public import RieszChaos.ProofsB.InfoGram.FixedFinite
public import RieszChaos.ProofsB.InfoGram.GridSelection
public import RieszChaos.ProofsB.InfoGram.AffinityGrid

/-! # Finite fixed-data selection using time grids and averaged affinity -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped ENNReal

theorem infoGram_finite_law_of_grid_averages_pointwise
    (M : ℕ) (hM : 1≤M) (P : ℝ) {T : ℝ} (L : InfoGramFiniteDataLaw M T)
    (G : ℕ → Finset ℝ) (δ ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N)
    (hGi : ∀ N,∀ s∈G N,s∈fixedMidTimeInterval T)
    (hG : ∀ N, ∀ t ∈ fixedMidTimeInterval T, ∃ s ∈ G N, |t-s| ≤ δ N)
    (hsmall : ∀ C : ℝ,0≤C→∀ᶠ N in atTop, ε N + C * Real.sqrt (N * δ N) ≤ (N : ℝ)^(-(3*P/2)))
    (hMeas : letI : MeasurableSpace L.Ω := L.mΩ
      ∀ N (i : FixedQChoice × ℝ), i.2 ∈ G N → Measurable (fun ω =>
        fixedAffinity N i.1 (L.flows ω N) (L.profile ω) i.2))
    (p : ℕ → FixedQChoice × ℝ → ℝ≥0∞)
    (N₁ : ℕ) (hMean : ∀ N ≥ N₁, ∀ i ∈ (Finset.univ : Finset FixedQChoice) ×ˢ G N,
      (∫⁻ ω, ENNReal.ofReal (fixedAffinity N i.1 (L.flows ω N) (L.profile ω) i.2) ∂L.μ) ≤
        ENNReal.ofReal (ε N) * p N i)
    (hSum : (∑' N, ∑ i ∈ (Finset.univ : Finset FixedQChoice) ×ˢ G N, p N i) ≠ ⊤) :
    ∃ (T' C' : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0 < C' ∧ IsFiniteFixedDatum M T' x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedEventSupProbability T' N choice (fixedDatumFlows x N)
          (fixedDatumProfile x) (P * Real.log (N : ℝ)) ≤ C' * (N : ℝ)^(-P) := by
  classical
  letI : MeasurableSpace L.Ω := L.mΩ
  letI : IsProbabilityMeasure L.μ := L.prob
  let A := fun N (i : FixedQChoice × ℝ) ω =>
    if N₁ ≤ N ∧ i.2∈G N then fixedAffinity N i.1 (L.flows ω N) (L.profile ω) i.2 else 0
  have hA (N i) : Measurable (A N i) := by
    by_cases H : N₁ ≤ N ∧ i.2∈G N
    · simpa [A,H] using hMeas N i H.2
    · simpa [A,H] using (measurable_const : Measurable (fun _ : L.Ω => (0:ℝ)))
  have hGood := infoGram_grid_selection L.μ
    (fun N => (Finset.univ : Finset FixedQChoice) ×ˢ G N) A ε hε p hA (by
      intro N i hi
      by_cases H : N₁ ≤ N ∧ i.2∈G N
      · simpa [A,H] using hMean N H.1 i hi
      · simp [A,H]) hSum
  obtain ⟨ω,hDatum,hω⟩ := (L.datum_ae.and hGood).exists
  obtain ⟨C₀,hC₀,HC₀⟩ := RieszChaos.ProofsB.w1_theorem_fixed_affinity_modulus (L.datum ω) (hDatum.of_le hM) .pure
  obtain ⟨C₁,hC₁,HC₁⟩ := RieszChaos.ProofsB.w1_theorem_fixed_affinity_modulus (L.datum ω) (hDatum.of_le hM) .mixture
  let C := max C₀ C₁
  have hC : 0≤C := hC₀.trans (le_max_left _ _)
  have hn₂ (N : ℕ) (hN : 1≤N) (choice : FixedQChoice) (t : ℝ) (ht : t∈fixedMidTimeInterval T)
      (s : ℝ) (hs : s∈G N) :
      |fixedAffinity N choice (L.flows ω N) (L.profile ω) t-
        fixedAffinity N choice (L.flows ω N) (L.profile ω) s| ≤ C*Real.sqrt (N*|t-s|) := by
    have ht' := fixedMidTimeInterval_subset_timeInterval hDatum.hT.le ht
    have hs' := fixedMidTimeInterval_subset_timeInterval hDatum.hT.le (hGi N s hs)
    cases choice with
    | pure => exact (HC₀ N hN t s ht' hs').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    | mixture => exact (HC₁ N hN t s ht' hs').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp hω
  obtain ⟨n₃,hn₃⟩ := eventually_atTop.mp (hsmall C hC)
  apply infoGram_fixed_finite_of_uniform_affinity M P
  refine ⟨T,1,(L.datum ω),n₁+n₃+N₁+2,one_pos,hDatum,by omega,?_⟩
  intro N hn choice t ht
  have hgrid (s) (hs : s ∈ G N) :
      fixedAffinity N choice (L.flows ω N) (L.profile ω) s ≤ ε N :=
    by simpa [A,show N₁ ≤ N by omega,hs] using
      hn₁ N (by omega) (choice,s) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hs⟩)
  change fixedAffinity N choice (L.flows ω N) (L.profile ω) t ≤ 1 * (N : ℝ)^(-(3*P/2))
  simpa only [one_mul] using
    (infoGram_affinity_of_grid N choice (L.flows ω N) (L.profile ω) (G N) (δ N) (ε N) C hC
      (hG N) hgrid (hn₂ N (by omega) choice) t ht).trans (hn₃ N (by omega))

end RieszChaos
