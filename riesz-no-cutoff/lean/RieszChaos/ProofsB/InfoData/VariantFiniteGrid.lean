module
public import RieszChaos.ProofsB.InfoData.VariantFiniteEvent
public import RieszChaos.ProofsB.InfoGram.GridSelection

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

/-- A family of genuinely finite-regularity variant data. Each
realization has one initial density, shared across N, with a separate
classical K_N profile and particle flow for each N. -/
structure W1VariantFiniteLaw (M : ℕ) (T : ℝ) (α ρ : ℕ→ℝ) (χ : ℝ→ℝ) where
  Ω : Type
  mΩ : MeasurableSpace Ω
  μ : @Measure Ω mΩ
  prob : IsProbabilityMeasure μ
  datum : Ω→VariantDatumRaw
  datum_ae : ∀ᵐ ω ∂μ, IsFiniteVariantDatum M T α ρ χ (datum ω)

/-- The exact grid/summability argument for the variant ensemble.
No fixed-K assumption enters the affinity transport or probability
selection. The mean and modulus hypotheses concern the actual
variant affinity. -/
theorem w1_variant_finite_from_grid_means (M : ℕ) (P : ℝ)
    {T : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    (L : W1VariantFiniteLaw M T α ρ χ) (C : ℝ) (hC : 0≤C)
    (G : ℕ→Finset ℝ) (δ ε : ℕ→ℝ) (hε : ∀ N,0<ε N)
    (hG : ∀ N,∀ t∈fixedMidTimeInterval T,∃ s∈G N,|t-s|≤δ N)
    (hsmall : ∀ᶠ N in atTop,ε N+C*Real.sqrt (N*δ N)≤(N:ℝ)^(-(3*P/2)))
    (hmod : ∀ᵐ ω ∂L.μ,∀ᶠ N in atTop,∀ choice : FixedQChoice,
      ∀ t∈fixedMidTimeInterval T,∀ s∈G N,
        |variantDatumAffinity (L.datum ω) N choice t-variantDatumAffinity (L.datum ω) N choice s|≤
          C*Real.sqrt (N*|t-s|))
    (hMeas : letI : MeasurableSpace L.Ω := L.mΩ
      ∀ N (i : FixedQChoice×ℝ),Measurable (fun ω=>variantDatumAffinity (L.datum ω) N i.1 i.2))
    (p : ℕ→FixedQChoice×ℝ→ℝ≥0∞)
    (N₁ : ℕ) (hMean : ∀ N≥N₁,∀ i∈(Finset.univ : Finset FixedQChoice) ×ˢ G N,
      (∫⁻ ω,ENNReal.ofReal (variantDatumAffinity (L.datum ω) N i.1 i.2) ∂L.μ)≤
        ENNReal.ofReal (ε N)*p N i)
    (hSum : (∑' N,∑ i∈(Finset.univ : Finset FixedQChoice) ×ˢ G N,p N i)≠⊤) :
    ∃ (T' C' : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0<C' ∧ IsFiniteVariantDatum M T' α ρ χ x ∧ 2≤N₀ ∧
      ∀ N≥N₀,∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T' N choice (P*Real.log (N:ℝ))≤C'*(N:ℝ)^(-P) := by
  classical
  letI : MeasurableSpace L.Ω := L.mΩ
  letI : IsProbabilityMeasure L.μ := L.prob
  let A := fun N (i : FixedQChoice×ℝ) ω =>
    if N₁≤N then variantDatumAffinity (L.datum ω) N i.1 i.2 else 0
  have hA (N i) : Measurable (A N i) := by
    by_cases H : N₁≤N
    · simpa [A,H] using hMeas N i
    · simpa [A,H] using (measurable_const : Measurable (fun _ : L.Ω=>(0:ℝ)))
  have hGood := infoGram_grid_selection L.μ (fun N=>(Finset.univ : Finset FixedQChoice) ×ˢ G N)
    A ε hε p hA (by
      intro N i hi
      by_cases H : N₁≤N
      · simpa [A,H] using hMean N H i hi
      · simp [A,H]) hSum
  obtain ⟨ω,hDatum,hω,hb⟩ := (L.datum_ae.and (hGood.and hmod)).exists
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp hω
  obtain ⟨n₂,hn₂⟩ := eventually_atTop.mp hb
  obtain ⟨n₃,hn₃⟩ := eventually_atTop.mp hsmall
  apply w1_variant_finite_of_uniform_affinity
  refine ⟨T,1,L.datum ω,n₁+n₂+n₃+N₁+2,one_pos,hDatum,by omega,?_⟩
  intro N hn choice t ht
  obtain ⟨s,hs,hst⟩ := hG N t ht
  have hgrid : variantDatumAffinity (L.datum ω) N choice s≤ε N := by
    simpa [A,show N₁≤N by omega] using
      hn₁ N (by omega) (choice,s) (Finset.mem_product.mpr ⟨Finset.mem_univ _,hs⟩)
  have hmd := hn₂ N (by omega) choice t ht s hs
  have hδ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N))) hC
  have hsub := le_abs_self (variantDatumAffinity (L.datum ω) N choice t-variantDatumAffinity (L.datum ω) N choice s)
  have hh : variantDatumAffinity (L.datum ω) N choice t≤ε N+C*Real.sqrt (N*δ N) :=
    by linarith [hgrid,hmd.trans hδ,hsub]
  simpa using hh.trans (hn₃ N (by omega))

end RieszChaos.ProofsB
