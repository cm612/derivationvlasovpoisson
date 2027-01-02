module

public import VPFPChaos.Tracking.H3.Close.FiniteDensity

/-!
# Density representation of the stopped weighted marginal

The density bound `trkH3Fin_density_bound` is strengthened here into the exact
Radon--Nikodym representation
`trkH3_hk = volume.withDensity (fun z => ofReal (trkH3_hdens ... z))`, which is
the form consumed by the flux-representation construction
`trkH3_m6_fluxRep_of_density`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.H3

/-- Radon--Nikodym representation of `trkH3_hk` under the density-bound
hypotheses of `trkH3Fin_density_bound`. -/
theorem trkH3Fin_hk_density_rep
    {T C0 m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ)
    {M0 : ℝ} {b : ℝ} {L0 : ℝ} (hL0pos : 0 < L0)
    {N : ℕ} {ν : ℝ} (hN : 2 ≤ N) (hrange : InRange L0 ν N)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {C₀' : ℝ}
    (hD : trkP3_RefData T C0 m κ ν C₀' N fIn W E γ)
    {n : ℕ} (hnlo : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ))
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH3_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    (hB : trkH3_Backward ν t E u Gfun) (mfun : ℝ → ℝ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t)
    {l : ℕ} (hl : l ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (trkH3_a N) ^ 2 ∨ α = -((trkH3_a N) ^ 2)) :
    trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s =
      (volume : Measure (Fin l → Phase)).withDensity
        (fun z => ENNReal.ofReal
          (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)) := by
  obtain ⟨D, hDne, hle, hfin, _, _⟩ :=
    trkH3Fin_density_bound (M0 := M0) (L0 := L0) hT hm hκ hφ hL0pos hN hrange
      hD hnlo hZ ht hB mfun hs hl hα
  set μ : Measure (Fin l → Phase) :=
    trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s with hμdef
  set ν0 : Measure (Fin l → Phase) := (volume : Measure (Fin l → Phase)) with hν0def
  have hac : μ ≪ ν0 := Measure.absolutelyContinuous_of_le_smul hle
  have : IsFiniteMeasure μ := ⟨hfin⟩
  have hrepr : ν0.withDensity (μ.rnDeriv ν0) = μ :=
    Measure.withDensity_rnDeriv_eq μ ν0 hac
  have hrn_ne : ∫⁻ z, μ.rnDeriv ν0 z ∂ν0 ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt hfin) (Measure.lintegral_rnDeriv_le)
  have hae_lt : ∀ᵐ z ∂ν0, μ.rnDeriv ν0 z < ⊤ :=
    ae_lt_top (Measure.measurable_rnDeriv μ ν0) hrn_ne
  have hae_eq : (fun z => ENNReal.ofReal
        (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z))
      =ᵐ[ν0] μ.rnDeriv ν0 := by
    filter_upwards [hae_lt] with z hz
    rw [hν0def] at hz ⊢
    simp [trkH3_hdens, μ, ENNReal.ofReal_toReal hz.ne]
  change μ = (volume : Measure (Fin l → Phase)).withDensity
    (fun z => ENNReal.ofReal
      (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z))
  rw [← hν0def, ← hrepr]
  exact (withDensity_congr_ae hae_eq).symm

end VPFPChaos.Tracking.H3Close
