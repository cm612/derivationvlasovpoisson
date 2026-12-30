module

public import RieszChaos.Information.FixedDefs

/-! # Select one datum on every sufficiently large affinity grid -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped ENNReal

/-- A Markov bound for each tested time, summed before selecting the datum.
The summable budget may depend on the grid and on the particle count. -/
theorem infoGram_grid_selection {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : ℕ → Finset ι) (A : ℕ → ι → Ω → ℝ)
    (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) (p : ℕ → ι → ℝ≥0∞)
    (hA : ∀ N i, Measurable (A N i))
    (hmean : ∀ N, ∀ i ∈ G N,
      (∫⁻ ω, ENNReal.ofReal (A N i ω) ∂μ) ≤ ENNReal.ofReal (ε N) * p N i)
    (hsum : (∑' N, ∑ i ∈ G N, p N i) ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ∀ i ∈ G N, A N i ω ≤ ε N := by
  let E (N : ℕ) (i : ι) : Set Ω := {ω | ε N < A N i ω}
  let B (N : ℕ) : Set Ω := ⋃ i ∈ G N, E N i
  have hE (N) (i) (hi : i ∈ G N) : μ (E N i) ≤ p N i := by
    have he : ENNReal.ofReal (ε N) ≠ 0 := (ENNReal.ofReal_ne_zero_iff).2 (hε N)
    have hfin : ENNReal.ofReal (ε N) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmk := MeasureTheory.mul_meas_ge_le_lintegral
      (μ:=μ) (f:=fun ω => ENNReal.ofReal (A N i ω))
      (ENNReal.measurable_ofReal.comp (hA N i)) (ENNReal.ofReal (ε N))
    have hsub : E N i ⊆ {ω | ENNReal.ofReal (ε N) ≤ ENNReal.ofReal (A N i ω)} :=
      fun _ hw => ENNReal.ofReal_le_ofReal (le_of_lt hw)
    apply (ENNReal.mul_le_mul_iff_right he hfin).mp
    calc
      ENNReal.ofReal (ε N) * μ (E N i) ≤ ENNReal.ofReal (ε N) *
          μ {ω | ENNReal.ofReal (ε N) ≤ ENNReal.ofReal (A N i ω)} := by
        gcongr
      _ ≤ _ := hmk.trans (hmean N i hi)
  have hB (N) : μ (B N) ≤ ∑ i ∈ G N, p N i :=
    (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum (hE N))
  have hs : (∑' N, μ (B N)) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum (ENNReal.tsum_le_tsum hB)
  filter_upwards [ae_eventually_notMem (μ:=μ) hs] with ω hω
  filter_upwards [hω] with N hN i hi
  exact le_of_not_gt (fun he => hN (mem_iUnion₂.mpr ⟨i,hi,he⟩))

end RieszChaos
