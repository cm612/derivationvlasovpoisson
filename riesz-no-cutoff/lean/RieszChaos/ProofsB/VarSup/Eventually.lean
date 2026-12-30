module

public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory
open scoped ENNReal

/-- An eventual inverse-square bound suffices after discarding the finitely many initial sets. -/
theorem varSup_eventually {Ω ι : Type} [MeasurableSpace Ω] [Finite ι]
    (μ : Measure Ω) (B : ι → ℕ → Set Ω)
    (h : ∀ i, ∀ᶠ N : ℕ in atTop, μ (B i N) ≤ ENNReal.ofReal (((N:ℝ)^2)⁻¹)) :
    ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ∀ i, ω ∉ B i N := by
  classical
  let p (N : ℕ) : ℝ := ((N:ℝ)^2)⁻¹
  have hsum : Summable p := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  have hfin : (∑' N, ENNReal.ofReal (p N)) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (f := p) (fun N => inv_nonneg.mpr (sq_nonneg (N:ℝ))) hsum]
    exact ENNReal.ofReal_lt_top
  have hei (i : ι) : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ω ∉ B i N := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (h i)
    let A (N : ℕ) := if n ≤ N then B i N else ∅
    have hA (N : ℕ) : μ (A N) ≤ ENNReal.ofReal (p N) := by
      by_cases hN : n ≤ N
      · simpa only [A, ite_eq_left hN] using hn N hN
      · simp [A, hN]
    have ha := ae_eventually_notMem (μ := μ) ((lt_of_le_of_lt (tsum_le_tsum hA) hfin).ne)
    filter_upwards [ha] with ω hω
    exact ((eventually_ge_atTop n).and hω).mono fun N ⟨hN,hmem⟩ => by
      simpa only [A, ite_eq_left hN] using hmem
  exact (ae_all_iff.mpr hei).mono (fun _ hω => eventually_all.mpr hω)

end RieszChaos.ProofsB
