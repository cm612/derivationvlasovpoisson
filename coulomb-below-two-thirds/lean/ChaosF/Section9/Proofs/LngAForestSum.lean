module

public import ChaosF.Section9.Proofs.LngAForestTypes
public import ChaosF.Section9.LongDefs

/-! # Probability of the union of forest events (L10994–11013)

The catalogue and the set of auxiliary velocities are each single lists.
Use the cardinality and factorial estimates of Section 3.
-/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open S3

lemma lngA_fbad {α : Type} (μ₁ : Measure Phase) [IsProbabilityMeasure μ₁]
    (Γ : Finset α) (V : Finset Pos) (ok : Finset α → Prop)
    (E : Finset α → ∀ s : ℕ, Set (Pos × (Fin (s + 1) → Phase)))
    (hE : ∀ σ s, MeasurableSet (E σ s))
    (N m m₀ : ℕ) (k γ c F : ℝ) (hN : 2 ≤ N) (hk : 0 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) (hc : 0 < c) (hLc : 2 * ((m₀ : ℝ) + 1) ≤ c * logScale N)
    (hF : 0 ≤ F) (hFk : F * Real.log (fo2_c N m) ≤ k)
    (hΓ : Γ.card ≤ (2*N)^(14*m+35)) (hV : V.card ≤ (2*N)^(14*m+35))
    (hpair : ∀ σ ⊆ Γ, ok σ →
      ∃ b : ℕ → ℝ≥0∞,
        (∀ s < m₀, ∀ v : Pos, Measure.pi (fun _ : Fin (s + 1) => μ₁)
          {y | (v, y) ∈ E σ s} ≤ b s) ∧
        ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ ENNReal.ofReal (sc (-c) N)) :
    Measure.pi (fun _ : Fin N => μ₁)
        (⋃ ty ∈ lngA_ftypes Γ V m₀ k γ F ok, {Z | lngA_fev (N := N) m₀ (E ty.1) ty.2.1 ty.2.2.1 ty.2.2.2 Z}) ≤
      ENNReal.ofReal (Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) *
        Real.exp (γ * k * logScale N + 2 * (γ * k) +
          k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
  have hM : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  have hγk : 0 ≤ γ * k := mul_nonneg hγ0 hk
  have hLpos : 0 ≤ logScale N := by
    rw [fo_logScale]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.log_nonneg (by linarith)
  have hBnd_le : ∀ n : ℕ, (k / 4 ≤ (n : ℝ) * m₀) →
      (γ * k * logScale N + 2 * (γ * k) + n * (((m₀ : ℝ) + 1) - c * logScale N / 2)) ≤
      (γ * k * logScale N + 2 * (γ * k) +
        k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2)) := by
    intro n hn
    have hnM : k / (4 * ((m₀ : ℝ) + 1)) ≤ n := by
      rw [div_le_iff₀ (by positivity)]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (n : ℝ) * m₀ ≤ n * ((m₀ : ℝ) + 1) := by nlinarith
      nlinarith
    have hneg : ((m₀ : ℝ) + 1) - c * logScale N / 2 ≤ 0 := by linarith
    have := mul_le_mul_of_nonpos_right hnM hneg
    linarith
  have hterm : ∀ ty ∈ lngA_ftypes Γ V m₀ k γ F ok,
      Measure.pi (fun _ : Fin N => μ₁) {Z | lngA_fev (N := N) m₀ (E ty.1) ty.2.1 ty.2.2.1 ty.2.2.2 Z} ≤
        ENNReal.ofReal (Real.exp (γ * k * logScale N + 2 * (γ * k) +
          k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
    intro ty hty
    obtain ⟨hprod, hcond⟩ := Finset.mem_filter.1 hty
    obtain ⟨hfam, hWr⟩ := Finset.mem_product.1 hprod
    obtain ⟨hW, hrn⟩ := Finset.mem_product.1 hWr
    obtain ⟨hr, -⟩ := Finset.mem_product.1 hrn
    have hWcard : ((ty.2.1).card : ℝ) ≤ γ * k := (Finset.mem_filter.1 hW).2
    have hrle : ((ty.2.2.1 : ℕ) : ℝ) ≤ γ * k := by
      have h1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have h2 : (ty.2.2.1 : ℝ) ≤ ⌊γ * k⌋₊ := by exact_mod_cast h1
      exact h2.trans (Nat.floor_le hγk)
    have hkn : k / 4 ≤ (ty.2.2.2 : ℝ) * m₀ := by
      have : k / 4 ≤ k / 2 - γ * k := by nlinarith
      linarith [hcond.1]
    obtain ⟨b, hb, hQ⟩ := hpair ty.1 (mem_powerset.mp (mem_filter.mp hfam).1) hcond.2
    have hTy := lngA_fev_bound μ₁ N m₀ (E ty.1) (hE ty.1) ty.2.1 ty.2.2.1 ty.2.2.2 hN c (γ * k) hc hγk
      hWcard hrle b hb hQ
    exact hTy.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hBnd_le _ hkn)))
  have hcard := lngA_ftypes_card Γ V N m m₀ hN k γ F hk hγ0 (by linarith) hF hFk hΓ hV ok
  calc Measure.pi (fun _ : Fin N => μ₁)
        (⋃ ty ∈ lngA_ftypes Γ V m₀ k γ F ok, {Z | lngA_fev (N := N) m₀ (E ty.1) ty.2.1 ty.2.2.1 ty.2.2.2 Z})
      ≤ ∑ ty ∈ lngA_ftypes Γ V m₀ k γ F ok, Measure.pi (fun _ : Fin N => μ₁)
          {Z | lngA_fev (N := N) m₀ (E ty.1) ty.2.1 ty.2.2.1 ty.2.2.2 Z} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _ty ∈ lngA_ftypes Γ V m₀ k γ F ok, ENNReal.ofReal (Real.exp (γ * k * logScale N +
          2 * (γ * k) + k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) :=
        Finset.sum_le_sum hterm
    _ = ((lngA_ftypes Γ V m₀ k γ F ok).card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (γ * k * logScale N +
          2 * (γ * k) + k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (((lngA_ftypes Γ V m₀ k γ F ok).card : ℝ) * Real.exp (γ * k * logScale N +
          2 * (γ * k) + k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp k * Real.exp (γ * k * Real.log (fo2_c N m)) * Real.exp (2 * k) *
          Real.exp (γ * k * logScale N + 2 * (γ * k) +
            k / (4 * ((m₀ : ℝ) + 1)) * (((m₀ : ℝ) + 1) - c * logScale N / 2))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)

end ChaosF.Proofs
