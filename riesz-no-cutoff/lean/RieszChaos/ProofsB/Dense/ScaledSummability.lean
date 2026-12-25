module

public import RieszChaos.ProofsB.Dense.SparseSubsequence
public import RieszChaos.ProofsB.Dense.LocalAffinitySelection
public import RieszChaos.ProofsB.Dense.MarginalAffinityBound

/-! # Fixed-time summability from a quadratic sparse-window information gain -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory
open scoped ENNReal Topology

/-- Rates can deteriorate as t decreases: every fixed positive time has
summable rescaled means. A finite initial segment is not assumed small. -/
theorem dense_scaled_mean_summable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : ℕ→Ω→ℝ)
    (u ell : ℕ→ℝ) (c C t : ℝ) (hc : 0<c) (hC : 0≤C) (ht : 0<t)
    (ha : ∀ j, ∀ᵐ ω ∂μ, a j ω≤1)
    (hu : ∀ j, 1≤u j)
    (hℓ : ∀ j : ℕ, ((j:ℝ)+1)^2*u j≤ell j)
    (hMean : ∀ᶠ j in atTop, (∫⁻ ω, ENNReal.ofReal (a j ω) ∂μ) ≤
      ENNReal.ofReal (C*Real.exp (-(c*t*ell j)))) :
    (∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp ((j:ℝ)*u j)*a j ω) ∂μ) ≠ ⊤ := by
  let A (j : ℕ) := ∫⁻ ω, ENNReal.ofReal (Real.exp ((j:ℝ)*u j)*a j ω) ∂μ
  have hfin (j : ℕ) : A j ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.exp ((j:ℝ)*u j))) ENNReal.ofReal_ne_top
    calc
      _ ≤ ∫⁻ _ω : Ω, ENNReal.ofReal (Real.exp ((j:ℝ)*u j)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ha j] with ω hω
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.exp_nonneg _) hω)
      _ = _ := by simp
  have hct : 0<c*t := mul_pos hc ht
  have hj (j : ℕ) (hj : 2/(c*t)≤j) : (j:ℝ)*u j - c*t*ell j ≤ -(j:ℝ) := by
    have h := (div_le_iff₀ hct).mp hj
    have hJ : 0≤(j:ℝ) := Nat.cast_nonneg _
    have h₁ : (2:ℝ)*j≤c*t*((j:ℝ)+1)^2 := by
      have he : (j:ℝ)^2≤((j:ℝ)+1)^2 := by nlinarith
      have hx := mul_le_mul_of_nonneg_right h hJ
      nlinarith only [hx,mul_le_mul_of_nonneg_left he hct.le]
    have h₂ := mul_le_mul_of_nonneg_left (hℓ j) hct.le
    have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0≤u j by linarith [hu j])
    have h₄ := mul_le_mul_of_nonneg_left (hu j) hJ
    nlinarith only [h₂,h₃,h₄]
  have htail : ∀ᶠ j in atTop, A j ≤ ENNReal.ofReal (C*(Real.exp (-1))^j) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/(c*t)),hMean] with j hJ hA
    have hfactor : (∫⁻ ω, ENNReal.ofReal (Real.exp ((j:ℝ)*u j)*a j ω) ∂μ) =
        ENNReal.ofReal (Real.exp ((j:ℝ)*u j))*(∫⁻ ω, ENNReal.ofReal (a j ω) ∂μ) := by
      simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc
      _ ≤ ENNReal.ofReal (Real.exp ((j:ℝ)*u j))*ENNReal.ofReal (C*Real.exp (-(c*t*ell j))) :=
        hfactor.le.trans (mul_le_mul' le_rfl hA)
      _ = ENNReal.ofReal (C*Real.exp ((j:ℝ)*u j - c*t*ell j)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),sub_eq_add_neg,Real.exp_add]
        congr 1
        ring
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_natCast_mul, show (j:ℝ)*(-1)=-(j:ℝ) by ring]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hj j hJ)) hC
  obtain ⟨n,hn⟩ := eventually_atTop.mp htail
  let B (j : ℕ) := if j<n then A j else 0
  let G (j : ℕ) := ENNReal.ofReal (C*(Real.exp (-1))^j)
  have hcmp (j : ℕ) : A j≤B j+G j := by
    by_cases h : j<n
    · dsimp [B]; rw [if_pos h]; exact le_self_add
    · dsimp [B]; rw [if_neg h,zero_add]; exact hn j (not_lt.mp h)
  have hB : (∑' j, B j) ≠ ⊤ := by
    rw [tsum_eq_sum (s := Finset.range n) (fun j hj => by simp [B, Finset.mem_range.not.mp hj])]
    exact ENNReal.sum_ne_top.mpr (fun j hj=>by simpa [B,Finset.mem_range.mp hj] using hfin j)
  have hG : (∑' j,G j) ≠ ⊤ := by
    have hg : Summable (fun j : ℕ=>C*(Real.exp (-1))^j) :=
      (summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C
    exact hg.tsum_ofReal_ne_top
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hB,hG⟩)
  rw [← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum hcmp

end RieszChaos
