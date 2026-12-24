module

public import ChaosF.Barrier.BootExit
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Section 13, B2(d): the conclusions of the bootstrap (per-label estimates). -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Classical
open scoped ENNReal Topology

/-- Outward component of a designated label, with the exterior force absorbed:
`inner e (a_i) ≥ c₀' - 32 C₁` for `i ∈ P` (and the same with `-e` for `i ∈ M`, by swapping). -/
theorem bd_inner_low {N k : ℕ} {P M : Finset (Fin N)} {x₀ e : Pos} {ℓ δ R Rh w C₁ : ℝ}
    {K : Pos → Pos} {Y Z : Config N}
    (hK : ∀ x : Pos, ‖K x‖ ≤ 2 * (‖x‖ ^ 2)⁻¹)
    (hKc : 1 < k → ∀ x : Pos, ‖x‖ ≤ 3 / 4 * ℓ → ‖K x‖ ≤ (ℓ ^ 2)⁻¹)
    (hKfar : ∀ x : Pos, ℓ ≤ ‖x‖ → K x = CoulombCutoff.coulombKernel 1 x)
    (hKo : 1 < k → ∀ x : Pos, ‖x‖ ≤ 4 * δ * ℓ → ‖K x‖ ≤ 1 / 64 * (ℓ ^ 2)⁻¹)
    (hCu : ClusterPos P M x₀ e ℓ δ R Rh Y) (hPk : P.card = k) (hMk : M.card = k) (hdisj : Disjoint P M)
    (hN1 : 1 ≤ N) (hℓ : 0 < ℓ) (hℓRh : ℓ ≤ Rh) (hR : 0 < R) (hRRh : R ≤ Rh) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (he : ‖e‖ = 1) (hC₁ : 0 ≤ C₁)
    (es : ExteriorStart ((P ∪ M)ᶜ) (N : ℝ) x₀ R Rh w C₁ Z) (hx : ∀ j ∈ (P ∪ M)ᶜ, ‖(Y j).1 - (Z j).1‖ ≤ R)
    {i : Fin N} (hi : i ∈ P) :
    1 / 128 * (2 * k / N / ℓ ^ 2) - 32 * C₁ ≤ inner ℝ e (CoulombCutoff.particleForce K Y i) := by
  have hiU : i ∈ P ∪ M := Finset.mem_union_left _ hi
  have h1 := bd_des_outward hCu hPk hMk hdisj hN1 hℓ hδ he (η := 1 / 64) (by norm_num) (by norm_num)
    hKfar hKo hi
  have h2 := bd_des_ext N k P M x₀ e ℓ δ R Rh w C₁ K Y Z hN1 hK hCu hℓ hℓRh hR hRRh hδ he hC₁ es hx i hiU
  rw [bd_des_split K P M Y hiU, inner_add_right]
  have h3 : |inner ℝ e ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1))| ≤ 32 * C₁ := by
    have := abs_real_inner_le_norm e ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1))
    rw [he, one_mul] at this
    linarith
  have h4 := neg_abs_le (inner ℝ e ((N : ℝ)⁻¹ • ∑ j ∈ (P ∪ M)ᶜ, K ((Y i).1 - (Y j).1)))
  linarith

/-- Lower bound for the outward velocity along a direction `f` of a designated label, by the FTC. -/
theorem bd_out_lower {N : ℕ} {K : Pos → Pos} {γ : ℝ → Config N}
    (hγ : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t) (i : Fin N) {f : Pos} {τ c0 C₁ M : ℝ}
    (hf : ‖f‖ = 1) (hτ : 0 ≤ τ) (hC : 32 * C₁ * τ ≤ 1) (hv0 : ‖(γ 0 i).2‖ ≤ 1)
    (hbd : ∀ u ∈ Icc 0 τ, ‖CoulombCutoff.particleForce K (γ u) i‖ ≤ M)
    (hlow : ∀ u ∈ Icc 0 τ, c0 - 32 * C₁ ≤ inner ℝ f (CoulombCutoff.particleForce K (γ u) i)) :
    c0 * τ - 2 ≤ ‖(γ τ i).2‖ := by
  set a : ℝ → Pos := fun u => CoulombCutoff.particleForce K (γ u) i with ha
  have hmeasA : Measurable a := bd_meas_of_deriv (fun u => (γ u i).2) a
    (fun s => (bd_label_deriv hγ i s).2)
  have hg : Measurable fun u => inner ℝ f (a u) := Measurable.inner measurable_const hmeasA
  have hint : IntervalIntegrable (fun u => inner ℝ f (a u)) volume 0 τ := by
    apply bd_intervalIntegrable_of_bound hτ hg (M := M)
    intro s hs
    have h1 := abs_real_inner_le_norm f (a s)
    rw [hf, one_mul] at h1
    exact h1.trans (hbd s hs)
  have hderiv : ∀ x ∈ uIcc 0 τ, HasDerivAt (fun t => inner ℝ f ((γ t i).2)) (inner ℝ f (a x)) x := by
    intro x _
    have h := (hasDerivAt_const x f).inner ℝ (bd_label_deriv hγ i x).2
    simpa [ha] using h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlo : ∫ u in (0 : ℝ)..τ, (c0 - 32 * C₁) ≤ ∫ u in (0 : ℝ)..τ, inner ℝ f (a u) :=
    intervalIntegral.integral_mono_on hτ intervalIntegrable_const hint (fun u hu => hlow u hu)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo
  rw [hFTC] at hlo
  have h0 : -1 ≤ inner ℝ f ((γ 0 i).2) := by
    have := abs_real_inner_le_norm f ((γ 0 i).2)
    rw [hf, one_mul] at this
    linarith [neg_abs_le (inner ℝ f ((γ 0 i).2))]
  have hτn : inner ℝ f ((γ τ i).2) ≤ ‖(γ τ i).2‖ := by
    have := real_inner_le_norm f ((γ τ i).2)
    rwa [hf, one_mul] at this
  nlinarith

end ChaosF.BarrierProofs
