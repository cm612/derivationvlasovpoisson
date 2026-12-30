module

public import RieszChaos.ProofsB.ZeroSub.ZskLift

/-! # Absorbing endpoint weights into the common Lebesgue kernel -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- A positive power of the paired density controls the lifted kernel. At a
zero of the limiting density this bound gives uniform convergence directly. -/
theorem zsk_weighted_scalar_limit {I : Set ℝ} {a : ℕ → ℝ} {a₀ β C : ℝ}
    {K : ℕ → ℝ → ℝ} {K₀ : ℝ → ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : 0 ≤ a₀) (hβ : 0 < β)
    (hK : ∀ n t, t ∈ I → ‖Real.sqrt (a n) * K n t‖ ≤ C * (a n) ^ β)
    (hconv : 0 < a₀ → TendstoUniformlyOn K K₀ atTop I) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ I,
      ‖Real.sqrt (a n) * K n t - Real.sqrt a₀ * K₀ t‖ < ε := by
  intro ε hε
  by_cases hzero : a₀ = 0
  · have hlim : Tendsto (fun n => C * (a n) ^ β) atTop (𝓝 0) := by
      have h := ((Real.continuous_rpow_const hβ.le).tendsto a₀).comp ha
      simpa [Function.comp_def, hzero, Real.zero_rpow hβ.ne'] using h.const_mul C
    filter_upwards [hlim.eventually_lt_const hε] with n hn t ht
    simpa [hzero] using (hK n t ht).trans_lt hn
  have hpos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm hzero)
  have hs : Tendsto (fun n => Real.sqrt (a n)) atTop (𝓝 (Real.sqrt a₀)) :=
    (Real.continuous_sqrt.tendsto a₀).comp ha
  have hc := Metric.tendstoUniformlyOn_iff.mp (hconv hpos)
  have hklim (t : ℝ) (ht : t ∈ I) : Tendsto (fun n => K n t) atTop (𝓝 (K₀ t)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hc δ hδ] with n hn
    exact (dist_comm _ _).trans_lt (hn t ht)
  let B := C * a₀ ^ β
  have hK₀ (t : ℝ) (ht : t ∈ I) : ‖Real.sqrt a₀ * K₀ t‖ ≤ B := by
    apply le_of_tendsto_of_tendsto' (hs.mul (hklim t ht)).norm
      ((((Real.continuous_rpow_const hβ.le).tendsto a₀).comp ha).const_mul C)
    exact fun n => hK n t ht
  let M := |B| / Real.sqrt a₀
  have hM : 0 ≤ M := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hKu (t : ℝ) (ht : t ∈ I) : ‖K₀ t‖ ≤ M := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hpos)).2
    have h := (hK₀ t ht).trans (le_abs_self B)
    simpa only [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg a₀), mul_comm] using h
  let S := Real.sqrt a₀ + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hsm : ∀ᶠ n in atTop, Real.sqrt (a n) < S :=
    hs.eventually_lt_const (by dsimp [S]; linarith)
  have hdiff : ∀ᶠ n in atTop, ‖Real.sqrt (a n) - Real.sqrt a₀‖ < ε / (2 * (M + 1)) := by
    have hd : Tendsto (fun n => ‖Real.sqrt (a n) - Real.sqrt a₀‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hs.sub_const (Real.sqrt a₀)).norm
    exact hd.eventually_lt_const (by positivity)
  filter_upwards [hsm, hdiff, hc (ε / (2 * S)) (by positivity)] with n hn hdn hcn t ht
  have h1 : ‖Real.sqrt (a n) * (K n t - K₀ t)‖ < ε / 2 := by
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have habs : ‖K n t - K₀ t‖ < ε / (2 * S) := by
      simpa only [dist_comm (K₀ t), dist_eq_norm] using hcn t ht
    calc
      _ ≤ S * ‖K n t - K₀ t‖ :=
        mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)
      _ < S * (ε / (2 * S)) := mul_lt_mul_of_pos_left habs hS
      _ = ε / 2 := by field_simp
  have h2 : ‖(Real.sqrt (a n) - Real.sqrt a₀) * K₀ t‖ < ε / 2 := by
    rw [norm_mul]
    have hMp : 0 < M + 1 := by linarith
    calc
      _ ≤ ‖Real.sqrt (a n) - Real.sqrt a₀‖ * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hKu t ht]) (norm_nonneg _)
      _ < (ε / (2 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right hdn hMp
      _ = ε / 2 := by field_simp
  calc
    _ = ‖Real.sqrt (a n) * (K n t - K₀ t) + (Real.sqrt (a n) - Real.sqrt a₀) * K₀ t‖ := by
      congr 1
      ring
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

theorem zsk_absorb_endpoint_weights {u v lam C k : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : ‖k‖ ≤ C * u ^ (-(2 * lam)) * v ^ (-(2 * lam))) :
    ‖Real.sqrt (u * v) * k‖ ≤ C * (u * v) ^ (1 / 2 - 2 * lam) := by
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (u * v) * (C * u ^ (-(2 * lam)) * v ^ (-(2 * lam))) :=
      mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add (mul_pos hu hv)]
      simp only [Real.mul_rpow hu.le hv.le]
      ring

#print axioms zsk_weighted_scalar_limit
#print axioms zsk_absorb_endpoint_weights

end RieszChaos.ProofsB
