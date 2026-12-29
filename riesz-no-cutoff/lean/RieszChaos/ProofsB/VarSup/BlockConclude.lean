module

public import RieszChaos.ProofsB.VarSup.BlockTransfer

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped Topology

/-- An eventual bounded-observable estimate with a diverging block count
forces the expectation gaps to vanish under contiguity. -/
theorem varSup_block_conclude (P Q : (n : ℕ) → Measure (Config n))
    [∀ n, IsProbabilityMeasure (P n)] [∀ n, IsProbabilityMeasure (Q n)]
    (hcont : ∀ A : (n : ℕ) → Set (Config n), (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => (Q n).real (A n)) atTop (𝓝 0) →
      Tendsto (fun n => (P n).real (A n)) atTop (𝓝 0))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (d : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∃ g : Config n → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∫ x, (g x)^2 ∂Q n) ≤ (m n : ℝ)⁻¹ ∧ |∫ x, g x ∂P n| = d n) :
    Tendsto d atTop (𝓝 0) := by
  classical
  let Good (n : ℕ) (g : Config n → ℝ) := Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
    (∫ x, (g x)^2 ∂Q n) ≤ (m n : ℝ)⁻¹ ∧ |∫ x, g x ∂P n| = d n
  let g (n : ℕ) : Config n → ℝ := if hn : ∃ u, Good n u then hn.choose else fun _ => 0
  have hgood (n : ℕ) (hn : ∃ u, Good n u) : Good n (g n) := by
    simpa only [g, dite_eq_left hn] using hn.choose_spec
  have hbounds (n : ℕ) : Measurable (g n) ∧ (∀ x, |g n x| ≤ 1) ∧
      (∫ x, (g n x)^2 ∂Q n) ≤ (m n : ℝ)⁻¹ := by
    by_cases hn : ∃ u, Good n u
    · obtain ⟨hgm, hgb, hgvar, _⟩ := hgood n hn
      exact ⟨hgm, hgb, hgvar⟩
    · simp only [g, dite_eq_right hn, abs_zero, zero_pow (by decide : 2 ≠ 0), integral_zero]
      exact ⟨measurable_const, fun _ => zero_le_one, by positivity⟩
  have hrate : Tendsto (fun n => (m n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hm)
  have hlim : Tendsto (fun n => ∫ x, (g n x)^2 ∂Q n) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg (g n x))
      (fun n => (hbounds n).2.2) hrate
  have hmean := varSup_block_transfer P Q hcont g (fun n => (hbounds n).1)
    (fun n => (hbounds n).2.1) hlim
  have habs : Tendsto (fun n => |∫ x, g n x ∂P n|) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hmean ε hε] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_abs] using hn
  apply habs.congr'
  filter_upwards [h] with n hn
  exact (hgood n hn).2.2.2

end RieszChaos.ProofsB
