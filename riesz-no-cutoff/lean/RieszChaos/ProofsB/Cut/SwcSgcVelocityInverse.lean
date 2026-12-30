module

public import RieszChaos.ProofsB.Cut.SwcSgcVelocityNear
public import RieszChaos.ProofsB.Cut.SwcSgcVelocityFar

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

set_option maxHeartbeats 600000 in
/-- On a fixed-position section of the actual one-row good event, the
predicted position has an offset-scaled velocity inverse. -/
theorem cut_swc_sgc_velocity_inverse {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hf : SgcPath α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2-α) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
    ∀ (i j : Fin N) (Z W : Config N), i ≠ j →
    PredictionGoodRow 1 α T f χ row flow s N Z →
    PredictionGoodRow 1 α T f χ row flow s N W →
    (∀ k ∈ predictionIndexSet i j, Z k = W k) → position (Z j) = position (W j) →
    ∀ u ∈ Ioc 0 (signH row N),
    let X := fun A => position (predictedPath α χ row flow.Φ n s N i j j u A)
    ‖velocity (Z j) - velocity (W j)‖ ≤ (4/u) * ‖X Z - X W‖ := by
  filter_upwards [cut_swc_sgc_velocity_near flow hα hf hχ hrow hd,
    cut_swc_sgc_velocity_good_displacement flow hα hf hχ row hrow hd,
    cut_swc_sgc_independent_velocity flow hf row hrow, cut_chart_radius row hrow 1,
    eventually_ge_atTop (1 : ℕ)] with N Hnear Hfar Hbase Hsmall hN
  intro s hs n hn i j Z W hij hZ hW hfix hx u hu X
  have hu' : u ∈ Icc 0 (signH row N) := ⟨hu.1.le,hu.2⟩
  let b := signBPrime row N
  let h := signH row N
  let ε := 2 * (signB row N / b) * predictionTarget row N 0
  let v := velocity (Z j) - velocity (W j)
  let I := fun A : Config N => position (independentPath flow.Φ s u (A j))
  have hb : 0 < b := lengthScale_pos _ hN
  have hh : 0 < h := signH_pos row hN
  have hp (A : Config N) (hA : PredictionGoodRow 1 α T f χ row flow s N A) :
      ‖X A - I A‖ ≤ u * ((b/h) * ε) := by
    simpa [X, I, predictedPath, hij, hij.symm] using
      Hfar s hs n hn i j hij A hA u hu'
  have herr : ‖X Z - X W - u • v‖ ≤ (3/4 : ℝ) * (u * ‖v‖) := by
    by_cases hNear : (h/b) * ‖v‖ ≤ 1
    · have H := Hnear s hs n hn i j Z W hij hZ hW hfix hx hNear u hu'
      have H' : ‖X Z - X W - u • v‖ ≤ u * (‖v‖ / 2) := by
        simpa [X, v, predictedPath, hij, hij.symm] using H
      exact H'.trans (by nlinarith [mul_nonneg hu.1.le (norm_nonneg v)])
    · have hD : b / h ≤ ‖v‖ := by
        have hD0 : 1 ≤ (h/b) * ‖v‖ := le_of_lt (not_le.mp hNear)
        have he := mul_le_mul_of_nonneg_left hD0 (div_pos hb hh).le
        have heq : b / h * (h / b * ‖v‖) = ‖v‖ := by field_simp
        simpa only [mul_one, heq] using he
      have hε : 4 * ε ≤ 1/2 := Hsmall.2.1
      have hεa : (b/h) * ε ≤ ‖v‖ / 8 := by
        have h := mul_le_mul_of_nonneg_left hε (div_pos hb hh).le
        nlinarith only [h,hD]
      have hI := (Hbase s hs u hu' (Z j) (W j) hx).2
      change ‖I Z - I W - u • v‖ ≤ _ at hI
      rw [show X Z - X W - u • v = (X Z - I Z - (X W - I W)) +
        (I Z - I W - u • v) by abel]
      refine (norm_add_le _ _).trans ?_
      have hdiff := (norm_sub_le (X Z - I Z) (X W - I W)).trans (add_le_add (hp Z hZ) (hp W hW))
      exact (add_le_add hdiff hI).trans (by
        have h := mul_le_mul_of_nonneg_left hεa hu.1.le
        nlinarith only [h])
  have hlin := norm_le_norm_sub_add (u • v) (X Z - X W)
  rw [norm_sub_rev, norm_smul, Real.norm_eq_abs, abs_of_pos hu.1] at hlin
  change ‖v‖ ≤ _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hu.1).2
  nlinarith only [hlin,herr]

end RieszChaos.ProofsB
