module

public import RieszChaos.Information.ShortDenseDefs

/-! # Uniform changes of log profile give quantitative L¹ changes of the datum -/

@[expose] public section
namespace RieszChaos
open MeasureTheory

private theorem dense_partition_compare (u v : CbSmoothProfile) (D : ℝ)
    (h : ∀ z : Phase, (u : Phase → ℝ) z-(v : Phase → ℝ) z≤D) :
    expPartition u ≤ Real.exp D*expPartition v := by
  unfold expPartition
  rw [← integral_const_mul]
  apply integral_mono (integrable_exp_neg_japaneseBracket_add u)
    ((integrable_exp_neg_japaneseBracket_add v).const_mul _)
  intro z
  change Real.exp (-(japaneseBracket z) + (u : Phase → ℝ) z) ≤
    Real.exp D * Real.exp (-(japaneseBracket z) + (v : Phase → ℝ) z)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [h z])

/-- Order-zero uniform control suffices; the partition normalization costs
a second copy of the logarithmic perturbation. -/
theorem dense_normalized_exp_L1 (u v : CbSmoothProfile) (D : ℝ) (hD : 0≤D)
    (h : ∀ z : Phase, |(u : Phase → ℝ) z-(v : Phase → ℝ) z|≤D) :
    (∫ z : Phase, |normalizedExpDensity u z-normalizedExpDensity v z|) ≤
      2*(Real.exp (2*D)-1) := by
  have comp (p q : CbSmoothProfile) (hp : ∀ z : Phase, |(p : Phase → ℝ) z-(q : Phase → ℝ) z|≤D) (z : Phase) :
      normalizedExpDensity p z ≤ Real.exp (2*D)*normalizedExpDensity q z := by
    have hP := dense_partition_compare q p D (fun z=>by linarith [(abs_le.mp (hp z)).1])
    have hP₀ := expPartition_pos p
    have hQ₀ := expPartition_pos q
    have hInv : (expPartition p)⁻¹ ≤ Real.exp D * (expPartition q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div]
      exact (div_le_div_iff₀ hP₀ hQ₀).2 (by simpa [one_mul] using hP)
    have hE : Real.exp (-(japaneseBracket z)+(p : Phase → ℝ) z) ≤
        Real.exp D*Real.exp (-(japaneseBracket z)+(q : Phase → ℝ) z) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hp z)).2])
    rw [normalizedExpDensity_apply,normalizedExpDensity_apply]
    refine (mul_le_mul hInv hE (Real.exp_pos _).le (by positivity)).trans_eq ?_
    rw [show (2:ℝ)*D = D+D by ring,Real.exp_add D D]
    ring
  have hcoef : 0≤Real.exp (2*D)-1 := sub_nonneg.mpr
    (by simpa using Real.exp_le_exp.mpr (show (0:ℝ)≤2*D by positivity))
  have hi := ((normalizedExpDensity_integrable u).sub (normalizedExpDensity_integrable v)).abs
  have hj := ((normalizedExpDensity_integrable u).add (normalizedExpDensity_integrable v)).const_mul
    (Real.exp (2*D)-1)
  calc
    _ ≤ ∫ z : Phase, (Real.exp (2*D)-1)*(normalizedExpDensity u z+normalizedExpDensity v z) := by
      apply integral_mono hi hj
      intro z
      have hu := (normalizedExpDensity_pos u z).le
      have hv := (normalizedExpDensity_pos v z).le
      have h1 := comp u v h z
      have h2 := comp v u (fun z=>by rw [abs_sub_comm]; exact h z) z
      change |normalizedExpDensity u z-normalizedExpDensity v z| ≤
        (Real.exp (2*D)-1)*(normalizedExpDensity u z+normalizedExpDensity v z)
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg hcoef hu,mul_nonneg hcoef hv]
    _ = _ := by
      rw [integral_const_mul,integral_add (normalizedExpDensity_integrable u)
        (normalizedExpDensity_integrable v),normalizedExpDensity_integral_eq_one,
        normalizedExpDensity_integral_eq_one]
      ring

end RieszChaos
