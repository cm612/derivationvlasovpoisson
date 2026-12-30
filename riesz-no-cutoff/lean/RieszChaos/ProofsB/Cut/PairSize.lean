module

public import RieszChaos.ProofsB.Cut.PairSizeL2
public import RieszChaos.ProofsB.Cut.CutDefs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Finset

/-- The single-edge and two-edge inputs to the second-moment estimate. -/
structure cut_pair_size_input {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (p : Fin N → Fin N → Ω → ℝ) (K h R d : ℝ) : Prop where
  integrable : ∀ i j k l, i < j → k < l →
    Integrable (fun z => p i j z * p k l z) μ
  repeated : ∀ i j, i < j → (∫ z, (p i j z)^2 ∂μ) ≤ K * (h * (R ^ d)^2)
  tree : ∀ i j k l, i < j → k < l → (i,j) ≠ (k,l) → ¬cut_pair_disjoint (i,j) (k,l) →
    (∫ z, p i j z * p k l z ∂μ) ≤ K * (h * R ^ (1 + d))^2
  disjoint : ∀ i j k l, i < j → k < l → cut_pair_disjoint (i,j) (k,l) →
    (∫ z, p i j z * p k l z ∂μ) ≤ K * (R ^ (2 + d))^2

/-- The second norm of the normalized strict-pair sum under the three
moment estimates. -/
theorem cut_pair_size_conditional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N → Ω → ℝ)
    {K h R d : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hm : cut_pair_size_input μ p K h R d) :
    Real.sqrt (∫ z, ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.filter (i < ·), p i j z)^2 ∂μ) ≤
      Real.sqrt K * (Real.sqrt h * R ^ d +
        2 * Real.sqrt (N : ℝ) * h * R ^ (1+d) + (N : ℝ) * R ^ (2+d)) := by
  have hb := cut_pair_L2_sq_conditional μ hN p
    (mul_nonneg hK (mul_nonneg hh (sq_nonneg _)))
    (mul_nonneg hK (sq_nonneg _)) (mul_nonneg hK (sq_nonneg _))
    hm.integrable hm.repeated hm.tree hm.disjoint
  let X := Real.sqrt h * R ^ d
  let Y := 2 * Real.sqrt (N : ℝ) * h * R ^ (1+d)
  let Z := (N : ℝ) * R ^ (2+d)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have he : K * (h * (R ^ d)^2) + 4 * (N : ℝ) * (K * (h * R ^ (1+d))^2) +
      (N : ℝ)^2 * (K * (R ^ (2+d))^2) = K * (X^2 + Y^2 + Z^2) := by
    dsimp [X,Y,Z]
    simp only [mul_pow, Real.sq_sqrt hh, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring
  rw [he] at hb
  have hsum : X^2 + Y^2 + Z^2 ≤ (X + Y + Z)^2 := by
    nlinarith [mul_nonneg hX hY, mul_nonneg hX hZ, mul_nonneg hY hZ]
  calc
    _ ≤ Real.sqrt (K * (X^2 + Y^2 + Z^2)) := Real.sqrt_le_sqrt hb
    _ ≤ Real.sqrt (K * (X + Y + Z)^2) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum hK)
    _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq (by positivity : 0 ≤ X + Y + Z)]

/-- E6 for the uncut tapered primitive and the rescaled uncut average.
For each time weight the hypotheses give one repeated-edge estimate, one
tree estimate, and one signed disjoint-pair estimate. -/
theorem cut_uncut_pair_size_conditional
    {N : ℕ} (hN : 0 < N) (row : ScalesRow)
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ)
    (s : ℝ) (ν : Measure (Config N)) {K : ℝ} (hK : 0 ≤ K)
    (hh : 0 < signH row N) (hR : 0 ≤ signRstar row N)
    (hP : cut_pair_size_input ν (fun i j z => ∫ u in (0 : ℝ)..signH row N,
      (1 - u / signH row N) * L s i j u z) K (signH row N) (signRstar row N) row.d)
    (hA : cut_pair_size_input ν (fun i j z => ∫ u in (0 : ℝ)..signH row N,
      L s i j u z) K (signH row N) (signRstar row N) row.d) :
    let bound := Real.sqrt K * (Real.sqrt (signH row N) * signRstar row N ^ (row.d : ℝ) +
      2 * Real.sqrt (N : ℝ) * signH row N * signRstar row N ^ (1 + (row.d : ℝ)) +
      (N : ℝ) * signRstar row N ^ (2 + (row.d : ℝ)))
    Real.sqrt (∫ z, (cutP row L s z)^2 ∂ν) ≤ bound ∧
    Real.sqrt (∫ z, (signH row N * cutA row L s z)^2 ∂ν) ≤ bound := by
  dsimp only
  constructor
  · exact cut_pair_size_conditional ν hN _ hK hh.le hR hP
  · have he (z : Config N) : signH row N * cutA row L s z =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.filter (i < ·),
          ∫ u in (0 : ℝ)..signH row N, L s i j u z := by
        unfold cutA
        have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp
    simp_rw [he]
    exact cut_pair_size_conditional ν hN _ hK hh.le hR hA

end RieszChaos.ProofsB
