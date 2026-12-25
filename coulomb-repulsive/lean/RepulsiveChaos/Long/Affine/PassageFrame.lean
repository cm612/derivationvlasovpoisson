module
public import RepulsiveChaos.Long.Affine.PassageEnd
public import RepulsiveChaos.Long.Affine.PassageLaws

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB4 helper) Shift sum: consecutive pairs of a nonnegative sequence, summed over `range (k+1)`. -/
theorem sum_shift_le (y : ℕ → ℝ) (hy : ∀ k, 0 ≤ y k) (k : ℕ) :
    ∑ t ∈ Finset.range (k+1), (y t + y (t - 1)) ≤ 3 * ∑ t ∈ Finset.range (k+1), y t := by
  have hS : ∑ t ∈ Finset.range (k+1), y (t-1) = ∑ t ∈ Finset.range k, y t + y 0 := by
    rw [Finset.sum_range_succ']
    simp
  have hsucc : ∑ t ∈ Finset.range (k+1), y t = ∑ t ∈ Finset.range k, y t + y k :=
    Finset.sum_range_succ _ _
  have hle : y 0 ≤ ∑ t ∈ Finset.range (k+1), y t :=
    Finset.single_le_sum (fun t _ => hy t) (Finset.mem_range.2 (Nat.succ_pos k))
  have hS0 : 0 ≤ ∑ t ∈ Finset.range k, y t := Finset.sum_nonneg (fun t _ => hy t)
  rw [Finset.sum_add_distrib, hS]
  linarith [hy k]

/-- (PB4) The frame-level passage bound: for one frame `b` with test `φ`, the excursion difference integral is
bounded by the endpoint replacement costs, the slope switch terms along the chain of laws, and the angle sum. -/
theorem frame_passage_bound {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H s rho : ℝ)
    (b : Frame) (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (e : ℝ × ℝ)
    (m : ℕ) (μ : ℕ → Measure Pos) [∀ t, IsProbabilityMeasure (μ t)]
    (hunit : ∀ t, ∀ᵐ v ∂(μ t), ‖v‖ = 1)
    (h0 : μ 0 = Measure.dirac (scaledN a H e.1 i j)) (hm : μ m = Measure.dirac (scaledN a H e.2 i j))
    (Ang : ℝ) (hAng : (∑ t ∈ Finset.range m, ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t)) = Ang)
    (sl : ℕ → Space (d+1)) (hsl : ∀ t, ‖sl t‖ ≤ 1)
    (c zG0 zGm : Space (d+1)) (R : ℝ) (hzG0 : zG0 ∈ Metric.closedBall c R)
    (hzGm : zGm ∈ Metric.closedBall c R)
    (hξ0 : sl 0 ∈ supportSlopes φ zG0) (hξm : sl m ∈ supportSlopes φ zGm)
    (K0i K0j Kmi Kmj : ℝ)
    (hg0i : supportGap φ c (sl 0) (frameZ a P H e.1 b i) R ≤ K0i)
    (hg0j : supportGap φ c (sl 0) (frameZ a P H e.1 b j) R ≤ K0j)
    (hgmi : supportGap φ c (sl m) (frameZ a P H e.2 b i) R ≤ Kmi)
    (hgmj : supportGap φ c (sl m) (frameZ a P H e.2 b j) R ≤ Kmj)
    (hρ : 1 / 2 ≤ rho) (hij1 : scaledR a H e.1 i j = rho) (hij2 : scaledR a H e.2 i j = rho)
    (hn1 : ‖scaledN a H e.1 i j‖ = 1) (hn2 : ‖scaledN a H e.2 i j‖ = 1) :
    ∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H e.2 b φ i j u - excursionVector a P H e.1 b φ i j u‖ ≤
      4 * (K0i + K0j) + 4 * (Kmi + Kmj) +
        (∑ t ∈ Finset.range m, ∫ v, |inner ℝ (spaceTimeVector 0 (projection P v)) (sl (t+1) - sl t)| ∂(μ t))
        + Ang := by
  have hA := exVec_cont a P H e.2 b φ hφ i j
  have hB := exVec_cont a P H e.1 b φ hφ i j
  have E1 := endpoint_gap_int a P H e.1 rho b φ hφ i j hij1 hρ hn1 zG0 (sl 0) hξ0 hzG0 hg0i hg0j
  have E2 := endpoint_gap_int a P H e.2 rho b φ hφ i j hij2 hρ hn2 zGm (sl m) hξm hzGm hgmi hgmj
  have I := int_three_le hA hB (slopeVec P (sl 0) (scaledN a H e.1 i j))
    (slopeVec P (sl m) (scaledN a H e.2 i j))
  have C := slope_chain_w P m μ sl hsl (scaledN a H e.1 i j) (scaledN a H e.2 i j) hn1 hunit h0 hm
  rw [Finset.sum_add_distrib, hAng] at C
  linarith

end RepulsiveChaos
