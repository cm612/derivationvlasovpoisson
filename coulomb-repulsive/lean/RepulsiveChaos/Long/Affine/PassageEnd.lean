module
public import RepulsiveChaos.Long.Affine.PassageSlope

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB4 helper) The excursion vector is continuous in the chord parameter `u` for an admissible test. -/
theorem exVec_cont {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ : ℝ) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) :
    Continuous (fun u : ℝ => excursionVector a P H τ b φ i j u) := by
  have hc : Continuous (fun u : ℝ => chord u (frameZ a P H τ b i) (frameZ a P H τ b j)) := by
    unfold chord; fun_prop
  have hg : Continuous (fun u : ℝ => gradient φ (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))) :=
    (StressChord.chord_gradient_contDiff (hφ.2.1.of_le (by simp))).continuous.comp hc
  unfold excursionVector
  exact ((continuous_const (y := frameP a P H τ i j)).inner (𝕜 := ℝ) hg).smul continuous_const

/-- (PB4 helper) On a supporting slope `ξ ∈ supportSlopes φ zG` with `zG` in the ball, the supporting cost is
attained at `zG`, so the `supportGap` equals the Bregman gap at `zG`. -/
theorem bregman_eq_gap {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ) {c zG ξ : Space d} {R : ℝ}
    (hR : 0 ≤ R) (hzG : zG ∈ Metric.closedBall c R) (hξ : ξ ∈ supportSlopes φ zG) (z : Space d) :
    supportGap φ c ξ z R = φ z - φ zG - inner ℝ ξ (z - zG) := by
  have hξ' : ∀ y, φ zG + inner ℝ ξ (y - zG) ≤ φ y := hξ
  obtain ⟨⟨zs, _, hzeq⟩, hle⟩ := supportingCost_spec hφ c ξ hR
  have hsc : supportingCost φ c ξ R = inner ℝ ξ zG - φ zG := by
    apply le_antisymm
    · rw [hzeq]
      have h1 := hξ' zs
      rw [inner_sub_right] at h1
      linarith
    · exact hle zG hzG
  unfold supportGap
  rw [hsc, inner_sub_right]
  ring

/-- (PB4 helper) Pointwise triangle inequality, integrated over `[0,1]`, through two fixed vectors. -/
theorem int_three_le {A B : ℝ → Pos} (hA : Continuous A) (hB : Continuous B) (W1 W2 : Pos) :
    ∫ u in Icc (0:ℝ) 1, ‖A u - B u‖ ≤
      (∫ u in Icc (0:ℝ) 1, ‖A u - W2‖) + ‖W2 - W1‖ + ∫ u in Icc (0:ℝ) 1, ‖B u - W1‖ := by
  have hi1 : IntegrableOn (fun u => ‖A u - W2‖) (Icc (0:ℝ) 1) :=
    ((hA.sub continuous_const).norm).integrableOn_Icc
  have hi3 : IntegrableOn (fun u => ‖B u - W1‖) (Icc (0:ℝ) 1) :=
    ((hB.sub continuous_const).norm).integrableOn_Icc
  have hi2 : IntegrableOn (fun _ : ℝ => ‖W2 - W1‖) (Icc (0:ℝ) 1) := integrableOn_const
  have hi0 : IntegrableOn (fun u => ‖A u - B u‖) (Icc (0:ℝ) 1) :=
    ((hA.sub hB).norm).integrableOn_Icc
  calc ∫ u in Icc (0:ℝ) 1, ‖A u - B u‖
      ≤ ∫ u in Icc (0:ℝ) 1, (‖A u - W2‖ + ‖W2 - W1‖ + ‖B u - W1‖) := by
        apply setIntegral_mono_on hi0 ((hi1.add hi2).add hi3) measurableSet_Icc
        intro u _
        have e : A u - B u = (A u - W2) + (W2 - W1) + (W1 - B u) := by abel
        have h := norm_add₃_le (a := A u - W2) (b := W2 - W1) (c := W1 - B u)
        rw [norm_sub_rev W1 (B u)] at h
        show ‖A u - B u‖ ≤ ‖A u - W2‖ + ‖W2 - W1‖ + ‖B u - W1‖
        rw [e]
        exact h
    _ = (∫ u in Icc (0:ℝ) 1, ‖A u - W2‖) + ‖W2 - W1‖ + ∫ u in Icc (0:ℝ) 1, ‖B u - W1‖ := by
        have hsum : IntegrableOn (fun u => ‖A u - W2‖ + ‖W2 - W1‖) (Icc (0:ℝ) 1) := hi1.add hi2
        have e2 : ∫ u in Icc (0:ℝ) 1, (‖A u - W2‖ + ‖W2 - W1‖ + ‖B u - W1‖) =
            (∫ u in Icc (0:ℝ) 1, (‖A u - W2‖ + ‖W2 - W1‖)) + ∫ u in Icc (0:ℝ) 1, ‖B u - W1‖ :=
          integral_add hsum hi3
        have e1 : ∫ u in Icc (0:ℝ) 1, (‖A u - W2‖ + ‖W2 - W1‖) =
            (∫ u in Icc (0:ℝ) 1, ‖A u - W2‖) + ∫ u in Icc (0:ℝ) 1, ‖W2 - W1‖ :=
          integral_add hi1 hi2
        rw [e2, e1, setIntegral_const]
        simp

/-- (PB4 helper) The endpoint replacement with a group slope: PB3 plus the Bregman identity, the Bregman gaps
being bounded by `Ki`, `Kj` at the two labels. -/
theorem endpoint_gap_int {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d) (H τ ρ : ℝ) (b : Frame)
    (φ : Space (d+1) → ℝ) (hφ : AdmissibleTest φ) (i j : Fin n) (hij : scaledR a H τ i j = ρ)
    (hρ : 1 / 2 ≤ ρ) (hn : ‖scaledN a H τ i j‖ = 1) (zG ξ : Space (d+1)) (hξ : ξ ∈ supportSlopes φ zG)
    {c : Space (d+1)} {R : ℝ} (hzG : zG ∈ Metric.closedBall c R)
    {Ki Kj : ℝ} (hi : supportGap φ c ξ (frameZ a P H τ b i) R ≤ Ki)
    (hj : supportGap φ c ξ (frameZ a P H τ b j) R ≤ Kj) :
    ∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H τ b φ i j u - slopeVec P ξ (scaledN a H τ i j)‖ ≤
      4 * (Ki + Kj) := by
  have hR : 0 ≤ R := le_trans dist_nonneg (Metric.mem_closedBall.1 hzG)
  have h3 := endpoint_gradient_replacement a P H τ ρ b φ hφ i j hij hρ hn zG ξ hξ
  have hξ' : ∀ y, φ zG + inner ℝ ξ (y - zG) ≤ φ y := hξ
  have hBi : φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG) ≤ Ki := by
    rw [← bregman_eq_gap hφ.1 hR hzG hξ]; exact hi
  have hBj : φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG) ≤ Kj := by
    rw [← bregman_eq_gap hφ.1 hR hzG hξ]; exact hj
  have hNi : 0 ≤ φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG) := by
    linarith [hξ' (frameZ a P H τ b i)]
  have hNj : 0 ≤ φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG) := by
    linarith [hξ' (frameZ a P H τ b j)]
  have hρpos : 0 < ρ := by linarith
  have h24 : 2 / ρ ≤ 4 := by rw [div_le_iff₀ hρpos]; linarith
  have hX : 0 ≤ (φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG)) +
      (φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG)) := by linarith
  have h3' : ∫ u in Icc (0:ℝ) 1, ‖excursionVector a P H τ b φ i j u - slopeVec P ξ (scaledN a H τ i j)‖ ≤
      (2 / ρ) * ((φ (frameZ a P H τ b i) - φ zG - inner ℝ ξ (frameZ a P H τ b i - zG)) +
        (φ (frameZ a P H τ b j) - φ zG - inner ℝ ξ (frameZ a P H τ b j - zG))) := h3
  have h4 := mul_le_mul_of_nonneg_right h24 hX
  linarith

end RepulsiveChaos
