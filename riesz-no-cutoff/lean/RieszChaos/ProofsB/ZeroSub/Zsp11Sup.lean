module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Trunc

/-!
# zsp_11: sup bound on the recentred truncation `Q~`

Generic form. With a weight `a ≥ 0`, `|Q(z,z')| ≤ W a(z) a(z')`, `∫ a dμ ≤ Ca`, and the
cutoff bound `|φ(z)| a(z) ≤ K`, the recentred truncation satisfies
`|Q~(z,z')| ≤ W (K² + 3 Ca K)`.
-/

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

variable {μ : Measure RieszChaos.Phase}

theorem zsp11_I_bound [IsProbabilityMeasure μ] {φ a : RieszChaos.Phase → ℝ}
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {W Ca : ℝ} (hW : 0 ≤ W)
    (ha0 : ∀ u, 0 ≤ a u) (hai : Integrable a μ) (hCa : ∫ u, a u ∂μ ≤ Ca)
    (hφ1 : ∀ u, |φ u| ≤ 1)
    (hQb : ∀ z u, |Q z u| ≤ W * a z * a u) (z : RieszChaos.Phase) :
    |zsp11_I μ φ Q z| ≤ W * a z * Ca := by
  unfold zsp11_I
  have hdom : Integrable (fun u => W * a z * a u) μ := hai.const_mul _
  have h1 : ‖∫ u, φ u * Q z u ∂μ‖ ≤ ∫ u, W * a z * a u ∂μ := by
    apply norm_integral_le_of_norm_le hdom
    refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h0 : 0 ≤ W * a z * a u := by
      have := ha0 z
      have := ha0 u
      positivity
    calc |φ u| * |Q z u| ≤ 1 * (W * a z * a u) :=
          mul_le_mul (hφ1 u) (hQb z u) (abs_nonneg _) zero_le_one
      _ = W * a z * a u := one_mul _
  rw [integral_const_mul] at h1
  have hai' : 0 ≤ W * a z := mul_nonneg hW (ha0 z)
  calc |∫ u, φ u * Q z u ∂μ| = ‖∫ u, φ u * Q z u ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ W * a z * ∫ u, a u ∂μ := h1
    _ ≤ W * a z * Ca := mul_le_mul_of_nonneg_left hCa hai'

theorem zsp11_c_bound [IsProbabilityMeasure μ] {φ a : RieszChaos.Phase → ℝ}
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {W Ca K : ℝ} (hW : 0 ≤ W)
    (ha0 : ∀ u, 0 ≤ a u) (hai : Integrable a μ) (hCa : ∫ u, a u ∂μ ≤ Ca)
    (hφ1 : ∀ u, |φ u| ≤ 1)
    (hQb : ∀ z u, |Q z u| ≤ W * a z * a u)
    (hK : ∀ z, |φ z| * a z ≤ K) (z : RieszChaos.Phase) :
    |zsp11_c μ φ Q z| ≤ W * Ca * K := by
  unfold zsp11_c
  have hI := zsp11_I_bound (μ := μ) (φ := φ) (a := a) hW ha0 hai hCa hφ1 hQb z
  rw [abs_mul]
  have hφz := hφ1 z
  have hCa0 : 0 ≤ Ca := le_trans (integral_nonneg ha0) hCa
  calc |φ z| * |zsp11_I μ φ Q z| ≤ |φ z| * (W * a z * Ca) :=
        mul_le_mul_of_nonneg_left hI (abs_nonneg _)
    _ = W * Ca * (|φ z| * a z) := by ring
    _ ≤ W * Ca * K := by
        apply mul_le_mul_of_nonneg_left (hK z) (mul_nonneg hW hCa0)

theorem zsp11_Qt_sup [IsProbabilityMeasure μ] {φ a : RieszChaos.Phase → ℝ}
    {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {W Ca K : ℝ} (hW : 0 ≤ W)
    (ha0 : ∀ u, 0 ≤ a u) (hai : Integrable a μ) (hCa : ∫ u, a u ∂μ ≤ Ca)
    (hφ1 : ∀ u, |φ u| ≤ 1)
    (hQb : ∀ z u, |Q z u| ≤ W * a z * a u)
    (hK : ∀ z, |φ z| * a z ≤ K) (hK0 : 0 ≤ K) (z z' : RieszChaos.Phase) :
    |zsp11_Qt μ φ Q z z'| ≤ W * (K ^ 2 + 3 * Ca * K) := by
  have hCa0 : 0 ≤ Ca := le_trans (integral_nonneg ha0) hCa
  have hc := zsp11_c_bound (μ := μ) hW ha0 hai hCa hφ1 hQb hK
  have hc0 : |zsp11_c0 μ φ Q| ≤ W * Ca * K := by
    unfold zsp11_c0
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := zsp11_c μ φ Q)
      (C := W * Ca * K) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hc x)
    rw [Real.norm_eq_abs] at this
    have hm : μ.real Set.univ = 1 := by simp [Measure.real]
    rw [hm, mul_one] at this
    exact this
  -- main term: |φ φ' Q| ≤ W K²
  have hmain : |φ z * φ z' * Q z z'| ≤ W * K ^ 2 := by
    rw [abs_mul, abs_mul]
    have hq := hQb z z'
    have hz := hK z
    have hz' := hK z'
    have ha1 : 0 ≤ |φ z| * a z := by
      have := ha0 z; positivity
    have ha2 : 0 ≤ |φ z'| * a z' := by
      have := ha0 z'; positivity
    calc |φ z| * |φ z'| * |Q z z'| ≤ |φ z| * |φ z'| * (W * a z * a z') :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = W * ((|φ z| * a z) * (|φ z'| * a z')) := by ring
      _ ≤ W * (K * K) := by
          apply mul_le_mul_of_nonneg_left _ hW
          exact mul_le_mul hz hz' ha2 hK0
      _ = W * K ^ 2 := by ring
  unfold zsp11_Qt
  have htri : |φ z * φ z' * Q z z' - zsp11_c μ φ Q z - zsp11_c μ φ Q z' + zsp11_c0 μ φ Q|
      ≤ |φ z * φ z' * Q z z'| + |zsp11_c μ φ Q z| + |zsp11_c μ φ Q z'| + |zsp11_c0 μ φ Q| := by
    have hx := neg_abs_le (φ z * φ z' * Q z z')
    have hx' := le_abs_self (φ z * φ z' * Q z z')
    have hy1 := neg_abs_le (zsp11_c μ φ Q z)
    have hy1' := le_abs_self (zsp11_c μ φ Q z)
    have hy2 := neg_abs_le (zsp11_c μ φ Q z')
    have hy2' := le_abs_self (zsp11_c μ φ Q z')
    have hy3 := neg_abs_le (zsp11_c0 μ φ Q)
    have hy3' := le_abs_self (zsp11_c0 μ φ Q)
    apply abs_le.mpr
    constructor <;> linarith [abs_nonneg (φ z * φ z' * Q z z'), abs_nonneg (zsp11_c μ φ Q z),
      abs_nonneg (zsp11_c μ φ Q z'), abs_nonneg (zsp11_c0 μ φ Q)]
  have hc1 := hc z
  have hc2 := hc z'
  have hsum : |φ z * φ z' * Q z z'| + |zsp11_c μ φ Q z| + |zsp11_c μ φ Q z'| +
      |zsp11_c0 μ φ Q| ≤ W * K ^ 2 + 3 * (W * Ca * K) := by linarith
  calc _ ≤ _ := htri
    _ ≤ W * K ^ 2 + 3 * (W * Ca * K) := hsum
    _ = W * (K ^ 2 + 3 * Ca * K) := by ring

end RieszChaos.ProofsB
