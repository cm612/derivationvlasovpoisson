module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Phi
public import RieszChaos.ProofsB.ZeroSub.Zsp11Trunc
public import RieszChaos.ProofsB.ZeroSub.Zsp11Dens

/-!
# zsp_11: pointwise facts on the cutoff and the score

For `G2 : Phase → ℝ` positive and `C¹`, with `M > 0`, the cutoff `φ(z) = h(M G2(z))` satisfies:
* `∇_vφ(z) = 0` unless `M G2(z) ∈ [1,2]`;
* `‖∇_vφ(z)‖ ≤ 2 M_h C_V G2(z)^(-p)` when the score is bounded by `C_V G2^(-p)`.
-/

@[expose] public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace RieszChaos.ProofsB

/-- The velocity gradient of the cutoff: zero or `M G2 ∈ [1,2]`, and the bound by the score. -/
theorem zsp11_phi_grad_facts {G2 : RieszChaos.Phase → ℝ} {p C_V Mh M : ℝ}
    (hG2 : ContDiff ℝ 1 G2) (hG2pos : ∀ z, 0 < G2 z)
    (hMh : ∀ y : ℝ, |deriv zsp11_h y| ≤ Mh) (hM : 0 ≤ M) (hMh0 : 0 ≤ Mh) (hC : 0 ≤ C_V)
    (hV : ∀ z : RieszChaos.Phase,
      ‖gradient (fun w : Pos => Real.log (G2 (z.1, w))) z.2‖ ≤ C_V * G2 z ^ (-p))
    (z : RieszChaos.Phase) :
    (gradient (fun v : Pos => zsp11_h (M * G2 (z.1, v))) z.2 = 0 ∨
      (1 ≤ M * G2 z ∧ M * G2 z < 2)) ∧
    ‖gradient (fun v : Pos => zsp11_h (M * G2 (z.1, v))) z.2‖ ≤
      2 * Mh * C_V * G2 z ^ (-p) := by
  set Gs : Pos → ℝ := fun v => G2 (z.1, v) with hGs
  have hGd : DifferentiableAt ℝ Gs z.2 := by
    have : ContDiff ℝ 1 (fun v : Pos => G2 (z.1, v)) :=
      hG2.comp (contDiff_const.prodMk contDiff_id)
    exact this.differentiable (by norm_num) _
  have hGpos : 0 < Gs z.2 := hG2pos (z.1, z.2)
  have hGz : Gs z.2 = G2 z := rfl
  have hslice := zsp11_slice_grad_le (M := M) (Mh := Mh) hGd hMh hM
  have hnorm : ‖gradient Gs z.2‖ = G2 z * ‖gradient (fun w : Pos => Real.log (G2 (z.1, w))) z.2‖ :=
    zsp11_norm_gradient_log hGd hGpos
  have hbnd : ‖gradient Gs z.2‖ ≤ G2 z * (C_V * G2 z ^ (-p)) := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left (hV z) (hG2pos z).le
  by_cases hin : M * G2 z ∈ Ico (1 : ℝ) 2
  · refine ⟨Or.inr ⟨hin.1, hin.2⟩, ?_⟩
    have h1 := hslice.1
    have hG2z : G2 z = Gs z.2 := rfl
    have hbound : Mh * M * ‖gradient Gs z.2‖ ≤ Mh * M * (G2 z * (C_V * G2 z ^ (-p))) :=
      mul_le_mul_of_nonneg_left hbnd (mul_nonneg hMh0 hM)
    have hmul : M * G2 z * (C_V * G2 z ^ (-p)) ≤ 2 * (C_V * G2 z ^ (-p)) := by
      have hc : 0 ≤ C_V * G2 z ^ (-p) := mul_nonneg hC (Real.rpow_nonneg (hG2pos z).le _)
      nlinarith [hin.2, hc]
    calc ‖gradient (fun v : Pos => zsp11_h (M * G2 (z.1, v))) z.2‖
        ≤ Mh * M * ‖gradient Gs z.2‖ := h1
      _ ≤ Mh * M * (G2 z * (C_V * G2 z ^ (-p))) := hbound
      _ = Mh * (M * G2 z * (C_V * G2 z ^ (-p))) := by ring
      _ ≤ Mh * (2 * (C_V * G2 z ^ (-p))) := mul_le_mul_of_nonneg_left hmul hMh0
      _ = 2 * Mh * C_V * G2 z ^ (-p) := by ring
  · refine ⟨Or.inl ?_, ?_⟩
    · exact (hslice.2 (by simpa [hGs] using hin))
    · have h0 := hslice.2 (by simpa [hGs] using hin)
      rw [h0, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMh0) hC)
        (Real.rpow_nonneg (hG2pos z).le _)

end RieszChaos.ProofsB
