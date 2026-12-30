module

public import RieszChaos.ProofsB.M3.MajorIntegral
public import RieszChaos.ProofsB.M3.MomentBounds

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

variable {α T C r h s : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem mthree_major_cap_integral (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 T)
    (x y : Phase) (k : ℕ) :
    (∫ u in (0:ℝ)..h, mthree_major α C r Φ s x y k u) ≤ h * mthree_cap α C r h k := by
  have hI := mthree_major_integrable hf hΦ hC hr hh hh1 hs x y k
  calc
    _ ≤ ∫ _ in (0:ℝ)..h, mthree_cap α C r h k :=
      intervalIntegral.integral_mono_on hh hI intervalIntegrable_const
        (fun u hu => mthree_major_le hC hr hu α Φ s x y k)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem mthree_major_one (hr : 0 < r) (x y : Phase) :
    mthree_major α C r Φ s x y 1 = varSupGradBound α C r Φ s x y := by
  funext u
  simpa only [pow_zero, one_mul] using mthree_major_succ (α := α) (C := C) hr Φ s x y 0 u

theorem mthree_major_scale (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hC : 0 ≤ C) (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 T)
    (x y : Phase) (k : ℕ) :
    (∫ u in (0:ℝ)..h, mthree_major α C r Φ s x y (k+1) u) ≤
      (2*(h/r))^k * mthree_moment_envelope α C r h Φ s x y := by
  have hh := hr.le.trans hrh
  have hi := mthree_major_integrable hf hΦ hC hr hh hh1 hs x y
  have h1 := hi 1
  rw [mthree_major_one hr x y] at h1
  unfold mthree_moment_envelope
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hh (hi _) (h1.const_mul _)
  intro u hu
  rw [mthree_major_succ hr]
  have hu0 := hu.1
  apply mul_le_mul_of_nonneg_right _ (varSup_grad_nonneg hC hr Φ s x y hu0)
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hr.le

end RieszChaos.ProofsB
