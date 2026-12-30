module

public import RieszChaos.ProofsB.M3.MajorTime
public import RieszChaos.ProofsB.M3.SpatialRows

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

theorem mthree_spatial_time {α T C r h s : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc (0 : ℝ) T) :
    ∃ Q : ℝ, 0 ≤ Q ∧
      (∀ u ∈ Icc (0 : ℝ) h, ∀ i j, mthree_spatial_bound α C r Φ s i j u ≤ Q) ∧
      (∀ i j, IntervalIntegrable (mthree_spatial_bound α C r Φ s i j) volume 0 h) ∧
      ∀ i j, mthree_spatial_envelope α C r h Φ s i j ≤ h * Q := by
  let Q := mthree_cap α C r h 0 / r
  have hQ : 0 ≤ Q := by dsimp [Q, mthree_cap]; positivity
  have hcap (u : ℝ) (hu : u ∈ Icc (0 : ℝ) h) (i j : Phase) :
      mthree_spatial_bound α C r Φ s i j u ≤ Q := by
    apply (le_div_iff₀ hr).2
    rw [mul_comm, ← mthree_major_zero hr]
    exact mthree_major_le hC hr hu α Φ s i j 0
  have hI (i j : Phase) : IntervalIntegrable (mthree_spatial_bound α C r Φ s i j) volume 0 h := by
    have he : mthree_spatial_bound α C r Φ s i j =
        fun u => r⁻¹ * mthree_major α C r Φ s i j 0 u := by
      funext u
      rw [mthree_major_zero hr, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    rw [he]
    exact (mthree_major_integrable hf hΦ hC hr hh hh1 hs i j 0).const_mul _
  refine ⟨Q, hQ, hcap, hI, fun i j => ?_⟩
  unfold mthree_spatial_envelope
  calc
    _ ≤ ∫ _ in (0 : ℝ)..h, Q := intervalIntegral.integral_mono_on hh (hI i j)
      intervalIntegrable_const (fun u hu => hcap u hu i j)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end RieszChaos.ProofsB
