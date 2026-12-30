module

public import RieszChaos.ProofsB.Lead.TnsShift

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
namespace RieszChaos.ProofsB

lemma tns_three_half {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = (√x) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma tns_neg_five {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2 + 2) : ℝ) = ((√x) ^ 5)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.rpow_neg hx.le]
  norm_num

lemma tns_neg_seven {x : ℝ} (hx : 0 < x) : x ^ (-(3 / 2 + 2) : ℝ) = ((√x) ^ 7)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.rpow_neg hx.le]
  norm_num

lemma tns_K_pt (s t ab P d : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (2 / √π) ^ 2 * (s ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
      * ((√(π / (s + t))) ^ 3 * exp (-(s * t / (s + t) * d ^ 2))
        * (ab / (2 * (s + t)) - s * t / (s + t) ^ 2 * P))
    = 4 * √π * (ab / 2 * tns_Q (1 / 2) d s t - P * tns_Q (3 / 2) d s t) := by
  have hm : 0 < s + t := by linarith
  have h1 : (s * t) ^ (1 / 2 : ℝ) = √s * √t := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hs.le]
  have h3 : (s * t) ^ (3 / 2 : ℝ) = (√s * √t) ^ 3 := by
    rw [tns_three_half (mul_nonneg hs.le ht.le), Real.sqrt_mul hs.le]
  unfold tns_Q
  rw [h1, h3, tns_neg_five hm, tns_neg_seven hm, ← Real.sqrt_eq_rpow s, ← Real.sqrt_eq_rpow t]
  rw [Real.sqrt_div' _ hm.le]
  obtain ⟨u, hu0, rfl⟩ : ∃ u : ℝ, 0 < u ∧ s = u ^ 2 :=
    ⟨√s, Real.sqrt_pos.mpr hs, (Real.sq_sqrt hs.le).symm⟩
  obtain ⟨v, hv0, rfl⟩ : ∃ v : ℝ, 0 < v ∧ t = v ^ 2 :=
    ⟨√t, Real.sqrt_pos.mpr ht, (Real.sq_sqrt ht.le).symm⟩
  rw [Real.sqrt_sq hu0.le, Real.sqrt_sq hv0.le]
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ u ^ 2 + v ^ 2 = r ^ 2 :=
    ⟨√(u ^ 2 + v ^ 2), Real.sqrt_pos.mpr (by positivity), (Real.sq_sqrt (by positivity)).symm⟩
  rw [hr, Real.sqrt_sq hr0.le]
  have hw : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  ring

end RieszChaos.ProofsB
