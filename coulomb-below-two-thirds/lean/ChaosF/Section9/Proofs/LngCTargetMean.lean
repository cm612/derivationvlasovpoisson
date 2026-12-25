module

public import ChaosF.Section9.Proofs.LngCTargetOne
public import ChaosF.Section9.Proofs.LngCTargetWidth

/-! # The mean of each test in a target catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc eW)
open S9

theorem lngC_target_mean {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {D' z U x : ℝ} {L : Finset VisitTest} (hL : lngC_Catalogue P D D' z U x L)
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000000) (hu : 0 < U) (hz : z ≤ lngC_M)
    (hs : min 1 U = sc (z - lngC_M) N)
    (hl : logScale N ^ 4 ≤ sc (1 / 100000) N)
    (hlen : lngC_slabLen N z U * U = sc (xT - lngC_M) N) (τ : VisitTest) (ht : τ ∈ L) :
    ((sc (xT + x) N ≤ lngC_width N z U ∨ x = xe) → N * τ.mean ≤ 1) ∧
      (x = xf → sc xrho N * (N * τ.mean) ≤ 1) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  let K := sc (P.κ / 400) N
  let W := max (lngC_width N z U) (sc (xT + x) N)
  let s := 1 + xT - lngC_M + 6 * (P.κ / 400)
  have hK : 1 ≤ K := Real.one_le_rpow hn (by linarith [hκ.1])
  have hmin : min 1 ((K * U) ^ 3) ≤ K ^ 3 * min 1 (U ^ 3) := by
    rcases le_total U 1 with hlu | hul
    · have hU : U ^ 3 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hu.le hlu 3
      rw [min_eq_right hU, ← mul_pow]
      exact min_le_right _ _
    · rw [min_eq_left (one_le_pow₀ hul), mul_one]
      exact (min_le_left _ _).trans (one_le_pow₀ hK)
  have hscale : N * K ^ 6 * sc (xT - lngC_M) N = sc s N := by
    unfold K s sc
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  obtain ⟨_, hlen', hU', hB'⟩ := hL.tests τ ht
  have hmean : N * τ.mean ≤ sc s N * (W ^ 2 * min 1 (U ^ 3)) := calc
    _ = ((N : ℝ) * lngC_slabLen N z U * (K * W) ^ 2 * (K * U)) * min 1 ((K * U) ^ 3) := by
      unfold VisitTest.mean
      rw [hlen', hU', hB']
      ring
    _ ≤ ((N : ℝ) * lngC_slabLen N z U * (K * W) ^ 2 * (K * U)) * (K ^ 3 * min 1 (U ^ 3)) :=
      mul_le_mul_of_nonneg_left hmin
        (by have := lngC_slabLen_pos hN z U
            have := zero_le_one.trans hK
            positivity)
    _ = ((N : ℝ) * K ^ 6 * (lngC_slabLen N z U * U)) * (W ^ 2 * min 1 (U ^ 3)) := by ring
    _ = _ := by rw [hlen, hscale]
  have hwidth (hW : sc (xT + x) N ≤ lngC_width N z U) : N * τ.mean ≤ 1 := by
    apply hmean.trans
    unfold W
    rw [max_eq_left hW]
    calc
      _ ≤ sc s N * sc (2 * xT + 2 * eW - 8 * lngC_M / 3) N :=
        mul_le_mul_of_nonneg_left (lngC_target_width hN hu hz hs hl) (Real.rpow_nonneg hp.le _)
      _ ≤ _ := by
        unfold sc
        rw [← Real.rpow_add hp]
        apply Real.rpow_le_one_of_one_le_of_nonpos hn
        unfold s
        linarith [lngC_target_width_exponent, hκ.2]
  have htrack (hW : lngC_width N z U ≤ sc (xT + x) N) :
      N * τ.mean ≤ sc (s + 2 * (xT + x)) N := by
    apply hmean.trans
    unfold W
    rw [max_eq_right hW]
    calc
      _ ≤ sc s N * (sc (xT + x) N ^ 2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
          (Real.rpow_nonneg hp.le _)
      _ = _ := by
        unfold sc
        rw [mul_one, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
        congr 1
        push_cast
        ring
  have hρ : sc xrho N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [xrho, xT, xD, xs, eta])
  refine ⟨?_, ?_⟩
  · rintro (hW | rfl)
    · exact hwidth hW
    · rcases le_total (sc (xT + xe) N) (lngC_width N z U) with hW | hW
      · exact hwidth hW
      · refine (htrack hW).trans (Real.rpow_le_one_of_one_le_of_nonpos hn ?_)
        unfold s
        norm_num [lngC_M, xT, xD, xe, eta]
        linarith [hκ.2]
  · intro hx
    rcases le_total (sc (xT + x) N) (lngC_width N z U) with hW | hW
    · exact (mul_le_mul_of_nonneg_left (hwidth hW) (Real.rpow_nonneg hp.le _)).trans
        (by simpa only [sc, mul_one] using hρ)
    · apply (mul_le_mul_of_nonneg_left (htrack hW) (Real.rpow_nonneg hp.le _)).trans
      unfold sc
      rw [← Real.rpow_add hp]
      apply Real.rpow_le_one_of_one_le_of_nonpos hn
      unfold s
      rw [hx]
      norm_num [xrho, lngC_M, xT, xD, xs, xf, eta]
      linarith [hκ.2]

end ChaosF.Proofs
