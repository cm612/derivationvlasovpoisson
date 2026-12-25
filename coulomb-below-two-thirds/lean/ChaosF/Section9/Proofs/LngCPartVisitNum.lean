module

public import ChaosF.Section9.Proofs.LngCPartNum

/-! Power margins for the length and sharp mean of the sampled lists. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc ep)
open S9 Set

theorem lngC_part_visit_num {N : ℕ} (hN : 2≤N) (h8 : 8 ≤ sc lngC_part_δ N)
    {a b M v ρ x ξ z : ℝ} (_hr : lngC_PartRow a b M v ρ) (_hx : x ∈ Icc 0 v)
    (hs : lngC_PartSlab a b M x ρ ξ z) (K R : ℕ) (hK : (K:ℝ) ≤ 3*sc ξ N)
    (hR : (R:ℝ) ≤ sc (ep-M+x+200*lngC_part_δ) N) :
    let δ := sc (xT-z) N
    let l := sc (xT-ξ) N
    let B := sc (xT-a+4*lngC_part_δ) N
    let U := sc (-x+4*lngC_part_δ) N
    2*(R:ℝ)*K ≤ sc (ep-100*lngC_part_δ) N ∧
    sc ρ N*(N*((R:ℝ)^2*(U^2*B^4)*((K:ℝ)*l)*(4/δ^2))) ≤ sc (ep-100*lngC_part_δ) N := by
  intro δ l B U
  let d := lngC_part_δ
  let p := ep-M+x+200*d
  have hK' : (K:ℝ) ≤ sc (ξ+d) N :=
    hK.trans (lngC_part_absorb hN (show (3:ℝ) ≤ sc d N by linarith) (by ring_nf; rfl))
  have hδ : 4/δ^2 ≤ sc (d-2*(xT-z)) N := by
    unfold δ
    rw [lngC_part_pow hN _ 2]
    refine (div_le_div_of_nonneg_right (show (4:ℝ) ≤ sc d N by linarith)
      (dps_sc_pos hN _).le).trans_eq ?_
    rw [lngC_part_div hN]
    congr 2
    ring
  obtain ⟨_, _, _, hspan, _, _, _, _, hmean⟩ := hs
  have hη : 0 < eta := by norm_num [eta]
  have hmax : 0 ≤ max (b-a) 0 := le_max_right _ _
  constructor
  · calc
      _ ≤ 2 * sc p N * sc (ξ+d) N :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR (by norm_num)) hK' (Nat.cast_nonneg _)
          (by positivity [dps_sc_pos hN p])
      _ = 2 * sc (p+(ξ+d)) N := by rw [mul_assoc, lngC_part_mul hN]
      _ ≤ _ := by
        apply lngC_part_absorb hN (show (2:ℝ) ≤ sc d N by linarith)
        dsimp only [p, d]
        unfold lngC_part_δ
        linarith only [hspan, hη, hmax]
  · have hNsc : (N:ℝ) = sc 1 N := by simp [sc]
    have hp : 0 < sc p N := dps_sc_pos hN p
    have hl : 0 < l := dps_sc_pos hN _
    have hρ := dps_sc_pos hN ρ
    have hξ := dps_sc_pos hN (ξ+d)
    calc
      _ ≤ sc ρ N*(N*(sc p N^2*(U^2*B^4)*(sc (ξ+d) N*l)*sc (d-2*(xT-z)) N)) := by
        gcongr <;> positivity
      _ ≤ _ := by
        unfold U B l
        rw [hNsc, lngC_part_pow hN p 2, lngC_part_pow hN _ 2, lngC_part_pow hN _ 4]
        simp only [lngC_part_mul hN, Nat.cast_ofNat]
        apply dps_sc_mono (by omega)
        dsimp only [p, d]
        unfold lngC_part_δ
        linarith only [hmean, hη]

end ChaosF.Proofs
