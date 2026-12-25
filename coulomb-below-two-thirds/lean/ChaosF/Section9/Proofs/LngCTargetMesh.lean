module

public import ChaosF.Section9.Proofs.LngCTargetSlab

/-! # Mesh and size bounds for the enlarged target tubes -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set

theorem lngC_target_mesh {N : ℕ} (hN : 2 ≤ N) {z U x v : ℝ}
    (hz : 0 < z) (hU : 0 < U)
    (hs : lngC_slabLen N z U * U = sc (xT - lngC_M) N)
    (hfloor : sc xT N ≤ U) (hx : x ∈ Icc xe xf) (hv : 0 ≤ v ∧ v ≤ 1 / 1000)
    (htop : U ≤ (N : ℝ) ^ (5 : ℝ)) (m : ℕ) (hm : 7 ≤ m) :
    let V := sc v N * U
    let B := sc v N * max (lngC_width N z U) (sc (xT + x) N)
    0 < V ∧ lngC_slabLen N z U ≤ V ∧ B ≤ lngC_slabLen N z U * V ∧
      ∀ y ∈ ({B, V} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ y ∧ y ≤ (N : ℝ) ^ m := by
  intro V B
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hpos (a : ℝ) : 0 < sc a N := Real.rpow_pos_of_pos hp a
  have hle {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := Real.rpow_le_rpow_of_exponent_le hn h
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hscale : 1 ≤ sc v N := Real.one_le_rpow hn hv.1
  have hV : 0 < V := mul_pos (hpos v) hU
  have hUV : U ≤ V := le_mul_of_one_le_left hU.le hscale
  have hslab : lngC_slabLen N z U ≤ sc xT N :=
    (lngC_slabLen_le hN z U).trans (mul_le_of_le_one_left (hpos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hz.le)))
  have hL₁ : lngC_slabLen N z U ≤ 1 :=
    hslab.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [xT, eta]))
  have hB : B ≤ lngC_slabLen N z U * V := by
    have hw := (div_le_iff₀ hU).mp (lngC_width_mesh hN hz hU)
    have hx' : sc (xT + x) N ≤ lngC_slabLen N z U * U := by
      rw [hs]
      apply hle
      have hf := hx.2
      norm_num [xf, lngC_M, xD, eta] at hf ⊢
      linarith
    calc
      _ ≤ sc v N * (lngC_slabLen N z U * U) :=
        mul_le_mul_of_nonneg_left (max_le hw hx') (hpos _).le
      _ = _ := by unfold V; ring
  have hVtop : V ≤ (N : ℝ) ^ m := by
    calc
      _ ≤ sc v N * sc 5 N := mul_le_mul_of_nonneg_left htop (hpos _).le
      _ = sc (v + 5) N := (Real.rpow_add hp v 5).symm
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply hle
        linarith [hv.2]
  have hBtop : B ≤ (N : ℝ) ^ m :=
    (hB.trans (mul_le_of_le_one_left hV.le hL₁)).trans hVtop
  have hVlow : (N : ℝ) ^ (-(m : ℝ)) ≤ V :=
    (hle (show -(m : ℝ) ≤ xT by norm_num [xT, eta]; linarith)).trans
      (hfloor.trans hUV)
  have hBlow : (N : ℝ) ^ (-(m : ℝ)) ≤ B := by
    have hx' : -(m : ℝ) ≤ xT + x := by
      have he := hx.1
      norm_num [xe, xT, eta] at he ⊢
      linarith
    exact (hle hx').trans ((le_max_right _ _).trans
      (le_mul_of_one_le_left ((hpos _).le.trans (le_max_right _ _)) hscale))
  refine ⟨hV, hslab.trans (hfloor.trans hUV), hB, ?_⟩
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl
  · exact ⟨hBlow, hBtop⟩
  · exact ⟨hVlow, hVtop⟩

end ChaosF.Proofs
