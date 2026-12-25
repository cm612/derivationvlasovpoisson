module

public import ChaosF.Section9.Proofs.LngBOccHigh

/-! # Part F, Section 9: the exterior occupation estimate on a short interval (L10125–10150) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Physical Pm LaunchTests xT xD xr xo)
open MeasureTheory Set Classical

theorem lngB_occ_short {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hL : LaunchTests P D)
    {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : Physical D T pad f)
    {a b : ℝ} (ha : a ∈ Icc 0 (3 * sc xT N)) (hab : a ≤ b) (hb : b ≤ D.tf)
    (hb' : b ≤ 3 * sc xT N) (he : 0 < D.ε) (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.bar t j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (hv : ∀ j ∈ S, ∀ u ∈ Icc a b, ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ S9.guard D j) (i : Fin N)
    (hv0 : ∀ j ∈ S, ∀ t ∈ Icc 0 b, ‖(D.γ t j).2 - (D.γ 0 j).2‖ ≤ sc xr N)
    (hvar : ∀ u ∈ Icc a b, ∀ t ∈ Icc u b, ‖(D.γ t i).2 - (D.γ u i).2‖ ≤ sc xo N / 8)
    (hr : 16 * sc xr N ≤ sc xo N)
    (hpC : 0 < P.C)
    (hfar : (16 * (10000 * P.Lc N * N) + N) * D.ε ^ 2 ≤ 1)
    (hspeed : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).2‖ ≤ 2 * logScale N ^ 2)
    (hsmall : 100 * logScale N ^ 2 * (b - a) ≤ sc (xT + xD) N) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤
      (b - a) * (1 + P.m₀) +
        ((2 * P.Lc N) * ((2 * P.Lc N) * (2 * Real.pi * (2 * D.ε) / sc xr N)) +
          4 * (8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) * (2 * Real.pi * D.ε / sc xo N)) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hLc : 0 ≤ P.Lc N := mul_nonneg hpC.le (pow_nonneg (zero_le_one.trans (st_logScale_one hN)) _)
  have hxr : 0 < sc xr N := Real.rpow_pos_of_pos hn _
  have hxo : 0 < sc xo N := Real.rpow_pos_of_pos hn _
  have hR : 0 < sc (xT + xD) N := Real.rpow_pos_of_pos hn _
  let A := (2 * P.Lc N) * ((2 * P.Lc N) * (2 * Real.pi * (2 * D.ε) / sc xr N))
  let B := (8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) * (2 * Real.pi * D.ε / sc xo N)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hlen : 0 ≤ (b - a) * (P.m₀ : ℝ) := mul_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  by_cases hfast : ∀ u ∈ Icc a b, 10 * logScale N ^ 2 ≤ ‖(D.γ u i).2‖
  · have h := lngB_occ_high hN D P hL hD ha hab hb hb' he S hs hd hv i hv0 hvar hr hpC hfar hfast hspeed hsmall
    have h' : (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤ (b - a) + 4 * B :=
      h.trans_eq (by dsimp [B]; ring)
    calc
      _ ≤ (b - a) * (1 + (P.m₀ : ℝ)) + (A + 4 * B) := by linarith
      _ = _ := by dsimp [A, B]; ring
  · push Not at hfast
    obtain ⟨s, hs', hsV⟩ := hfast
    have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hxo1 : sc xo N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [xo, eta])
    have hL1 : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one hN)
    have hspeedi (u : ℝ) (hu : u ∈ Icc a b) : ‖(D.γ u i).2‖ ≤ 12 * logScale N ^ 2 := by
      have hu' := norm_sub_norm_le (D.γ u i).2 (D.γ a i).2
      have hs'' := norm_sub_norm_le (D.γ a i).2 (D.γ s i).2
      rw [norm_sub_rev (D.γ a i).2 (D.γ s i).2] at hs''
      linarith [hvar a ha' u hu, hvar a ha' s hs']
    have hiLen : (12 * logScale N ^ 2) * (b - a) ≤ sc (xT + xD) N / 2 := by
      have hh := mul_nonneg (sq_nonneg (logScale N)) (sub_nonneg.mpr hab)
      linarith
    have hi := lngB_occ_pos D hD ha.1 hab hb i hspeedi hiLen
    have hpos (j : Fin N) (hj : j ∈ S) := lngB_occ_pos_slow D hD ha.1 hab hb j (hspeed j hj) hsmall
    have h := lngB_occ_local hN D P hL hD ha hab hb hb' he S hs hd (fun j hj => hv j hj a ha')
      i hv0 (hvar a ha') hr hpC hpos hi hfar
    change (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤
      (b - a) * (P.m₀ : ℝ) + A + B + (b - a) at h
    calc
      _ ≤ (b - a) * (1 + (P.m₀ : ℝ)) + (A + 4 * B) := by linarith
      _ = _ := by dsimp [A, B]; ring

#print axioms lngB_occ_short

end ChaosF.Proofs
