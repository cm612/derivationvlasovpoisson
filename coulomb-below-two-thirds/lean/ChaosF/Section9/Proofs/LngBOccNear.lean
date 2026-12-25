module

public import ChaosF.Section9.Proofs.LngBOccFew
public import ChaosF.Section9.Proofs.LngBOccSum

/-! # Part F, Section 9: occupation from the near candidates (L10129–10142) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Physical Pm LaunchTests xT xD xr xo)
open MeasureTheory Set Classical

theorem lngB_occ_near {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hL : LaunchTests P D)
    {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : Physical D T pad f)
    {a : ℝ} (ha : a ∈ Icc 0 (3 * sc xT N)) (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ‖(D.γ a j).1 - (D.bar a j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (hv : ∀ j ∈ S, ‖(D.γ a j).2 - (D.bar a j).2‖ ≤ S9.guard D j) (i : Fin N)
    (hp : ∀ j ∈ S, D.r a i j ≤ 2 * sc (xT + xD) N)
    {b : ℝ} (hab : a ≤ b) (hb : b ≤ D.tf) (he : 0 < D.ε)
    (hv0 : ∀ j ∈ S, ∀ t ∈ Icc 0 b, ‖(D.γ t j).2 - (D.γ 0 j).2‖ ≤ sc xr N)
    (hvar : ∀ t ∈ Icc a b, ‖(D.γ t i).2 - (D.γ a i).2‖ ≤ sc xo N / 8)
    (hr : 16 * sc xr N ≤ sc xo N)
    (hc : (S.card : ℝ) ≤ 8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤
      (b - a) * P.m₀ + (2 * P.Lc N) * ((2 * P.Lc N) * (2 * Real.pi * (2 * D.ε) / sc xr N)) +
        (8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) * (2 * Real.pi * D.ε / sc xo N) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hxr : 0 < sc xr N := Real.rpow_pos_of_pos hn _
  have hxo : 0 < sc xo N := Real.rpow_pos_of_pos hn _
  have hR : sc (xT + xD) N ≤ sc (xT + xr) N :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, xD, xr, eta])
  let p := fun j => ‖(D.γ a j).2 - (D.γ a i).2‖ ≤ 4 * sc xo N
  let A := S.filter p
  let B := S.filter (fun j => ¬ p j)
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hAc : (A.card : ℝ) ≤ 2 * P.Lc N :=
    lngB_occ_few hN D P hL ha A (fun j hj => hs j (hAS hj))
      (fun j hj => hd j (hAS hj)) (fun j hj => hv j (hAS hj)) i
      (fun j hj => hp j (hAS hj)) (fun _ hj => (Finset.mem_filter.mp hj).2)
  have hsize (j : Fin N) (hj : j ∈ A) : (S9.grp D j).card ≤ P.m₀ :=
    hL.size j (hs j (hAS hj))
  have hclose (j : Fin N) (hj : j ∈ A) (k : Fin N) (hk : k ∈ A) :
      D.r a k j ≤ 20 * sc (xT + xr) N := by
    have ht := norm_sub_le_norm_sub_add_norm_sub (D.γ a k).1 (D.γ a i).1 (D.γ a j).1
    rw [norm_sub_rev (D.γ a k).1 (D.γ a i).1] at ht
    change D.r a k j ≤ D.r a i k + D.r a i j at ht
    have hz : 0 < sc (xT + xr) N := Real.rpow_pos_of_pos hn _
    linarith [hp j (hAS hj), hp k (hAS hk)]
  have hslow := lngB_occ_slow hN D hD he i A hsize ha.1 hab hb hclose (fun j hj => hv0 j (hAS hj))
  have hfast :=
    lngB_occ_fast D hD he i B ha.1 hab hb hxo (by
      intro j hj
      let W := (D.γ a i).2 - (D.γ a j).2
      have hW : 4 * sc xo N < ‖W‖ := by
        have h := lt_of_not_ge (Finset.mem_filter.mp hj).2
        unfold p at h
        rwa [norm_sub_rev] at h
      refine ⟨W, by linarith, ?_⟩
      intro u hu
      have hau : a ∈ Icc 0 b := ⟨ha.1, hab⟩
      have huu : u ∈ Icc 0 b := ⟨ha.1.trans hu.1, hu.2⟩
      have hvj := (norm_sub_le_norm_sub_add_norm_sub (D.γ u j).2 (D.γ 0 j).2 (D.γ a j).2)
      rw [norm_sub_rev (D.γ 0 j).2 (D.γ a j).2] at hvj
      rw [show ((D.γ u i).2 - (D.γ u j).2) - W =
        ((D.γ u i).2 - (D.γ a i).2) - ((D.γ u j).2 - (D.γ a j).2) by dsimp [W]; abel]
      refine (norm_sub_le _ _).trans ?_
      linarith [hvar u hu, hv0 j (hBS hj) a hau, hv0 j (hBS hj) u huu])
  have hBc : (B.card : ℝ) ≤ 8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3 :=
    (Nat.cast_le.2 (Finset.card_le_card hBS)).trans hc
  have hAc₀ : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hL₀ : 0 ≤ 2 * P.Lc N := hAc₀.trans hAc
  have hs₀ : 0 ≤ 2 * Real.pi * (2 * D.ε) / sc xr N := by positivity
  have hf₀ : 0 ≤ 2 * Real.pi * D.ε / sc xo N := by positivity
  have hAsum :
      (∫ u in a..b, ∑ j ∈ A, lngB_weight D D.ε i j u) ≤
        (b - a) * P.m₀ + (2 * P.Lc N) * ((2 * P.Lc N) * (2 * Real.pi * (2 * D.ε) / sc xr N)) :=
    hslow.trans (add_le_add le_rfl
      (mul_le_mul hAc (mul_le_mul_of_nonneg_right hAc hs₀) (mul_nonneg hAc₀ hs₀) hL₀))
  have hsum (X : Finset (Fin N)) :
      IntervalIntegrable (fun u => ∑ j ∈ X, lngB_weight D D.ε i j u) volume a b :=
    (continuousOn_finsetSum _ fun j _ => lngB_weight_cont D hD he i j ha.1 hb).intervalIntegrable_of_Icc hab
  calc
    _ = ∫ u in a..b, (∑ j ∈ A, lngB_weight D D.ε i j u) + (∑ j ∈ B, lngB_weight D D.ε i j u) := by
      apply intervalIntegral.integral_congr
      intro u _
      exact (Finset.sum_filter_add_sum_filter_not S p (fun j => lngB_weight D D.ε i j u)).symm
    _ = (∫ u in a..b, ∑ j ∈ A, lngB_weight D D.ε i j u) +
        ∫ u in a..b, ∑ j ∈ B, lngB_weight D D.ε i j u :=
      intervalIntegral.integral_add (hsum A) (hsum B)
    _ ≤ _ := add_le_add hAsum (hfast.trans (mul_le_mul_of_nonneg_right hBc hf₀))

#print axioms lngB_occ_near

end ChaosF.Proofs
