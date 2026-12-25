module

public import ChaosF.Section9.Proofs.LngBOccLocal
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: local occupation at high target velocity (L10125–10145) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Physical Pm LaunchTests xT xD xr xo)
open MeasureTheory Set Classical

theorem lngB_occ_quick {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hL : LaunchTests P D)
    {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : Physical D T pad f)
    {a b : ℝ} (ha : a ∈ Icc 0 (3 * sc xT N)) (hab : a ≤ b) (hb : b ≤ D.tf)
    (hb' : b ≤ 3 * sc xT N) (he : 0 < D.ε) (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.bar t j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (_hv : ∀ j ∈ S, ‖(D.γ a j).2 - (D.bar a j).2‖ ≤ S9.guard D j) (i : Fin N)
    (_hv0 : ∀ j ∈ S, ∀ t ∈ Icc 0 b, ‖(D.γ t j).2 - (D.γ 0 j).2‖ ≤ sc xr N)
    (hvar : ∀ t ∈ Icc a b, ‖(D.γ t i).2 - (D.γ a i).2‖ ≤ sc xo N / 8)
    (_hr : 16 * sc xr N ≤ sc xo N)
    (hpC : 0 < P.C)
    (hpos : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.γ a j).1‖ ≤ sc (xT + xD) N / 2)
    (hi : ∀ t ∈ Icc a b, ‖(D.γ t i).1 - (D.γ a i).1‖ ≤ sc (xT + xD) N / 2)
    (hfar : (16 * (10000 * P.Lc N * N) + N) * D.ε ^ 2 ≤ 1)
    (hfast : 10 * logScale N ^ 2 ≤ ‖(D.γ a i).2‖)
    (hspeed : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).2‖ ≤ 2 * logScale N ^ 2) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤
      (b - a) + (8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) *
        (2 * Real.pi * D.ε / ‖(D.γ a i).2‖) := by
  let R := sc (xT + xD) N
  let p := fun j => ∃ t ∈ Icc a b, D.r t i j ≤ R
  let A := S.filter p
  let B := S.filter (fun j => ¬ p j)
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hc : (A.card : ℝ) ≤ 8 * (10000 * P.Lc N * N) * R ^ 3 :=
    lngB_occ_close hN D P hpC hL ha hab S hs (fun j hj => hd j hj a ha') i hpos hi
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL1 : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one hN)
  have hxo : sc xo N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [xo, eta])
  have hi₀ : 0 < ‖(D.γ a i).2‖ := by linarith
  have hnear := lngB_occ_fast D hD he i A ha.1 hab hb hi₀ (by
    intro j hj
    refine ⟨(D.γ a i).2, le_rfl, ?_⟩
    intro u hu
    rw [show ((D.γ u i).2 - (D.γ u j).2) - (D.γ a i).2 =
      ((D.γ u i).2 - (D.γ a i).2) - (D.γ u j).2 by abel]
    exact (norm_sub_le _ _).trans (by linarith [hvar u hu, hspeed j (hAS hj) u hu]))
  have hcb : 0 ≤ 2 * Real.pi * D.ε / ‖(D.γ a i).2‖ := by positivity
  have hout (j : Fin N) (hj : j ∈ B) (t : ℝ) (ht : t ∈ Icc a b) : R < D.r t i j :=
    lt_of_not_ge (fun h => (Finset.mem_filter.mp hj).2 ⟨t, ht, h⟩)
  have htail := lngB_occ_far_integral hN D P hpC hL hD ha.1 hab hb hb' he B
    (fun j hj => hs j (hBS hj)) (fun j hj => hd j (hBS hj)) i hout hfar
  have hint (X : Finset (Fin N)) :
      IntervalIntegrable (fun u => ∑ j ∈ X, lngB_weight D D.ε i j u) volume a b :=
    (continuousOn_finsetSum _ fun j _ => lngB_weight_cont D hD he i j ha.1 hb).intervalIntegrable_of_Icc hab
  calc
    _ = ∫ u in a..b, (∑ j ∈ A, lngB_weight D D.ε i j u) + (∑ j ∈ B, lngB_weight D D.ε i j u) := by
      apply intervalIntegral.integral_congr
      intro u _
      exact (Finset.sum_filter_add_sum_filter_not S p (fun j => lngB_weight D D.ε i j u)).symm
    _ = (∫ u in a..b, ∑ j ∈ A, lngB_weight D D.ε i j u) +
        ∫ u in a..b, ∑ j ∈ B, lngB_weight D D.ε i j u :=
      intervalIntegral.integral_add (hint A) (hint B)
    _ ≤ _ := by
      rw [add_comm (b - a)]
      exact add_le_add (hnear.trans (mul_le_mul_of_nonneg_right hc hcb)) htail

#print axioms lngB_occ_quick

end ChaosF.Proofs
