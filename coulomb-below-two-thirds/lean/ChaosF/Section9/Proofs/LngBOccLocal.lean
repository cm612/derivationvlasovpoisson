module

public import ChaosF.Section9.Proofs.LngBOccNear
public import ChaosF.Section9.Proofs.LngBOccClose
public import ChaosF.Section9.Proofs.LngBOccBound

/-! # Part F, Section 9: local occupation when the target stays near its starting point (L10100–10145) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Physical Pm LaunchTests xT xD xr xo)
open MeasureTheory Set Classical

theorem lngB_occ_far_integral {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hpC : 0 < P.C)
    (hL : LaunchTests P D) {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : Physical D T pad f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf) (hb' : b ≤ 3 * sc xT N)
    (he : 0 < D.ε) (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.bar t j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (i : Fin N) (hout : ∀ j ∈ S, ∀ t ∈ Icc a b, sc (xT + xD) N < D.r t i j)
    (hfar : (16 * (10000 * P.Lc N * N) + N) * D.ε ^ 2 ≤ 1) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤ b - a := by
  have hint : IntervalIntegrable (fun u => ∑ j ∈ S, lngB_weight D D.ε i j u) volume a b :=
    (continuousOn_finsetSum _ fun j _ => lngB_weight_cont D hD he i j ha hb).intervalIntegrable_of_Icc hab
  have hpt (u : ℝ) (hu : u ∈ Icc a b) : ∑ j ∈ S, lngB_weight D D.ε i j u ≤ 1 := by
    have hu' : u ∈ Icc 0 (3 * sc xT N) := ⟨ha.trans hu.1, hu.2.trans hb'⟩
    have hraw := (lngB_occ_bound hN D P hpC hL he hu' S hs (fun j hj => hd j hj u hu) i).1
    rw [Finset.filter_true_of_mem (fun j hj => hout j hj u hu)] at hraw
    exact hraw.trans hfar
  calc
    _ ≤ ∫ _u in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hpt
    _ = b - a := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

theorem lngB_occ_local {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hL : LaunchTests P D)
    {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : Physical D T pad f)
    {a b : ℝ} (ha : a ∈ Icc 0 (3 * sc xT N)) (hab : a ≤ b) (hb : b ≤ D.tf)
    (hb' : b ≤ 3 * sc xT N) (he : 0 < D.ε) (S : Finset (Fin N)) (hs : ∀ j ∈ S, j ∉ D.O)
    (hd : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.bar t j).1‖ ≤ 3 * sc xT N * S9.guard D j)
    (hv : ∀ j ∈ S, ‖(D.γ a j).2 - (D.bar a j).2‖ ≤ S9.guard D j) (i : Fin N)
    (hv0 : ∀ j ∈ S, ∀ t ∈ Icc 0 b, ‖(D.γ t j).2 - (D.γ 0 j).2‖ ≤ sc xr N)
    (hvar : ∀ t ∈ Icc a b, ‖(D.γ t i).2 - (D.γ a i).2‖ ≤ sc xo N / 8)
    (hr : 16 * sc xr N ≤ sc xo N)
    (hpC : 0 < P.C)
    (hpos : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.γ a j).1‖ ≤ sc (xT + xD) N / 2)
    (hi : ∀ t ∈ Icc a b, ‖(D.γ t i).1 - (D.γ a i).1‖ ≤ sc (xT + xD) N / 2)
    (hfar : (16 * (10000 * P.Lc N * N) + N) * D.ε ^ 2 ≤ 1) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤
      (b - a) * P.m₀ + (2 * P.Lc N) * ((2 * P.Lc N) * (2 * Real.pi * (2 * D.ε) / sc xr N)) +
        (8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) * (2 * Real.pi * D.ε / sc xo N) + (b - a) := by
  let R := sc (xT + xD) N
  let p := fun j => ∃ t ∈ Icc a b, D.r t i j ≤ R
  let A := S.filter p
  let B := S.filter (fun j => ¬ p j)
  have ha' : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hd₀ (j : Fin N) (hj : j ∈ S) := hd j hj a ha'
  have hc : (A.card : ℝ) ≤ 8 * (10000 * P.Lc N * N) * R ^ 3 :=
    lngB_occ_close hN D P hpC hL ha hab S hs hd₀ i hpos hi
  have hp (j : Fin N) (hj : j ∈ A) : D.r a i j ≤ 2 * R := by
    obtain ⟨t, ht, hclose⟩ := (Finset.mem_filter.mp hj).2
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (D.γ a i).1 (D.γ t i).1 (D.γ a j).1
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (D.γ t i).1 (D.γ t j).1 (D.γ a j).1
    rw [norm_sub_rev (D.γ a i).1 (D.γ t i).1] at h₁
    change ‖(D.γ t i).1 - (D.γ t j).1‖ ≤ R at hclose
    change ‖(D.γ a i).1 - (D.γ a j).1‖ ≤ 2 * R
    have hpi : ‖(D.γ t i).1 - (D.γ a i).1‖ ≤ R / 2 := hi t ht
    have hpj : ‖(D.γ t j).1 - (D.γ a j).1‖ ≤ R / 2 := hpos j (hAS hj) t ht
    linarith
  have hnear := lngB_occ_near hN D P hL hD ha A (fun j hj => hs j (hAS hj))
    (fun j hj => hd₀ j (hAS hj)) (fun j hj => hv j (hAS hj)) i hp hab hb he
    (fun j hj => hv0 j (hAS hj)) hvar hr hc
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
    _ ≤ _ := add_le_add hnear htail

#print axioms lngB_occ_far_integral
#print axioms lngB_occ_local

end ChaosF.Proofs
