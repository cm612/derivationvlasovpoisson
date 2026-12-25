module

public import ChaosF.Section9.Proofs.LngBOccQuick
public import ChaosF.Section9.Proofs.LngBOccPartition

/-! # Part F, Section 9: occupation on an interval with a fast target (L10125–10145) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Physical Pm LaunchTests xT xD xr xo)
open MeasureTheory Set Classical

theorem lngB_occ_high {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hL : LaunchTests P D)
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
    (hfast : ∀ u ∈ Icc a b, 10 * logScale N ^ 2 ≤ ‖(D.γ u i).2‖)
    (hspeed : ∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).2‖ ≤ 2 * logScale N ^ 2)
    (hsmall : 100 * logScale N ^ 2 * (b - a) ≤ sc (xT + xD) N) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤
      (b - a) + 4 * (8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) *
        (2 * Real.pi * D.ε / sc xo N) := by
  let R := sc (xT + xD) N
  let V := ‖(D.γ a i).2‖
  let δ := R / (4 * V)
  let B := 8 * (10000 * P.Lc N * N) * R ^ 3
  let J := 2 * Real.pi * D.ε
  let E₀ := 2 * B * (J / V)
  let w := fun u => ∑ j ∈ S, lngB_weight D D.ε i j u
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hL1 : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one hN)
  have hxo : 0 < sc xo N := Real.rpow_pos_of_pos hn _
  have hxo1 : sc xo N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [xo, eta])
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hV' : 10 ≤ V := by
    have h := hfast a ⟨le_rfl, hab⟩
    change 10 * logScale N ^ 2 ≤ V at h
    linarith
  have hV : 0 < V := by linarith
  have hδ : 0 < δ := div_pos hR (by positivity)
  have hLc : 0 ≤ P.Lc N := mul_nonneg hpC.le (pow_nonneg (zero_le_one.trans (st_logScale_one hN)) _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hE : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hvelocity (u : ℝ) (hu : u ∈ Icc a b) : V / 2 ≤ ‖(D.γ u i).2‖ ∧ ‖(D.γ u i).2‖ ≤ 2 * V := by
    have h := hvar a ⟨le_rfl, hab⟩ u hu
    have h₁ := norm_sub_norm_le (D.γ u i).2 (D.γ a i).2
    have h₂ := norm_sub_norm_le (D.γ a i).2 (D.γ u i).2
    rw [norm_sub_rev (D.γ a i).2 (D.γ u i).2] at h₂
    change ‖(D.γ u i).2‖ - V ≤ _ at h₁
    change V - ‖(D.γ u i).2‖ ≤ _ at h₂
    constructor <;> linarith
  have hw : ContinuousOn w (Icc a b) :=
    continuousOn_finsetSum _ fun j _ => lngB_weight_cont D hD he i j ha.1 hb
  have hlocal (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hvu : v ∈ Icc u b) (hδ' : v - u ≤ δ) :
      (∫ t in u..v, w t) ≤ 1 * (v - u) + E₀ := by
    have hu₀ : 0 ≤ u := ha.1.trans hu.1
    have hvD := hvu.2.trans hb
    have hsub : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hvu.2
    have hsmall' : 100 * logScale N ^ 2 * (v - u) ≤ R := by
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ 100 * logScale N ^ 2)).trans hsmall
      linarith [hu.1, hvu.2]
    have hpos (j : Fin N) (hj : j ∈ S) :=
      lngB_occ_pos_slow D hD hu₀ hvu.1 hvD j (fun t ht => hspeed j hj t (hsub ht)) hsmall'
    have hVδ : (2 * V) * δ = R / 2 := by dsimp only [δ]; field_simp [hV.ne']; norm_num
    have hVlen : (2 * V) * (v - u) ≤ R / 2 :=
      (mul_le_mul_of_nonneg_left hδ' (by positivity)).trans_eq hVδ
    have hi := lngB_occ_pos D hD hu₀ hvu.1 hvD i (fun t ht => (hvelocity t (hsub ht)).2) hVlen
    have hq := lngB_occ_quick hN D P hL hD ⟨hu₀, hu.2.trans hb'⟩ hvu.1 hvD
      (hvu.2.trans hb') he S hs (fun j hj t ht => hd j hj t (hsub ht))
      (fun j hj => hv j hj u hu) i (fun j hj t ht => hv0 j hj t ⟨ht.1, ht.2.trans hvu.2⟩)
      (fun t ht => hvar u hu t ⟨ht.1, ht.2.trans hvu.2⟩) hr hpC hpos hi hfar (hfast u hu)
      (fun j hj t ht => hspeed j hj t (hsub ht))
    have hhalf : 0 < V / 2 := by positivity
    have hquot : J / ‖(D.γ u i).2‖ ≤ J / (V / 2) :=
      div_le_div_of_nonneg_left hJ hhalf (hvelocity u hu).1
    calc
      _ ≤ (v - u) + B * (J / ‖(D.γ u i).2‖) := hq
      _ ≤ (v - u) + B * (J / (V / 2)) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hquot hB)
      _ = _ := by dsimp only [E₀]; field_simp [hV.ne'] <;> ring
  have hpart := lngB_occ_partition hab hδ hE w hw hlocal
  have hδcost : (b - a) / R ≤ 1 / 100 := by
    apply (div_le_iff₀ hR).2
    have h := mul_le_mul_of_nonneg_right
      (show 100 ≤ 100 * logScale N ^ 2 by linarith) (sub_nonneg.mpr hab)
    linarith
  have hJs : J ≤ J / sc xo N := (le_div_iff₀ hxo).2 (mul_le_of_le_one_right hJ hxo1)
  have hEt : E₀ / δ * (b - a) ≤ 2 * B * (J / sc xo N) := by
    calc
      _ = (8 * B * J) * ((b - a) / R) := by dsimp only [E₀, δ]; field_simp [hV.ne', hR.ne']; ring
      _ ≤ (8 * B * J) * (1 / 100) := mul_le_mul_of_nonneg_left hδcost (by positivity)
      _ ≤ 2 * B * J := by nlinarith [mul_nonneg hB hJ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hJs (by positivity)
  have hEd : E₀ ≤ 2 * B * (J / sc xo N) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hJ hxo (by linarith)) (by positivity)
  calc
    _ ≤ (1 + E₀ / δ) * (b - a) + E₀ := hpart
    _ = (b - a) + (E₀ / δ * (b - a) + E₀) := by ring
    _ ≤ (b - a) + (2 * B * (J / sc xo N) + 2 * B * (J / sc xo N)) :=
      add_le_add le_rfl (add_le_add hEt hEd)
    _ = _ := by ring

#print axioms lngB_occ_high

end ChaosF.Proofs
