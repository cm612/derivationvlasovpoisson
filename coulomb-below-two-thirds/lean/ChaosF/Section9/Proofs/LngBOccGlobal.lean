module

public import ChaosF.Section9.Proofs.LngBOccShort
public import ChaosF.Section9.Proofs.LngBOccLoss
public import ChaosF.Section9.Proofs.LngBOccScale

/-! # Part F, Section 9: integrating occupation over a long interval (L10100–10155) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Physical Pm LaunchTests xT xD xr xo)
open MeasureTheory Set

theorem lngB_occ_global (P : Pm) (hp : 0 < P.C) (hcr : 1 ≤ P.CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (D : Block N), LaunchTests P D → ∀ {T pad : ℝ} {f : ℝ → Phase → ℝ},
      Physical D T pad f → BetaRange D.β → ∀ {a b : ℝ}, a ∈ Icc 0 (3 * sc xT N) →
      a ≤ b → b ≤ D.tf → b ≤ 3 * sc xT N → 0 < D.ε →
      ∀ (S : Finset (Fin N)), (∀ j ∈ S, j ∉ D.O) →
      (∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).1 - (D.bar t j).1‖ ≤ 3 * sc xT N * S9.guard D j) →
      (∀ j ∈ S, ∀ u ∈ Icc a b, ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ S9.guard D j) →
      ∀ i : Fin N,
      (∀ j ∈ S, ∀ t ∈ Icc 0 b, ‖(D.γ t j).2 - (D.γ 0 j).2‖ ≤ sc xr N) →
      (∀ u ∈ Icc a b, ∀ t ∈ Icc u b, t - u ≤ sc (-(3 / 5)) N →
        ‖(D.γ t i).2 - (D.γ u i).2‖ ≤ sc xo N / 8) →
      (∀ j ∈ S, ∀ t ∈ Icc a b, ‖(D.γ t j).2‖ ≤ 2 * logScale N ^ 2) →
      (∫ u in a..b, ∑ j ∈ S, lngB_weight D D.ε i j u) ≤
        C * ((b - a) + logScale N ^ m *
          (D.ε / sc xr N + N * sc (3 * (xT + xD)) N * D.ε / sc xo N)) := by
  obtain ⟨C₀, hC₀, m, Nl, hl⟩ := lngB_occ_loss P hp
  obtain ⟨Ns, hscl⟩ := lngB_occ_scale P hp hcr
  let C := C₀ + (2 + (P.m₀ : ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, m, max Nl Ns, ?_⟩
  intro N hlarge hN D hL T pad f hD hβ a b ha hab hb hb' he S hs hd hv i hv0 hvar hspeed
  let R := sc (xT + xD) N
  let δ := sc (-(3 / 5)) N
  let w := fun t => ∑ j ∈ S, lngB_weight D D.ε i j t
  let K := 1 + (P.m₀ : ℝ)
  let E₀ := (2 * P.Lc N) * ((2 * P.Lc N) * (2 * Real.pi * (2 * D.ε) / sc xr N)) +
    4 * (8 * (10000 * P.Lc N * N) * R ^ 3) * (2 * Real.pi * D.ε / sc xo N)
  let L := logScale N ^ m *
    (D.ε / sc xr N + N * sc (3 * (xT + xD)) N * D.ε / sc xo N)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hn _
  have hxr : 0 < sc xr N := Real.rpow_pos_of_pos hn _
  have hxo : 0 < sc xo N := Real.rpow_pos_of_pos hn _
  have hR : 0 < R := Real.rpow_pos_of_pos hn _
  have hlog : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hLc : 0 ≤ P.Lc N := mul_nonneg hp.le (pow_nonneg hlog _)
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hL₀ : 0 ≤ L := by
    have hpow : 0 ≤ sc (3 * (xT + xD)) N := Real.rpow_nonneg hn.le _
    dsimp only [L]
    positivity
  obtain ⟨hfar, _, hsmall, hr⟩ := hscl N (by omega) hN D.β hβ
  obtain ⟨hEδ, hEL⟩ := hl N (by omega) hN D.β hβ
  have hw : ContinuousOn w (Icc a b) :=
    continuousOn_finsetSum _ fun j _ => lngB_weight_cont D hD he i j ha.1 hb
  have hshort (u : ℝ) (hu : u ∈ Icc a b) (v : ℝ) (hv' : v ∈ Icc u b) (hδ' : v - u ≤ δ) :
      (∫ t in u..v, w t) ≤ K * (v - u) + E₀ := by
    have huv : Icc u v ⊆ Icc a b := Icc_subset_Icc hu.1 hv'.2
    have hshortlen : 100 * logScale N ^ 2 * (v - u) ≤ R :=
      (mul_le_mul_of_nonneg_left hδ' (by positivity)).trans hsmall
    have h := lngB_occ_short hN D P hL hD ⟨ha.1.trans hu.1, hu.2.trans hb'⟩ hv'.1
      (hv'.2.trans hb) (hv'.2.trans hb') he S hs
      (fun j hj t ht => hd j hj t (huv ht)) (fun j hj t ht => hv j hj t (huv ht))
      i (fun j hj t ht => hv0 j hj t ⟨ht.1, ht.2.trans hv'.2⟩)
      (fun s hs' t ht => hvar s (huv hs') t ⟨ht.1, ht.2.trans hv'.2⟩
        (by linarith [hs'.1, ht.2])) hr hp hfar
      (fun j hj t ht => hspeed j hj t (huv ht)) hshortlen
    exact h.trans_eq (by dsimp only [K, E₀, R]; ring)
  have hfull := lngB_occ_partition hab hδ hE₀ w hw hshort
  have hquot : E₀ / δ ≤ 1 := (div_le_iff₀ hδ).mpr (by rw [one_mul]; exact hEδ)
  have hC₁ : K + 1 ≤ C := by dsimp only [K, C]; linarith
  have hC₂ : C₀ ≤ C := by
    dsimp only [C]
    linarith [Nat.cast_nonneg (α := ℝ) P.m₀]
  calc
    _ ≤ (K + E₀ / δ) * (b - a) + E₀ := hfull
    _ ≤ C * (b - a) + C * L := add_le_add
      (mul_le_mul_of_nonneg_right ((add_le_add le_rfl hquot).trans hC₁) (sub_nonneg.mpr hab))
      (hEL.trans (mul_le_mul_of_nonneg_right hC₂ hL₀))
    _ = C * ((b - a) + L) := by ring

#print axioms lngB_occ_global

end ChaosF.Proofs
