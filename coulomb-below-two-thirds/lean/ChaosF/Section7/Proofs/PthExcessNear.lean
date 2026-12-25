module

public import ChaosF.Section7.Proofs.PthExcessVisits
public import ChaosF.Section3.Proofs.SparseCells

/-! # Fine visits near the omitted-trajectory cover -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

def pth_excess_near {N : ℕ} (L : Restart N) (X : Config N) (C : Finset Pos) (i : Fin N) :=
  ∃ v ∈ C, ‖(X i).1 - v‖ ≤ 16 * logScale N ^ 3 * L.h'

theorem pth_excess_near_sum {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (X : Config N) (y : Fin N → Fin N → ℝ → Pos) (κ Λ : ℝ) (S : Finset (Fin N))
    (h : Visits F L b X y κ Λ S) (hΛ : 0 ≤ Λ) (z : ℝ)
    (hz : z ∈ Icc (F.E.ε N) (scRho N)) (hz₀ : 0 < z)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Fine F L b X y κ z (Icc L.I.b L.T') i j →
      ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' b) X i j t).1‖ ≤ 20 * scRf N)
    (hN : 2 ≤ N) (hh : 0 < L.I.h) (hh' : L.I.h ≤ L.h')
    (C : Finset Pos) (hm : (L.h' / L.I.h) ^ 3 * (L.h' / scTau N) ≤ 1) :
    (L.h' / scTau N) * pth_total S (fun i _ => pth_excess_near L X C i)
      (Uw F L b X y κ z (Icc L.I.b L.T')) ≤
      110592 * (C.card : ℝ) * Λ ^ 2 *
        (sStar2 F.E N + N * L.h' ^ 3 * scTau N * scRho N * (L.h' / scTau N)) := by
  let W := Uw F L b X y κ z (Icc L.I.b L.T')
  let Q := fun i (_j : Fin N) => pth_excess_near L X C i
  let D := L.h' / scTau N
  let B := 110592 * (C.card : ℝ) * Λ ^ 2
  let M := 110592 * (L.h' / L.I.h) ^ 3 *
    (Λ ^ 2 * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2)) * (charge N / z))
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have he : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hd' := hh.le.trans hh'
  have hD : 0 ≤ D := div_nonneg hd' hτ.le
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hW (i j : Fin N) : 0 ≤ W i j := by
    dsimp only [W, Uw]
    split
    · exact div_nonneg hq hz₀.le
    · exact le_rfl
  have hsum : pth_total S Q W ≤ (C.card : ℝ) * M := by
    refine (pth_omit_cover S Q W C (fun v i _ => ‖(X i).1 - v‖ ≤ 16 * logScale N ^ 3 * L.h')
      (fun i _ j _ _ hq => hq) hW).trans ?_
    calc
      _ ≤ ∑ _v ∈ C, M := Finset.sum_le_sum fun v _ =>
        pth_excess_visits F L b X y κ Λ S h hΛ z hz hz₀ hd v (st_logScale_one hN) hh hh'
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsmall : (L.h' / L.I.h) ^ 3 * D * (charge N / z) ≤ sStar2 F.E N :=
    (mul_le_of_le_one_left (div_nonneg hq hz₀.le) hm).trans (div_le_div_of_nonneg_left hq he hz.1)
  have hlarge : (N : ℝ) * L.h' ^ 3 * scTau N * z * D ≤
      (N : ℝ) * L.h' ^ 3 * scTau N * scRho N * D :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz.2 (mul_nonneg (mul_nonneg hn.le (pow_nonneg hd' _)) hτ.le)) hD
  calc
    _ ≤ D * ((C.card : ℝ) * M) := mul_le_mul_of_nonneg_left hsum hD
    _ = B * ((L.h' / L.I.h) ^ 3 * D * (charge N / z) + N * L.h' ^ 3 * scTau N * z * D) := by
      dsimp only [M, B]
      unfold charge
      field_simp [hn.ne', hh.ne', hz₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsmall hlarge) hB

end ChaosF.Proofs
