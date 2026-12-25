module

public import ChaosF.Section7.Proofs.PthCompareBudget
public import ChaosF.Section7.Proofs.PthCompareCard
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section6.Proofs.PiAdd

/-! # Summing the omitted-third costs over the shells -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

private theorem pth_third_cost_shell {N : ℕ} (hN : 2 ≤ N) (E : Env) (h z : ℝ)
    (hh : 0 ≤ h) (hz : z ∈ Icc (E.ε N) (scRho N)) :
    (1 + N * h ^ 3 * (N * scTau N * z ^ 2) * powScale 20000 N) * (charge N / z) ≤
      sStar2 E N + N * h ^ 3 * scTau N * scRho N * powScale 20000 N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ := he.trans_le hz.1
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hP : 0 ≤ powScale 20000 N := Real.rpow_nonneg hn.le _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  calc
    _ = charge N / z + N * h ^ 3 * scTau N * powScale 20000 N * z := by
      unfold charge
      field_simp
      <;> ring
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_left hq he hz.1)
      (by
        have hc : 0 ≤ N * h ^ 3 * scTau N * powScale 20000 N := by positivity
        linarith only [mul_le_mul_of_nonneg_left hz.2 hc])

theorem pth_third_cost {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) (b : Bool) (κ A : ℝ)
    (D : ℝ) (hD : 0 ≤ D) (Q : Fin N → Fin N → Prop) (hp : F.P.Ok) {Λ₀ : ℝ} (ho : L.Ok F Λ₀) (hN : 2 ≤ N)
    (hβ : BetaRange F.E.β) (hA : 0 ≤ A)
    (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (hu : ∀ z ∈ Icc (F.E.ε N) (scRho N),
      pth_total S Q (Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T')) ≤
        D * (1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * powScale 20000 N) * (charge N / z)) :
    pth_total S Q (pth_pair_cost F L Z U b) ≤
      A * (8 * logScale N) * (D *
        (sStar2 F.E N + N * L.I.h ^ 3 * scTau N * scRho N * powScale 20000 N)) := by
  let X := Z (L.I.from' b)
  let f := fun z => Uw F L b X (yv F L Z U b) κ z (Icc L.I.b L.T')
  let G := sStar2 F.E N + N * L.I.h ^ 3 * scTau N * scRho N * powScale 20000 N
  have hh : 0 ≤ L.I.h := (sub_nonneg.mpr ho.order).trans ho.len
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hn.le _
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg hn.le _
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hP : 0 ≤ powScale 20000 N := Real.rpow_nonneg hn.le _
  have hG : 0 ≤ G := by unfold G sStar2 charge; positivity
  have hm i j : mu F L Z b i j ∈ Icc (0 : ℝ) 1 := cap_mult_unit _ _ hp i j
  have hk i j : S7.mk F L Z b i j ∈ Icc (0 : ℝ) 1 := pi_mark_unit _ _ hp _ ho.em_mem i j
  have hshell (z : ℝ) (hz : z ∈ shells F.E N) : pth_total S Q (f z) ≤ D * G := by
    have hzr := pth_work_shell_range F hN hβ z hz
    refine (hu z hzr).trans ?_
    calc
      _ = D * ((1 + N * L.I.h ^ 3 * (N * scTau N * z ^ 2) * powScale 20000 N) * (charge N / z)) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pth_third_cost_shell hN F.E L.I.h z hh hzr) hD
  change pth_total S Q _ ≤ A * (8 * logScale N) * (D * G)
  calc
    _ ≤ pth_total S Q (fun i j => A * ∑ z ∈ shells F.E N, f z i j) := by
      refine pth_total_mono S Q _ _ fun i hi j hj hij _ => ?_
      have hweight : mu F L Z b i j * S7.mk F L Z b i j ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hm i j).2 (hk i j).1).trans
          (by simpa only [one_mul] using (hk i j).2)
      exact (mul_le_of_le_one_left (abs_nonneg _) hweight).trans (hw i hi j hj hij)
    _ = A * ∑ z ∈ shells F.E N, pth_total S Q (f z) := by
      rw [pth_total_mul, pth_total_sum S Q _ f]
    _ ≤ A * ∑ _z ∈ shells F.E N, D * G :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshell) hA
    _ = A * ((shells F.E N).card : ℝ) * (D * G) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pth_compare_card F hN hβ) hA) (mul_nonneg hD hG)

end ChaosF.Proofs
