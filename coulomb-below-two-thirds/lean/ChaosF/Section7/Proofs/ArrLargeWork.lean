module

public import ChaosF.Section7.Proofs.PthWorkPoint
public import ChaosF.Section7.Proofs.PthWorkSum
public import ChaosF.Section7.Proofs.PthWorkOccupation

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory
open scoped RealInnerProductSpace

/-- On one array, the work is bounded by the sum of its fine-visit weights. -/
theorem arr_large_work {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (i j : Fin N) (b : Bool) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf Λ : ℝ) (hsetup : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hok : L.Ok F Λ) {κ H : ℝ} (hN : 2 ≤ N) (hij : i ≠ j) (hκ : 2 ≤ κ) (hH : 0 ≤ H)
    (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hvel : let s := L.I.from' b
      ∃ V : ℝ → Pos, ContinuousOn V (Icc L.I.b L.T') ∧
        ∀ t ∈ Icc L.I.b L.T', HasDerivWithinAt (yv F L Z U b i j) (V t) (Icc L.I.b L.T') t ∧
          ‖V t - (F.rel s (Z s) i j F.α).2‖ ≤ scBf N / 16)
    (hw : scBf N / 2 ≤ pth_work_speed F L Z i j b)
    (hc : ∀ t ∈ Icc L.I.b L.T', ‖yv F L Z U b i j t‖ ≤ scRho N →
      ‖pth_work_c F L Z i j b t‖ ≤ H * pth_work_speed F L Z i j b) :
    |pairWork F L Z U b i j| ≤ 224 * (2 + max 0 (Bs 0)) * H *
      ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j := by
  classical
  let s := L.I.from' b
  let X := yv F L Z U b i j
  let v := (F.rel s (Z s) i j F.α).2
  let w := pth_work_speed F L Z i j b
  let D := fun z => Uw F L b (Z s) (yv F L Z U b) κ z (Icc L.I.b L.T') i j
  let B := 2 + max 0 (Bs 0)
  let K := 4 * B * H
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) hB) hH
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hfast : 0 < scBf N := Real.rpow_pos_of_pos hNpos _
  have hw' : 0 < w := (half_pos hfast).trans_le hw
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hβ := hsetup.env.beta
  have hz (z : ℝ) (hz : z ∈ shells F.E N) : F.E.ε N ≤ z :=
    (pth_work_shell_range F hN hβ z hz).1
  have hD (z : ℝ) (hm : z ∈ shells F.E N) : 0 ≤ D z := by
    unfold D Uw
    split
    · exact div_nonneg hq (hε.trans_le (hz z hm)).le
    · exact le_rfl
  obtain ⟨V, hV, hd⟩ := hvel
  have hy : ContinuousOn X (Icc L.I.b L.T') := fun t ht => (hd t ht).1.continuousWithinAt
  have hi := pth_work_fn_int F L Z U i j b P Bs T pad Cf cf Λ hsetup hok hε hy
  obtain ⟨G, _, hGn, hGae, hGb⟩ := pth_work_occupation hok.suffix (F.E.ε N) hε v hw'
    (fun t ht => (hd t ht).1) hV (fun t ht => (hd t ht).2.trans
      (show scBf N / 16 ≤ w / 4 by linarith only [hw, hfast]))
  let mass := fun z t => if ‖X t‖ ≤ 2 * z then G t else 0
  have hmass (z : ℝ) (hm : z ∈ shells F.E N) :
      IntervalIntegrable (mass z) volume L.I.b L.T' ∧
      (∀ t ∈ Icc L.I.b L.T', 0 ≤ mass z t) ∧
      (∫ t in L.I.b..L.T', mass z t) ≤ 28 * z / w := by
    obtain ⟨h₁, h₂⟩ := hGb z (hz z hm)
    refine ⟨h₁, ?_, h₂⟩
    intro t ht
    unfold mass
    split
    · exact hGn t ht
    · exact le_rfl
  have hpoint (t : ℝ) (ht : t ∈ Icc L.I.b L.T')
      (hgt : pth_work_profile (F.E.ε N) ‖X t‖ ≤ G t) :
      pth_work_fn F L Z U i j b t = 0 ∨
        ∃ z ∈ shells F.E N, |pth_work_fn F L Z U i j b t| ≤ K * (w / z) * D z * mass z t := by
    by_cases hfar : scRho N ≤ ‖X t‖
    · left
      have hzero := cap_fine_support hsetup.env.cut hsetup.ok.smoothed hε hρ hfar
      simp [pth_work_fn, X, hzero]
    have hnear := le_of_lt (lt_of_not_ge hfar)
    have hρpos := hε.trans_le hρ
    obtain ⟨z, hm, hXz, hzX⟩ := pth_work_shell F hN hβ ‖X t‖ (norm_nonneg _)
      (hnear.trans (by linarith only [hρpos]))
    have hz' := hε.trans_le (hz z hm)
    have hfine : Fine F L b (Z s) (yv F L Z U b) κ z (Icc L.I.b L.T') i j :=
      ⟨hij, hw, t, ht, hXz.trans (mul_le_mul_of_nonneg_right hκ hz'.le)⟩
    have hk : ‖fineK F.E F.Kt N (X t)‖ ≤ 4 * B / z ^ 2 := calc
      _ ≤ B / (max (F.E.ε N) ‖X t‖) ^ 2 :=
        cap_fine_bound hsetup.env.cut hsetup.ok.smoothed hε hρ _
      _ ≤ B / (z / 2) ^ 2 := div_le_div_of_nonneg_left hB (sq_pos_of_pos (half_pos hz'))
        (pow_le_pow_left₀ (half_pos hz').le (by linarith only [hzX]) 2)
      _ = _ := by ring
    have hcoef := hc t ht hnear
    have hG := (pth_work_profile_one (F.E.ε N) ‖X t‖).trans hgt
    right
    refine ⟨z, hm, ?_⟩
    simp only [D, Uw, ite_eq_left hfine, mass, ite_eq_left hXz]
    change |charge N * inner ℝ (fineK F.E F.Kt N (X t)) (pth_work_c F L Z i j b t)| ≤ _
    rw [abs_mul, abs_of_nonneg hq]
    calc
      _ ≤ charge N * ((4 * B / z ^ 2) * (H * w)) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hk hcoef (norm_nonneg _) (div_nonneg (by positivity) (sq_nonneg _)))) hq
      _ = K * (w / z) * (charge N / z) := by dsimp only [K]; ring
      _ ≤ _ := le_mul_of_one_le_right
        (mul_nonneg (mul_nonneg hK (div_nonneg hw'.le hz'.le)) (div_nonneg hq hz'.le)) hG
  have he : ∀ᵐ t ∂volume.restrict (Ioc L.I.b L.T'),
      pth_work_fn F L Z U i j b t = 0 ∨
      ∃ z ∈ shells F.E N, ∃ a : Bool,
        |pth_work_fn F L Z U i j b t - 0| ≤
          K * (w / z) * D z * mass z t := by
    filter_upwards [hGae, ae_restrict_mem measurableSet_Ioc] with t hgt ht
    rcases hpoint t (Ioc_subset_Icc_self ht) hgt.2 with hzero | ⟨z, hz, hbound⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨z, hz, false, by simpa only [sub_zero] using hbound⟩
  have hsum := pth_work_sum _ _ K hok.suffix hK (shells F.E N)
    (fun z hm => hε.trans_le (hz z hm)) (fun _ => w) (fun _ => hw')
    (fun z _ => D z) (fun z hm _ => hD z hm) (fun z _ => mass z) (fun z hm _ => hmass z hm)
    (pth_work_fn F L Z U i j b) (fun _ => 0) hi (integrable_zero _ _ _) he
  rw [pth_work_pair]
  simp only [integral_zero, sub_zero, Fintype.sum_bool] at hsum
  refine hsum.trans_eq ?_
  rw [Finset.sum_add_distrib]
  dsimp only [K, B, D]
  ring

end ChaosF.Proofs
