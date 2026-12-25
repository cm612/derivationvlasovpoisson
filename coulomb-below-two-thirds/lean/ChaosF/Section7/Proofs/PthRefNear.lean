module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.PointwiseDev
public import ChaosF.Section4.Proofs.RatioGeometry
public import ChaosF.Section6.Proofs.PairCapKernel

/-! # The near-pair force difference is controlled by its dwell price -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

private lemma pth_ref_near_kernel {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ}
    (hε : 0 < ε) (X Y : Pos) (hxy : ‖X - Y‖ ≤ 1 / 2 * max ε ‖Y‖) :
    ‖coreForce ζ ε X - coreForce ζ ε Y‖ ≤ 10 / (max ε ‖Y‖) ^ 2 := by
  let R := max ε ‖Y‖
  let Q := max ε ‖X‖
  have hR : 0 < R := hε.trans_le (le_max_left _ _)
  have hQ : 0 < Q := hε.trans_le (le_max_left _ _)
  have hhalf : R / 2 ≤ Q := by
    rcases le_total ‖Y‖ ε with h | h
    · have heQ : ε ≤ Q := le_max_left _ _
      rw [show R = ε from max_eq_left h]
      linarith
    · have htri := norm_le_insert' Y X
      have hxQ : ‖X‖ ≤ Q := le_max_right _ _
      rw [max_eq_right h] at hxy
      rw [show R = ‖Y‖ from max_eq_right h]
      rw [norm_sub_rev Y X] at htri
      linarith
  change _ ≤ 10 / R ^ 2
  have hbound : 2 / Q ^ 2 ≤ 8 / R ^ 2 := by
    calc
      _ ≤ 2 / (R / 2) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos (half_pos hR) 2)
          (pow_le_pow_left₀ (half_pos hR).le hhalf 2)
      _ = _ := by ring
  calc
    _ ≤ ‖coreForce ζ ε X‖ + ‖coreForce ζ ε Y‖ := norm_sub_le _ _
    _ ≤ 8 / R ^ 2 + 2 / R ^ 2 :=
      add_le_add ((cap_core_bound hζ hε X).trans hbound) (cap_core_bound hζ hε Y)
    _ = _ := by ring

theorem pth_ref_near {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (pad Cf cf : ℝ) (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hZ : F.E.Solution Z) (b : Bool) (i j : Fin N)
    (hrel : ∀ u ∈ Icc L.I.a L.I.b,
      ‖((Z u i).1 - (Z u j).1) - ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖ ≤
        1 / 2 * max (F.E.ε N) ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖)
    (hdw : (∫ v in Icc L.I.a L.I.b,
      charge N / (ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) v) ^ 2) ≤
        16 * L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)) :
    L.I.fdiff F.E Z (F.E.K N) b i j ≤ 160 * L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j) := by
  let ρ := ratioRho L.I F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hρ (u : ℝ) : 0 < ρ u := hε.trans_le (le_max_left _ _)
  have hcρ : ContinuousOn ρ (Icc L.I.a L.I.b) :=
    continuousOn_const.sup (((ratio_path_cont L.I F.E hE ht b _).fst.sub
      (ratio_path_cont L.I F.E hE ht b _).fst).norm)
  have hg : ContinuousOn (fun u => 10 * (charge N / ρ u ^ 2)) (Icc L.I.a L.I.b) :=
    continuousOn_const.mul (continuousOn_const.div (hcρ.pow 2) fun u _ => (pow_pos (hρ u) 2).ne')
  obtain ⟨hcX, hcY⟩ := pointwise_pair_cont hE hN L.I ht Z hZ b i j
  have hle : L.I.fdiff F.E Z (F.E.K N) b i j ≤
      ∫ u in L.I.a..L.I.b, 10 * (charge N / ρ u ^ 2) := by
    unfold Step.fdiff
    refine intervalIntegral.integral_mono_on ht.order
      ((continuousOn_const.mul (hcX.sub hcY).norm).intervalIntegrable_of_Icc ht.order)
      (hg.intervalIntegrable_of_Icc ht.order) fun u hu => ?_
    have hk := pth_ref_near_kernel hE.cut hε ((Z u i).1 - (Z u j).1)
      ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1) (hrel u hu)
    change _ ≤ 10 / ρ u ^ 2 at hk
    calc
      _ ≤ charge N * (10 / ρ u ^ 2) := mul_le_mul_of_nonneg_left hk hq
      _ = _ := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.order,
    ← integral_Icc_eq_integral_Ioc] at hle
  exact hle.trans (by linarith only [mul_le_mul_of_nonneg_left hdw (show (0 : ℝ) ≤ 10 by norm_num)])

end ChaosF.Proofs
