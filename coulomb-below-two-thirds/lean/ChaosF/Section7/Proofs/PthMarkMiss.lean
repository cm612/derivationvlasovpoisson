module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.PointwiseDev
public import ChaosF.Section6.Proofs.PairCapKernel

/-! # The force difference for a source separated by at least one step length -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ}

theorem pth_mark_zero (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hχ : RadialCutoff χ)
    (b : Bool) (i j : Fin N)
    (hsep : ∀ u ∈ Icc L.I.a L.I.b, scD N ≤
      ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖) :
    (∫ u in L.I.a..L.I.b, charge N * ‖radialForce χ (F.E.K N) (scD N / 4)
      ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖) = 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hD : 0 < scD N := Real.rpow_pos_of_pos hn _
  rw [← intervalIntegral.integral_zero (a := L.I.a) (b := L.I.b)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hu' : u ∈ Icc L.I.a L.I.b := by simpa only [uIcc_of_le ht.order] using hu
  have hratio : 2 ≤ ‖(L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1‖ / (scD N / 4) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hsep u hu'])
  simp only [radialForce, hχ.outer _ hratio, zero_smul, norm_zero, mul_zero]

theorem pth_mark_miss (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T)
    (hh : 0 < L.I.h) (hχ : RadialCutoff χ) (hZ : F.E.Solution Z) (hD : scD N ≤ L.I.h)
    (b : Bool) (i j : Fin N)
    (hsep : ∀ u ∈ Icc L.I.a L.I.b, L.I.h ≤ ‖(Z u i).1 - (Z u j).1‖ ∧
      ∀ back, L.I.h ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u j).1‖) :
    L.I.fdiff F.E Z (F.E.K N) b i j +
      (∫ u in L.I.a..L.I.b, charge N * ‖radialForce χ (F.E.K N) (scD N / 4)
        ((L.I.ref F.E Z b u i).1 - (L.I.ref F.E Z b u j).1)‖) ≤
      L.I.h * (4 * charge N / L.I.h ^ 2) := by
  rw [pth_mark_zero F L Z χ hN ht hχ b i j (fun u hu => hD.trans ((hsep u hu).2 b)), add_zero]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hforce (v : Pos) (hv : L.I.h ≤ ‖v‖) : ‖F.E.K N v‖ ≤ 2 / L.I.h ^ 2 :=
    (cap_core_bound hE.cut hε v).trans (div_le_div_of_nonneg_left (by norm_num)
      (pow_pos hh 2) (pow_le_pow_left₀ hh.le (hv.trans (le_max_right _ _)) 2))
  obtain ⟨hcX, hcY⟩ := pointwise_pair_cont hE hN L.I ht Z hZ b i j
  unfold Step.fdiff
  calc
    _ ≤ ∫ _u in L.I.a..L.I.b, 4 * charge N / L.I.h ^ 2 := by
      refine intervalIntegral.integral_mono_on ht.order
        ((continuousOn_const.mul (hcX.sub hcY).norm).intervalIntegrable_of_Icc ht.order)
        intervalIntegrable_const fun u hu => ?_
      have hx := hforce _ (hsep u hu).1
      have hy := hforce _ ((hsep u hu).2 b)
      calc
        _ ≤ charge N * (2 / L.I.h ^ 2 + 2 / L.I.h ^ 2) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hx hy)) hq
        _ = _ := by ring
    _ = (L.I.b - L.I.a) * (4 * charge N / L.I.h ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht.length (by positivity)

end ChaosF.Proofs
