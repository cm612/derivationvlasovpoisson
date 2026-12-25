module

public import ChaosF.Section4.Proofs.PointwiseFDiff
public import ChaosF.Section7.Proofs.PthRefFar

/-! # Force difference of two vertices retained at distance above d -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}

theorem pth_mark_secant
    (hE : F.E.Good pad Cf cf) (hN : 2 ≤ N) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    (h : PathData F L Z U χ κ c₀ c Λ₀ Λ Λ₁ m₁ S₀ S)
    (hd : 0 < L.I.d) (hed : F.E.ε N ≤ L.I.d / 4) (hdD : L.I.d ≤ dPlus L.I.h N)
    (hc : (N : ℝ)^(-c₀) ≤ 1/8) (b : Bool) (i j : Fin N) (hi : i ∈ S₀) (hj : j ∈ S₀)
    (hfar : ¬ L.I.near F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) j)) :
    L.I.fdiff F.E Z (F.E.K N) b i j ≤
      8 * L.I.d * L.I.h * L.I.Bker F.E b L.I.d (Z (L.I.from' b) i) (Z (L.I.from' b) j) := by
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hεD := hed.trans ((by linarith : L.I.d/4 ≤ L.I.d).trans hdD)
  refine pointwise_integral_secant hE L.I ht hh hd Z h.sol b i j (F.E.K N)
    (pointwise_core_cont hE.cut hε) (8*L.I.d) ?_
  intro t ht'
  let x := (Z t i).1 - (Z t j).1
  let y := (L.I.ref F.E Z b t i).1 - (L.I.ref F.E Z b t j).1
  have hy : L.I.d ≤ ‖y‖ := hdD.trans (pth_ref_far_sep F L Z b i j hεD hfar t ht')
  have ha := mul_le_mul_of_nonneg_right hc hd.le
  have hxy : ‖x-y‖ ≤ L.I.d/4 :=
    (pointwise_relative_move (E := F.E) L.I Z b t i j).trans
      ((add_le_add (h.list.contact.error i hi t ht' b)
        (h.list.contact.error j hj t ht' b)).trans (by linarith))
  refine (pointwise_far_secant hE.cut hε hd hed x y hy hxy).trans ?_
  exact (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 32*((max L.I.d ‖y‖)^3)⁻¹)).trans_eq
    (by ring)

end ChaosF.Proofs
