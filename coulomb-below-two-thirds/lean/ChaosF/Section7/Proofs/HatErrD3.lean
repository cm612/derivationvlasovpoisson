module

public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section4.Proofs.MissContinuous

/-! # hat_error (C) piece: sources outside the list, the exterior force of the reference (see hatbrief, job H4) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- The cut-off of `outForce` at `d` is inactive outside the ball of radius `d/2`. -/
theorem hte_out_far (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ζ : ℝ → ℝ) (ε d : ℝ) (hd : 0 < d) (x : Pos)
    (hx : d / 2 ≤ ‖x‖) : outForce χ ζ ε d x = coreForce ζ ε x := by
  unfold outForce radialForce
  have h2 : (2 : ℝ) ≤ ‖x‖ / (d / 4) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [hχ.outer _ h2, zero_smul, sub_zero]

/-- (C) For a source outside the list, the summand of the reference difference is the miss summand (for both kernels equal to `K_ε` far away). -/
theorem hte_pair_out {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hab : L.I.a ≤ L.I.b) (hd : 0 < L.I.d) (hdd : L.I.d ≤ dPlus L.I.h N)
    (hrr : 0 < rr L) (hr2 : rr L ≤ 2 * dPlus L.I.h N) (back : Bool) (i l : Fin N)
    (hcon : ∀ u ∈ Icc L.I.a L.I.b, L.I.d < ‖(Z u i).1 - (Z u l).1‖)
    (hann : ∀ u ∈ Icc L.I.a L.I.b, dPlus L.I.h N ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1‖) :
    ∫ u in L.I.a..L.I.b, charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel (L.I.from' back) (Z (L.I.from' back)) i l u).1‖ =
      ∫ u in L.I.a..L.I.b, charge N * ‖outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) -
        outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hab] at hu
  have hc := hcon u hu
  have ha := hann u hu
  have e1 : F.E.K N ((Z u i).1 - (Z u l).1) = outForce χ F.E.ζ (F.E.ε N) L.I.d ((Z u i).1 - (Z u l).1) := by
    rw [hte_out_far χ hχ F.E.ζ (F.E.ε N) L.I.d hd _ (by linarith)]
    rfl
  have e2 : outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) =
      F.E.K N ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) := by
    rw [hte_out_far χ hχ F.E.ζ (F.E.ε N) (rr L) hrr _ (by linarith)]
    rfl
  have e3 : outForce χ F.E.ζ (F.E.ε N) L.I.d ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) =
      F.E.K N ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1) := by
    rw [hte_out_far χ hχ F.E.ζ (F.E.ε N) L.I.d hd _ (by linarith)]
    rfl
  show charge N * ‖F.E.K N ((Z u i).1 - (Z u l).1) -
      outForce χ F.E.ζ (F.E.ε N) (rr L) ((L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u l).1)‖ = _
  rw [e1, e2, e3]

end S7

end ChaosF
