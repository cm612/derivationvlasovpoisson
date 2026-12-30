module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatErrB
public import ChaosF.Section7.Proofs.ErrLeDvv
public import ChaosF.Section4.Proofs.PointwiseContinuity
public import ChaosF.Section6.Proofs.LogLip

/-! # hat_error (D) piece: the mean-field difference `E(x^a_i) - E(x^s_i)` (see hatbrief, job H4) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6
open ChaosF.Proofs

/-- (D) The mean field along the two references differs by `2 C h² δ_i` on the step. -/
theorem hte_mean {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) {pad Cf cf : ℝ}
    (hE : F.E.Good pad Cf cf) (hsol : F.E.Solution Z) (hI : L.I.InTime F.E.T) (hh : 0 < L.I.h) (hlen : L.I.b - L.I.a ≤ L.I.h) (i : Fin N) (back : Bool) :
    ∫ u in L.I.a..L.I.b, ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖ ≤
      2 * Cf * L.I.h ^ 2 * dvv F L Z i := by
  have hp := hE.data.pad_pos
  have hC := hE.data.C_pos
  have ha := hI.start
  have hab := hI.order
  have hb := hI.stop
  have hwin : ∀ u ∈ Icc L.I.a L.I.b, u ∈ paddedWindow F.E.T pad := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hdv := step_dvv_ge F L Z pad Cf cf hE hsol ha hab hb i
  -- each reference is within `h δ_i` of the physical path at every time of the step
  have hpos (b' : Bool) (u : ℝ) (hu : u ∈ Icc L.I.a L.I.b) :
      ‖(Z u i).1 - (L.I.ref F.E Z b' u i).1‖ ≤ L.I.h * dvv F L Z i := by
    have e : (Z u i).1 - (L.I.ref F.E Z b' u i).1 = L.I.h • (L.I.dev F.E Z b' u i).1 := by
      unfold Step.dev
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (hdv b' u hu)) hh.le
  have hpt : ∀ u ∈ Icc L.I.a L.I.b, ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖ ≤
      Cf * (2 * L.I.h * dvv F L Z i) := by
    intro u hu
    have hlip := dns_E_lip hE.data (hwin u hu) (F.path L.I.a (Z L.I.a) i u).1
      (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1
    have hx : ‖(F.path L.I.a (Z L.I.a) i u).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖ ≤
        2 * L.I.h * dvv F L Z i := by
      have h1 := hpos false u hu
      have h2 := hpos back u hu
      have e : (F.path L.I.a (Z L.I.a) i u).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1 =
          ((Z u i).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1) -
            ((Z u i).1 - (F.path L.I.a (Z L.I.a) i u).1) := by abel
      have h1' : ‖(Z u i).1 - (F.path L.I.a (Z L.I.a) i u).1‖ ≤ L.I.h * dvv F L Z i := h1
      have h2' : ‖(Z u i).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖ ≤ L.I.h * dvv F L Z i := h2
      rw [e]
      have := norm_sub_le ((Z u i).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1)
        ((Z u i).1 - (F.path L.I.a (Z L.I.a) i u).1)
      linarith
    calc _ ≤ Cf * ‖(F.path L.I.a (Z L.I.a) i u).1 - (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖ := hlip
      _ ≤ Cf * (2 * L.I.h * dvv F L Z i) := mul_le_mul_of_nonneg_left hx hC.le
  have hcont : ContinuousOn (fun u => ‖ChaosF.E F.E.f u (F.path L.I.a (Z L.I.a) i u).1 -
        ChaosF.E F.E.f u (F.path (L.I.from' back) (Z (L.I.from' back)) i u).1‖) (Icc L.I.a L.I.b) :=
    ((pointwise_field_cont hE L.I hI false Z i).sub
      (pointwise_field_cont hE L.I hI back Z i)).norm
  have hK : 0 ≤ Cf * (2 * L.I.h * dvv F L Z i) :=
    mul_nonneg hC.le (mul_nonneg (mul_nonneg zero_le_two hh.le) (hte_dvv_nonneg F L Z i))
  calc _ ≤ ∫ u in L.I.a..L.I.b, Cf * (2 * L.I.h * dvv F L Z i) :=
        intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
          intervalIntegrable_const hpt
    _ = (L.I.b - L.I.a) * (Cf * (2 * L.I.h * dvv F L Z i)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ L.I.h * (Cf * (2 * L.I.h * dvv F L Z i)) := mul_le_mul_of_nonneg_right hlen hK
    _ = 2 * Cf * L.I.h ^ 2 * dvv F L Z i := by ring

end S7

end ChaosF
