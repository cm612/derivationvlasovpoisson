module

public import ChaosF.Section7.Proofs.ArrHatFixed

/-! # Measurability of a joint visit -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

theorem arr_hat_visit_meas {N : ℕ} {F : Pred} {L : Restart N} {P : Prof} {χ : ℝ → ℝ}
    {Bs : ℕ → ℝ} {T pad Cf cf R : ℝ} (hP : P.Ok) (hχ : RadialCutoff χ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F R)
    (i j : Fin N) (r : ℝ) :
    MeasurableSet {p : arr_hat_Space N | arr_hat_visit F L χ r i j p} := by
  have hA := hat_tests_pair_meas L χ P hP Bs T pad Cf cf hχ h hL i j r
  have hY : Measurable (fun p : arr_hat_Space N => (p.1,shift p.1 p.2)) := by
    unfold shift
    fun_prop
  have he : {p : arr_hat_Space N | arr_hat_visit F L χ r i j p} =
      (fun p : arr_hat_Space N => (p.1,shift p.1 p.2)) ⁻¹'
        {p : Config N × Config N | Fine F L false p.2 (fun i j t =>
          ypos F L false p.2 i j t + if F.mult L.I.a p.2 i j = 0 then 0 else Qhat F L χ p.1 p.2 i j t)
            1 r (Icc L.I.b L.T') i j} := by
    ext p
    simp [arr_hat_visit,arr_hat_y,Fine]
  rw [he]
  exact hY hA

end ChaosF.Proofs
