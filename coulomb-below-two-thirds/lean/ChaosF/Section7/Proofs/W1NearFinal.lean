module
public import ChaosF.Section7.Proofs.W1NearFinalCore
public import ChaosF.Section7.Proofs.ArrVisitsTest
public import ChaosF.Section7.Proofs.ArrTubesTest
public import ChaosF.Section7.Proofs.ArrTubeInput
public import ChaosF.Section7.Proofs.ArrMonotone

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- Exact frozen near_sum, with all probability inputs supplied by
their independently proved modules. -/
theorem w1_near_sum_proof (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1≤κ) (ha : 0<a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S =>
      ∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),w1NearSum F L back Z S S₀ κ z≤
        Λ₁*(L.nn*scTau L.nn^3*L.sq) :=
  w1_near_sum_from_tests P hP Bs T pad Cf cf κ a hκ ha
    (arr_visits_test P hP Bs T pad Cf cf κ (a+1+1+1) hκ (by linarith))
    (arr_tubes_test P hP Bs T pad Cf cf κ (a+1+1+1) hκ (by linarith))
    (arr_position_box T pad Cf cf (a+1+1+1) (by linarith) P Bs)
    (fun hh hab h=>arr_visits_mono hh hab h)
    (fun hh hab h=>arr_tubes_mono hh hab h)

end ChaosF.Proofs
