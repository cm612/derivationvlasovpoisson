module
public import ChaosF.Section7.Proofs.W1HatJoin
public import ChaosF.Section7.Proofs.W1HatNearReady
public import ChaosF.Section7.Proofs.W1HatTubeFromTests
public import ChaosF.Section7.Proofs.ArrRepeatSetup

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical

/-- Exact-law version of the common translated Visits and Tubes
fields proved by W2. -/
def w1HatVisitTube (κ : ℝ) : W1HatQuery :=
  fun F L Z Y _ A _ _ S=>Visits F L false Z Y κ A S ∧ Tubes F L false Z Y κ A S

/-- Position, coarse and ordinary tube-window inputs are pulled
back from their already checked ordinary-array proofs. Only
Visits/Tubes require the actual translated predicate. -/
theorem w1_hat_near_inputs (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hVT : w1HatOn P Bs T pad Cf cf χ (a+1) Cl ml Ct mt (w1HatVisitTube κ)) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt (w1HatNearInputs κ) := by
  have hOrd : w1HatOn P Bs T pad Cf cf χ (a+1) Cl ml Ct mt
      (fun F L Z _ _ A _ _ S=>arr_TubeData F L false Z κ A S) :=
    w1_hat_pull_onarray P hP Bs T pad Cf cf (a+1) Cl ml Ct mt χ _
      (arr_tube_data P hP Bs T pad Cf cf κ (2*(a+1)) hκ (by linarith))
  apply w1_hat_raise (w1_hat_collect hVT hOrd) 1 1 0 0 (by norm_num)
  intro N _ F L Z Y Λ A B c S₀ S hF ho hS hA hAB hpoly h
  obtain ⟨⟨V,hV,_,_,hv,ht⟩,O,hO,_,_,hOrd⟩ := h
  obtain ⟨_,hL⟩ := ho
  have hh := (arr_rep_time hF.two hL).1.le
  obtain ⟨S',hSS',hCo⟩ := hOrd.coarse
  exact ⟨w1_hat_visits_mono hh (hV.2.trans hAB) hv,w1_hat_tubes_mono hh (hV.2.trans hAB) ht,
    hOrd.box,S',hSS',arr_coarse_mono (hO.2.trans hAB) hCo⟩

end ChaosF.Proofs
