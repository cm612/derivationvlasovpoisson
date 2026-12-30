module
public import ChaosF.Section7.Proofs.W1HatTubeReady
public import ChaosF.Section7.Proofs.W1HatRepeatEventProof
public import ChaosF.Section7.Proofs.W1HatRepeatedFromEvents
public import ChaosF.Section7.Proofs.ArrRepeatSecond

@[expose] public section
namespace ChaosF.Proofs
open Set Finset S6 S7 Classical

theorem w1_hat_rep_test_mono {N : ℕ} {F : Pred} {L : Restart N} {Z : Config N}
    {Y : Fin N→Fin N→ℝ→Pos} {κ A B : ℝ} {S : Finset (Fin N)} {j : Fin 3}
    (hAB : A≤B) (h : w1_hat_RepTest F L false Z Y κ A S j) :
    w1_hat_RepTest F L false Z Y κ B S j := by
  obtain ⟨D,hD,C,hC,R,hR,hTest⟩ := h
  exact ⟨D,hD,C,⟨hC.1,hC.2.trans hAB⟩,R,⟨hR.1,hR.2.trans hAB⟩,hTest⟩

/-- Exact repeated clause on the translated law. The two repeated
source events vary one fine endpoint at a time. -/
theorem w1_hat_repeated_field (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
        ∑ i∈S,∑ j∈S.erase i,Ww F L false Z Y κ z (Icc L.I.b L.T') i j*
          ∑ k∈(S.erase i).erase j,Tw F L false Z (Icc F.α F.θ) i k*
            (bn F L false Z S₀ i k+bn F L false Z S₀ j k)≤
          A*(L.nn*scTau L.nn*(charge L.nn*scTau L.nn+charge L.nn*scTau L.nn*L.I.h/scRf L.nn))) := by
  obtain ⟨n,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  have hd := w1_hat_tube_ready P hP Bs T pad Cf cf κ (a+1+1) Cl ml Ct mt χ hχ hκ (by linarith)
  have hp := w1_hat_pull_onarray P hP Bs T pad Cf cf (a+1+1) Cl ml Ct mt χ _
    (arr_step_degree P Bs T pad Cf cf (2*(a+1+1)))
  have he := w1_hat_rep_event P hP Bs T pad Cf cf κ (a+1+1) Cl ml Ct mt hκ (by linarith) χ hχ
  apply w1_hat_repeated_from_events P Bs T pad Cf cf χ κ a Cl ml Ct mt
  refine w1_hat_raise (w1_hat_collect (w1_hat_collect hd hp)
    (w1_hat_collect (he 0 (by decide)) (he 1 (by decide)))) 0 0 0 n (by norm_num) ?_
  intro N hN F L Z Y Λ A B c S₀ S hF ho hs ha hab _ h
  obtain ⟨⟨U,hU,_,_,⟨C,hC,_,_,hT,hsym⟩,D,hD,_,_,hdeg⟩,
    V,hV,_,_,⟨M,hM,_,_,h₀⟩,R,hR,_,_,h₁⟩ := h
  have hCB : C≤B := hC.2.trans (hU.2.trans hab)
  have hDB : D≤B := hD.2.trans (hU.2.trans hab)
  refine ⟨hwin N hN F _ hF,?_ ,?_ ,hsym,?_ ,?_⟩
  · exact w1_hat_tube_mono hCB hT
  · exact fun i hi=>(hdeg i hi).trans hDB
  · exact w1_hat_rep_test_mono (hM.2.trans (hV.2.trans hab)) h₀
  · exact w1_hat_rep_test_mono (hR.2.trans (hV.2.trans hab)) h₁

end ChaosF.Proofs
