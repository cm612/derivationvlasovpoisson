module
public import ChaosF.Section7.Proofs.W1HatVisitTube
public import ChaosF.Section7.Proofs.W1HatEncEvent
public import ChaosF.Section7.Proofs.W1HatTubeFromTests

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical

/-- Deterministic geometric implication on the actual translated
fine test, with the exceptional set independent of the retained list. -/
theorem w1_hat_enc_on (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a Cl : ℝ)
    (ml : ℕ) (Ct : ℝ) (mt : ℕ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ _ _ _ S=>
         (∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),∀ i∈S,∀ j∈S,
          Fine F L false Z Y κ z (Icc L.I.b L.T') i j→
            ∃ t∈Icc F.α F.θ,‖(F.rel L.I.a Z i j t).1‖≤20*scRf L.nn) ∧
         ∀ i j t,‖Y i j t‖=‖Y j i t‖) := by
  obtain ⟨C,hC,m,n,H⟩ := w1_hat_enc_event P hP Bs T pad Cf cf κ χ hχ hκ a ha
  refine ⟨C,1,hC,one_pos,m,n,?_⟩
  intro F N L hN hF ho
  obtain ⟨G,hG,hgood,Gh,hGh,hprob,hconf⟩ := H F N L hN hF ⟨_,ho⟩
  refine ⟨G,hG,?_,Gh,hGh,hprob,hconf⟩
  intro p hp
  dsimp only
  intro S₀ _ _
  obtain ⟨O,hO,hret⟩ := hgood p hp
  refine ⟨O,hO,?_⟩
  intro S hS
  exact ⟨fun z hz i hi j hj hf=>hret z hz i (mem_sdiff.mp (hS hi)).2 j (mem_sdiff.mp (hS hj)).2 hf,
    w1_hat_y_norm_symm F L χ p.1 (shift p.1 p.2)⟩

/-- Monotonicity of the translated tube data in its output budget. -/
theorem w1_hat_tube_mono {N : ℕ} {F : Pred} {L : Restart N} {Z : Config N}
    {Y : Fin N→Fin N→ℝ→Pos} {κ A B : ℝ} {S : Finset (Fin N)}
    (hAB : A≤B) (h : W1HatTubeData F L false Z Y κ A S) :
    W1HatTubeData F L false Z Y κ B S := by
  obtain ⟨S',hSS',hc⟩ := h.coarse
  refine ⟨⟨S',hSS',arr_coarse_mono hAB hc⟩,h.box,h.spd,h.adj,?_⟩
  intro z hz y hy u hu W hW
  have hy₀ : 0≤y := (show 0≤scRf N by unfold scRf powScale; positivity).trans hy.1
  have hV := arr_tube_vol_nonneg (N := N) hy₀ u
  have ht : 0≤scTau N := by unfold scTau powScale; positivity
  obtain ⟨h₁,h₂⟩ := h.count z hz y hy u hu W hW
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hAB (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right hAB (by positivity))⟩

/-- The entire translated tube interface required by partner,
repeated and exterior sums. Physical occupation and position
tests are pulled back, not reproved on fictitious independent marks. -/
theorem w1_hat_tube_ready (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a Cl : ℝ)
    (ml : ℕ) (Ct : ℝ) (mt : ℕ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ _ S=>W1HatTubeData F L false Z Y κ A S ∧
        ∀ i j t,‖Y i j t‖=‖Y j i t‖) := by
  have hVT := w1_hat_visit_tube P hP Bs T pad Cf cf κ (a+1+1) Cl ml Ct mt hκ (by linarith) χ hχ
  have hOrd := w1_hat_pull_onarray P hP Bs T pad Cf cf (a+1+1) Cl ml Ct mt χ _
    (arr_tube_data P hP Bs T pad Cf cf κ (2*(a+1+1)) hκ (by linarith))
  have he := w1_hat_enc_on P hP Bs T pad Cf cf κ (a+1) Cl ml Ct mt χ hχ hκ (by linarith)
  refine w1_hat_raise (w1_hat_collect (w1_hat_collect hOrd hVT) he) 0 0 0 0 (by norm_num) ?_
  intro N _ F L Z Y Λ A B c S₀ S hF ho hs ha hab _ h
  obtain ⟨⟨U,hU,_,_,⟨X,hX,_,_,hO⟩,V,hV,_,_,hVT⟩,D,hD,_,_,henc,hsym⟩ := h
  exact ⟨w1_hat_tube_data_from_tests F L Z Y κ X V B S hF.two
    (hX.2.trans (hU.2.trans hab)) (hV.2.trans (hU.2.trans hab)) hO hVT.2 henc,hsym⟩

end ChaosF.Proofs
