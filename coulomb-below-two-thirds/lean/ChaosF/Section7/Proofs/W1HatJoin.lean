module
public import ChaosF.Section7.Proofs.W1HatOn
public import ChaosF.Section7.Proofs.HatTestsPullback
public import ChaosF.Section7.Proofs.CurShiftDensityBounds
public import ChaosF.Section7.Proofs.ArrCollect
public import ChaosF.Section7.Proofs.TutAux

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical

/-- Pull an ordinary OnArray witness to the actual reconstructed
configuration. No retained-list hypothesis is needed beyond the prices and row bound. -/
theorem w1_hat_pull_onarray (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf a Cl : ℝ)
    (ml : ℕ) (Ct : ℝ) (mt : ℕ) (χ : ℝ→ℝ) (Q : arr_Query)
    (hQ : OnArray P Bs T pad Cf cf (2*a) Q) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z _ Λ A c S₀ S=>Q F L false Z Λ A c S₀ S) := by
  obtain ⟨C,c,hC,hc,m,N₁,H⟩ := hQ Cl ml Ct mt
  obtain ⟨_,_,_,_,N₂,hden⟩ := cur_shift_density_bounds P hP Bs T pad Cf cf
  refine ⟨C,c,hC,hc,m,N₁+N₂,?_⟩
  intro F N L hn hF hOut
  obtain ⟨hhat,hprob,hpos,_,_,_,_⟩ := hden F N L.I.a (by omega) hF
  obtain ⟨G,hG,hgood⟩ := H F N L false (by omega) hF hOut.1
  exact hat_tests_pullback L.I.a a P hP Bs T pad Cf cf hF hhat hprob hpos G hG _ hgood

/-- Combine two exact-law retained-list witnesses at their own
constants. Both exceptional sets are chosen before the retained
list, with a single common larger logarithmic budget. -/
theorem w1_hat_collect {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a Cl Ct : ℝ} {ml mt : ℕ} {χ : ℝ→ℝ}
    {Q R : W1HatQuery} (hQ : w1HatOn P Bs T pad Cf cf χ (a+1) Cl ml Ct mt Q)
    (hR : w1HatOn P Bs T pad Cf cf χ (a+1) Cl ml Ct mt R) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y Λ C _ S₀ S=>
        (∃ A∈Ioc 0 C,∃ c>0,Q F L Z Y Λ A c S₀ S) ∧
        (∃ B∈Ioc 0 C,∃ d>0,R F L Z Y Λ B d S₀ S)) := by
  obtain ⟨A,c,hA,hc,m,N₁,H⟩ := hQ
  obtain ⟨B,d,hB,hd,n,N₂,I⟩ := hR
  refine ⟨A+B,min c d,add_pos hA hB,lt_min hc hd,m+n,N₁+N₂,?_⟩
  intro F N L hn hF hOut
  have hp : 1≤likelihoodScale N := (tut_log_le_p N (by have := hF.two; omega)).2
  have hl := st_logScale_one hF.two
  obtain ⟨G,hG,hgood,Gh,hGh,hGhprob,hconf⟩ :=
    current_offgood_and hp (H F N L (by omega) hF hOut) (I F N L (by omega) hF hOut)
  refine ⟨G,hG,?_,Gh,hGh,hGhprob,hconf⟩
  intro p hG'
  dsimp only
  intro S₀ hPr hrow
  obtain ⟨O₁,hO₁,hq⟩ := (hgood p hG').1 S₀ hPr hrow
  obtain ⟨O₂,hO₂,hr⟩ := (hgood p hG').2 S₀ hPr hrow
  let O := O₁∪O₂
  have hcard : (O.card:ℝ)≤O₁.card+O₂.card := by exact_mod_cast card_union_le O₁ O₂
  have hA' : A*logScale N^m≤(A+B)*logScale N^(m+n) :=
    mul_le_mul (le_add_of_nonneg_right hB.le) (pow_le_pow_right₀ hl (by omega)) (by positivity) (by positivity)
  have hB' : B*logScale N^n≤(A+B)*logScale N^(m+n) :=
    mul_le_mul (le_add_of_nonneg_left hA.le) (pow_le_pow_right₀ hl (by omega)) (by positivity) (by positivity)
  refine ⟨O,hcard.trans ((add_le_add hO₁ hO₂).trans ?_),?_⟩
  · calc
      _ ≤ A*logScale N^(m+n)*likelihoodScale N+B*logScale N^(m+n)*likelihoodScale N := by gcongr <;> omega
      _ = _ := by ring
  intro S hS
  have hS₁ : S⊆S₀\O₁ := fun i hi=>mem_sdiff.mpr ⟨(mem_sdiff.mp (hS hi)).1,fun hj=>(mem_sdiff.mp (hS hi)).2 (mem_union_left _ hj)⟩
  have hS₂ : S⊆S₀\O₂ := fun i hi=>mem_sdiff.mpr ⟨(mem_sdiff.mp (hS hi)).1,fun hj=>(mem_sdiff.mp (hS hi)).2 (mem_union_right _ hj)⟩
  refine And.intro ?_ ?_
  · exact ⟨A*logScale N^m,⟨by positivity,hA'⟩,c,hc,hq S hS₁⟩
  · exact ⟨B*logScale N^n,⟨by positivity,hB'⟩,d,hd,hr S hS₂⟩

/-- A global per-retained-subset witness (the form used by W2's
translated visit and tube lemmas) implies its exact hat_tests law. -/
theorem w1_hat_global_to_on {P : Prof} {Bs : ℕ→ℝ} {T pad Cf cf a Cl Ct : ℝ} {ml mt : ℕ} {χ : ℝ→ℝ}
    (Q : ∀ {N : ℕ},Pred→Restart N→Config N→(Fin N→Fin N→ℝ→Pos)→ℝ→Finset (Fin N)→Prop)
    (hQ : ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→OutRestart P F L (Cl*logScale N^ml)→
      F.OffGood N L.I.a a fun Zh ξ=>
        let Z:=shift Zh ξ
        let Y:=w1HatY F L χ Zh Z
        ∃ O : Finset (Fin N),(O.card:ℝ)≤C*logScale N^m*likelihoodScale N∧
          ∀ S⊆Oᶜ,Q F L Z Y (C*logScale N^m) S) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt (fun F L Z Y _ A _ _ S=>Q F L Z Y A S) := by
  obtain ⟨C,hC,m,N₀,H⟩ := hQ
  refine ⟨C,1,hC,one_pos,m,N₀,?_⟩
  intro F N L hn hF hOut
  obtain ⟨G,hG,hgood,Gh,hGh,hGhprob,hconf⟩ := H F N L hn hF hOut
  refine ⟨G,hG,?_,Gh,hGh,hGhprob,hconf⟩
  intro p hp
  dsimp only
  intro S₀ _ _
  obtain ⟨O,hO,hret⟩ := hgood p hp
  exact ⟨O,hO,fun S hS=>hret S (fun i hi=>Finset.mem_compl.mpr (mem_sdiff.mp (hS hi)).2)⟩

end ChaosF.Proofs
