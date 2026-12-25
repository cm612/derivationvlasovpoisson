module
public import ChaosF.Section7.Proofs.W1HatPositiveClass
public import ChaosF.Section7.Proofs.W1HatRepeatEvent
public import ChaosF.Section7.Proofs.W1HatOn

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7

/-- The two repeated-source tests use their exact ordinary weighted
majorants and the translated positive tuple theorem. -/
theorem w1_hat_rep_event (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a Cl : ℝ) (ml : ℕ) (Ct : ℝ) (mt : ℕ) (hκ : 1≤κ) (ha : 0<a)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (j : Fin 3) (hj : j≠2) :
    w1HatOn P Bs T pad Cf cf χ a Cl ml Ct mt
      (fun F L Z Y _ A _ _ S=>w1_hat_RepTest F L false Z Y κ A S j) := by
  obtain ⟨C,hC,N₁,hpos⟩ := arr_rep_pos P hP Bs T pad Cf cf
  obtain ⟨A,hA,m,N₂,htest⟩ := w1_hat_positive_test P hP Bs T pad Cf cf κ a hκ ha 1 χ hχ
  refine ⟨A+C,1,add_pos hA hC,one_pos,m+10,N₁+N₂,?_⟩
  intro F N L hn hF hOut
  have hg := hpos F N L false (by omega) hF ⟨_,hOut.1⟩ j hj
  obtain ⟨G,hG,hgood,Gh,hGh,hGhb,hconf⟩ := htest F N L (by omega) hF ⟨_,hOut⟩ _ _ hg
  refine ⟨G,hG,?_,Gh,hGh,hGhb,hconf⟩
  intro p hp
  dsimp only
  intro S₀ _ _
  obtain ⟨O,hO,ht⟩ := hgood p hp
  have hl := st_logScale_one hF.two
  have hp₀ : 0≤likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA' : A*logScale N^m≤(A+C)*logScale N^(m+10) :=
    mul_le_mul (le_add_of_nonneg_right hC.le) (pow_le_pow_right₀ hl (by omega)) (by positivity) (by positivity)
  have hC' : C*logScale N^10≤(A+C)*logScale N^(m+10) :=
    mul_le_mul (le_add_of_nonneg_left hA.le) (pow_le_pow_right₀ hl (by omega)) (by positivity) (by positivity)
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right hA' hp₀),?_⟩
  intro S hS
  exact ⟨O,fun _ hi=>(Finset.mem_sdiff.mp (hS hi)).2,_,⟨by positivity,hA'⟩,_,⟨by positivity,hC'⟩,ht⟩

end ChaosF.Proofs
