module

public import ChaosF.Section7.Proofs.ArrPositiveTest
public import ChaosF.Section7.Proofs.ArrRepeatSetup
public import ChaosF.Section7.Proofs.OutORepeatMean
public import ChaosF.Section7.Proofs.ArrRepeatMeas
public import ChaosF.Section7.Proofs.OutORepeatShift

public import ChaosF.Section7.Proofs.OutORepeatEvent
public import ChaosF.Section7.Proofs.OutOHatRepeatPos
public import ChaosF.Section7.Proofs.HatTestsPairWeights

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

def out_o_hat_RepTest {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ A : ℝ) (S : Finset (Fin N)) (j : Fin 3) : Prop :=
  ∃ (D : Finset (Fin N)), (∀ i ∈ S, i ∉ D) ∧ ∃ C ∈ Ioc 0 A, ∃ B ∈ Ioc 0 A,
    out_o_hat_PositiveTest F L Z y D κ C (out_o_rep_weight F L false j) (B*out_o_rep_mass L)

theorem out_o_hat_rep_event (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) (j : Fin 3) (hj : j ≠ 2) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ A _ _ S =>
      (∀ z i k, Ww F L false Z y κ z (Icc L.I.b L.T') i k =
        Ww F L false Z y κ z (Icc L.I.b L.T') k i) ∧ out_o_hat_RepTest F L Z y κ A S j := by
  intro Cl ml Ct mt
  obtain ⟨C,hC,n₁,hpos⟩ := out_o_rep_pos P hP Bs T pad Cf cf
  obtain ⟨A,hA,m,n₂,htest⟩ := out_o_hat_positive_test P hP Bs T pad Cf cf κ a χ hχ hκ ha 1
  refine ⟨A+C,1,add_pos hA hC,one_pos,m+10,n₁+n₂,?_⟩
  intro F N L hN h hok
  have hg := hpos F N L false (by omega) h ⟨_,hok.1⟩ j hj
  refine arr_hat_mono (htest F N L (by omega) h ⟨_,hok⟩ _ _ hg) ?_
  intro Zh ξ hv Z S₀ _ _
  obtain ⟨O,hO,ht⟩ := hv
  have hl := st_logScale_one h.two
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA' : A*logScale N^m ≤ (A+C)*logScale N^(m+10) :=
    mul_le_mul (le_add_of_nonneg_right hC.le) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by positivity)
  have hC' : C*logScale N^10 ≤ (A+C)*logScale N^(m+10) :=
    mul_le_mul (le_add_of_nonneg_left hA.le) (pow_le_pow_right₀ hl (by omega))
      (by positivity) (by positivity)
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right hA' hp),?_⟩
  intro S hS
  refine ⟨?_,O,fun _ hi => (Finset.mem_sdiff.mp (hS hi)).2,_,⟨by positivity,hA'⟩,
    _,⟨by positivity,hC'⟩,ht⟩
  intro z i k
  unfold Ww
  exact if_congr (hat_tests_fine_symm L χ Zh Z κ z i k _) rfl rfl

end ChaosF.Proofs
