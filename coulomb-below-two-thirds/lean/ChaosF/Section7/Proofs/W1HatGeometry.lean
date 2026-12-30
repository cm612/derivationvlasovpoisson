module
public import ChaosF.Section7.SignedDefs

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

/-- The exact translated relative predictor used by the frozen hat_tests
statement, including the untranslated zero-multiplier branch. -/
noncomputable def w1HatY {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh Z : Config N) (i j : Fin N) (t : ℝ) : Pos :=
  ypos F L false Z i j t+if F.mult L.I.a Z i j=0 then 0 else Qhat F L χ Zh Z i j t

theorem w1_hat_y_antisymm {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh Z : Config N) (i j : Fin N) (t : ℝ) :
    w1HatY F L χ Zh Z i j t= -w1HatY F L χ Zh Z j i t := by
  have hm : F.mult L.I.a Z i j=F.mult L.I.a Z j i := by
    unfold Pred.mult
    have he : ((Finset.univ : Finset (Fin N)).erase i).erase j =
        ((Finset.univ : Finset (Fin N)).erase j).erase i := by
      ext k
      simp only [Finset.mem_erase,Finset.mem_univ,and_true]
      tauto
    rw [he]
    apply Finset.prod_congr rfl
    intro k hk
    exact mul_comm _ _
  have hy : ypos F L false Z i j t= -ypos F L false Z j i t := by
    simp only [ypos,Pred.dz,Prod.fst_sub,neg_sub]
  have hq : Qhat F L χ Zh Z i j t= -Qhat F L χ Zh Z j i t := by
    simp only [Qhat,dzQ,neg_sub]
  unfold w1HatY
  rw [hm]
  split
  · simpa only [add_zero] using hy
  · rw [hy,hq]; abel

theorem w1_hat_y_norm_symm {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh Z : Config N) (i j : Fin N) (t : ℝ) :
    ‖w1HatY F L χ Zh Z i j t‖=‖w1HatY F L χ Zh Z j i t‖ := by
  rw [w1_hat_y_antisymm F L χ Zh Z i j t,norm_neg]

end ChaosF.Proofs
