module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Setting.Sanity

@[expose] public section

namespace ChaosF.S7

open MeasureTheory S6

private theorem reverse_rel {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.rel s Z j i t = -F.rel s Z i j t := by
  unfold Pred.rel
  abel

private theorem reverse_coef {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.coef s Z j i t = -F.coef s Z i j t := by
  unfold Pred.coef
  rw [reverse_rel]
  simp only [Prod.snd_neg,norm_neg,← smul_neg]
  congr 1
  abel

private theorem reverse_dz {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.dz s Z j i t = -F.dz s Z i j t := by
  unfold Pred.dz
  abel

private theorem fineK_odd {N : ℕ} {F : Pred} {Bs : ℕ → ℝ} (hF : F.Ok N Bs) (x : Pos) :
    fineK F.E F.Kt N (-x) = -fineK F.E F.Kt N x := by
  obtain ⟨g,hg⟩ := hF.smoothed.radial
  unfold fineK Env.K
  rw [coreForce_neg,hg (-x),hg x,norm_neg,smul_neg]
  abel

private theorem reverse_workAt {N : ℕ} {F : Pred} {Bs : ℕ → ℝ} (hF : F.Ok N Bs)
    (s : ℝ) (Z : Config N) (x : ℝ → Pos) (J : Set ℝ) (i j : Fin N) :
    F.workAt s Z (fun t => -x t) J j i = F.workAt s Z x J i j := by
  simp only [Pred.workAt,fineK_odd hF,reverse_coef F s Z i j,inner_neg_left,inner_neg_right,neg_neg]

private theorem twice_erase_comm {N : ℕ} (i j : Fin N) :
    (Finset.univ.erase j).erase i = (Finset.univ.erase i).erase j := by
  ext k
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  exact and_comm

private theorem reverse_mult {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.mult s Z j i = F.mult s Z i j := by
  unfold Pred.mult
  rw [twice_erase_comm i j]
  exact Finset.prod_congr rfl (fun _ _ => mul_comm _ _)

private theorem reverse_mark {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (Em : ℝ → ℝ) (i j : Fin N) :
    F.mark s Z Em j i = F.mark s Z Em i j := by
  unfold Pred.mark
  rw [twice_erase_comm i j]
  exact Finset.prod_congr rfl (fun _ _ => mul_comm _ _)

/-- The signed increment depends on the unordered pair, even when the
matching happens to enumerate the labels in the opposite order. -/
theorem signed_incr_reverse {N : ℕ} {F : Pred} {Bs : ℕ → ℝ} (hF : F.Ok N Bs)
    (L : Restart N) (χ : ℝ → ℝ) (Zh Z : Config N) (i j : Fin N) :
    incr F L χ Zh Z j i = incr F L χ Zh Z i j := by
  have hy (t : ℝ) : ypos F L false Z j i t = -ypos F L false Z i j t := by
    simp only [ypos,reverse_dz F (L.I.from' false) Z i j,Prod.fst_neg]
  have hq (t : ℝ) : Qhat F L χ Zh Z j i t = -Qhat F L χ Zh Z i j t := by
    unfold Qhat dzQ
    abel
  have hy' : ypos F L false Z j i = fun t => -ypos F L false Z i j t := funext hy
  unfold incr
  simp only [reverse_mult (i := i) (j := j),reverse_mark (i := i) (j := j),hy,hy',hq,← neg_add,
    reverse_workAt hF]

theorem signed_cand_reverse {N : ℕ} (F : Pred) (L : Restart N) (A : ℝ)
    (Z : Config N) (i j : Fin N) :
    SufVisit F L A Z j i ↔ SufVisit F L A Z i j := by
  unfold SufVisit Pred.Cand
  simp only [reverse_rel (i := i) (j := j),Prod.fst_neg,Prod.snd_neg,norm_neg,ne_comm]

end ChaosF.S7
