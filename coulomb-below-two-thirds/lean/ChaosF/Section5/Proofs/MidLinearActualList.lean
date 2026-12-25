module
public import ChaosF.Section5.Proofs.MidLinearPoint
public import ChaosF.Section5.Proofs.MidLinearPrepared
public import ChaosF.Section5.Proofs.MidClipSquares
public import ChaosF.Section5.Proofs.MidDiagWeight
public import ChaosF.Section5.Proofs.CentralDefectImpulse

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

theorem mid_actual_clip_eq {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (g : Phase→Phase×ℝ) (w : Config N)
    (ell ts : ℝ) (hg : IsClip ell ts g) (hts : 0≤ts) (i j : Fin N) :
    midClipArray (fun x y=>g (centralImpulse I E back M x y)) w i j=g (coefA I E back M w i j) := by
  by_cases hj : j=i
  · subst j; simp [midClipArray,coefA]
    rw [hg.small 0 (by simpa using hts)]
    rfl
  · simp [midClipArray,coefA,centralImpulse,hj,Ne.symm hj]

theorem mid_actual_clip_row {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (g : Phase→Phase×ℝ) (w : Config N)
    (i : Fin N) :
    (∑ j∈univ.erase i,g (centralImpulse I E back M (w i) (w j)))=coefC g (coefA I E back M w) i := by
  unfold coefC
  apply sum_congr rfl
  intro j hj
  simp [coefA,centralImpulse,(mem_erase.mp hj).1]

set_option maxHeartbeats 400000 in
theorem mid_actual_diag {N : ℕ} (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (g : Phase→Phase×ℝ) (w : Config N)
    (Q : Piece) (A A' Cf CM δ : ℝ) (hg : IsClip Q.ell (tStar N) g)
    (hU : 0≤Q.U N) (hell : 0<Q.ell) (hts : 0≤tStar N)
    (S : Finset (Fin N))
    (hW : ∀ x y,0≤Q.I E N A I.b x y ∧ Q.I E N A I.b x y≤Q.I E N A' I.b x y)
    (hdom : ∀ i∈S,∀ j≠i,‖centralImpulse I E back M (w i) (w j)‖≤coefEnvelope E N Cf CM I.b (w i) (w j) ∧
      coefEnvelope E N Cf CM I.b (w i) (w j)≤Real.sqrt (scH N/likelihoodScale N))
    (hdiag : centralOffSum S (fun i j=>midDiagWeight Q E N A' Cf CM I.b (w i) (w j))≤δ) :
    centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A' I.b (w i) (w j)*‖g (centralImpulse I E back M (w i) (w j))‖)≤δ ∧
    centralOffSum S (fun i j=>Q.U N/Q.ell*Q.I E N A I.b (w i) (w j)*min Q.ell ‖coefA I E back M w i j‖)≤δ := by
  have hW' (i j : Fin N) : 0≤Q.I E N A' I.b (w i) (w j) := (hW _ _).1.trans (hW _ _).2
  constructor
  · apply le_trans _ hdiag
    unfold centralOffSum
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have hv := hdom i hi j (mem_erase.mp hj).1
    have hc := (hg.linear _).trans hv.1
    unfold midDiagWeight
    exact mul_le_mul_of_nonneg_left (le_min (le_min (hc.trans hv.2) (hg.bound _)) hc)
      (mul_nonneg (div_nonneg hU hell.le) (hW' i j))
  · apply le_trans _ hdiag
    unfold centralOffSum
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have hv := hdom i hi j (mem_erase.mp hj).1
    have ha : coefA I E back M w i j=centralImpulse I E back M (w i) (w j) := by simp [coefA,centralImpulse,(mem_erase.mp hj).1]
    dsimp only
    rw [ha]
    have hb := (min_le_right Q.ell _).trans hv.1
    have hb' : min Q.ell ‖centralImpulse I E back M (w i) (w j)‖≤2*(Q.ell+tStar N) :=
      (min_le_left _ _).trans (by linarith)
    unfold midDiagWeight
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hW _ _).2 (div_nonneg hU hell.le))
      (le_min (le_min (hb.trans hv.2) hb') hb) (le_min hell.le (norm_nonneg _))
      (mul_nonneg (div_nonneg hU hell.le) (hW' i j))

end ChaosF.Proofs
