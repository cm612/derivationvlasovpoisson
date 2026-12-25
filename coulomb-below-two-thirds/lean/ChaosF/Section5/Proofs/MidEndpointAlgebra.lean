module
public import ChaosF.Section5.Proofs.MidLinearExchangeRoot
public import ChaosF.Section5.Proofs.BackTransfer
public import ChaosF.Section5.Proofs.CentralCubeClips
public import ChaosF.Section5.Proofs.WeightedPieceScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

/-- Use the same receiving convention at both ends, with no
dependence on the component labels or omission allowance. -/
noncomputable def midRecv {N : ℕ} (I : Step N) (E : Env) (back : Bool) : Phase→Phase→Phase :=
  if back then recvBack I E else fun _ s=>s

theorem mid_recv_valid {N : ℕ} (I : Step N) (E : Env) (back : Bool) {CM : ℝ} (hCM : 1≤CM)
    (hback : IsRecv CM (recvBack I E)) : IsRecv CM (midRecv I E back) := by
  cases back
  · refine ⟨measurable_snd,fun z=>⟨fun _ _=>rfl,fun _ _=>rfl⟩,?_⟩
    intro z s
    exact le_mul_of_one_le_left (norm_nonneg _) hCM
  · exact hback

theorem mid_clipN_isClip {ell ts : ℝ} (hell : 0<ell) (hts : 0≤ts) : IsClip ell ts (clipN ell ts) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold clipN
    exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      (measurable_id.prodMk measurable_const) measurable_const
  · intro u hu; rw [clipN,if_pos (hu.trans (le_max_right _ _))]
  · intro u
    unfold clipN
    split
    · rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    · rw [Prod.norm_def,norm_zero,Real.norm_of_nonneg hell.le,max_eq_right hell.le]
      exact (le_max_left _ _).trans (le_of_lt (lt_of_not_ge ‹¬‖u‖≤max ell ts›))
  · intro u
    unfold clipN
    split
    · rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
      exact ‹‖u‖≤max ell ts›.trans (max_le (by linarith) (by linarith))
    · rw [Prod.norm_def,norm_zero,Real.norm_of_nonneg hell.le,max_eq_right hell.le]
      linarith

theorem mid_forward_imp {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (Z : ℝ→Config N) (i k : Fin N) :
    endImp I E false (fin I E Z false i) (fin I E Z false k)=I.imp E Z false i k := by
  have ha := RepulsiveChaos.stop_padded hE.data.toRepulsive (show I.a∈Icc 0 E.T from ⟨ht.start,ht.order.trans ht.stop⟩)
  have hb := RepulsiveChaos.stop_padded hE.data.toRepulsive (show I.b∈Icc 0 E.T from ⟨ht.start.trans ht.order,ht.stop⟩)
  have hcomp (u : ℝ) (hu : u∈Icc I.a I.b) (j : Fin N) :
      E.φ u I.b (fin I E Z false j)=I.ref E Z false u j := by
    have hu' := RepulsiveChaos.stop_padded hE.data.toRepulsive (show u∈Icc 0 E.T from ⟨ht.start.trans hu.1,hu.2.trans ht.stop⟩)
    simpa only [fin,Step.ref,Step.from',Bool.false_eq_true,if_false,Env.bar] using hE.flow.comp u hu' I.b hb I.a ha (Z I.a j)
  unfold endImp Step.imp Step.from' Step.to'
  simp only [Bool.false_eq_true,if_false]
  unfold impulseVec
  congr 1 <;> apply intervalIntegral.integral_congr <;> intro u hu <;>
    rw [uIcc_of_le ht.order] at hu <;> dsimp only <;> rw [hcomp u hu i,hcomp u hu k]

theorem mid_forward_error {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (Z : ℝ→Config N) (i : Fin N) :
    ‖I.dev E Z false I.b i-∑ k∈univ.erase i,coefA I E false (midRecv I E false) (fin I E Z false) i k‖=I.err E Z false i := by
  unfold Step.err
  have he : (∑ k∈univ.erase i,coefA I E false (midRecv I E false) (fin I E Z false) i k)=
        ∑ k∈univ.erase i,I.imp E Z false i k := by
    apply sum_congr rfl
    intro k hk
    simp only [coefA,if_neg (mem_erase.mp hk).1,midRecv,Bool.false_eq_true,if_false]
    exact mid_forward_imp I E hE ht Z i k
  rw [he]
  rfl

theorem mid_noncentral_gain {N : ℕ} (hN : 2≤N) (Q : Piece) (hnc : ¬Q.Central N) :
    scH N*scTau N^3*Q.r/Q.ar N^2≤(N:ℝ)^(-(eta/200))*(likelihoodScale N*scH N) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hh : 0≤scH N := (Real.rpow_pos_of_pos hn _).le
  have hq : Q.Qr N≤(N:ℝ)^(-(eta/200)) := le_of_lt (lt_of_not_ge hnc)
  have he : scH N*scTau N^3*Q.r/Q.ar N^2=(likelihoodScale N*scH N)*Q.Qr N := by
    unfold Piece.Qr
    by_cases hq : Q.ar N=0
    · simp [hq]
    · field_simp
  rw [he]
  exact (mul_le_mul_of_nonneg_left hq (mul_nonneg hp.le hh)).trans_eq (by ring)

end ChaosF.Proofs
