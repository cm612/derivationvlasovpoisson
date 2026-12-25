module
public import ChaosF.Section5.Proofs.CentralDefectImpulse
public import ChaosF.Section5.Proofs.CentralDefectMeas
public import ChaosF.Section5.Proofs.CentralDefectDelete
public import ChaosF.Section5.Proofs.CentralOffSum
public import ChaosF.Section5.Proofs.CentralEdgeFinalHelpers

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical MeasureTheory Set

noncomputable def centralImpulseD {N : ℕ} (Q : Piece) (I : Step N) (E : Env) (back : Bool) (M : Phase→Phase→Phase)
    (x z : Phase) : ℝ := if Q.tc N<‖centralImpulse I E back M x z‖ then
      min 1 (‖centralImpulse I E back M x z‖^2/Q.ell^2) else 0

noncomputable def centralActualKernel {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (I : Step N)
    (E : Env) (back : Bool) (M : Phase→Phase→Phase) (test : Bool) (x y z : Phase) : ℝ :=
  centralSignedKernel χ Q E N I.b test x y (centralImpulse I E back M x z)

theorem central_impulse_D_meas {N : ℕ} (Q : Piece) (I : Step N) (E : Env) (back : Bool) (M : Phase→Phase→Phase)
    (hM : Measurable (Function.uncurry (centralImpulse I E back M))) :
    Measurable (Function.uncurry (centralImpulseD Q I E back M)) := by
  unfold centralImpulseD Function.uncurry
  exact Measurable.ite (measurableSet_lt measurable_const hM.norm)
    (measurable_const.min ((hM.norm.pow_const 2).div_const _)) measurable_const

theorem central_impulse_D_range {N : ℕ} (Q : Piece) (I : Step N) (E : Env) (back : Bool) (M : Phase→Phase→Phase)
    (x z : Phase) : 0≤centralImpulseD Q I E back M x z ∧ centralImpulseD Q I E back M x z≤1 := by
  unfold centralImpulseD
  split
  · exact ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩
  · norm_num

theorem central_impulse_rowD {N : ℕ} (Q : Piece) (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (w : Config N) (i : Fin N) :
    ∑ k∈univ.erase i,centralImpulseD Q I E back M (w i) (w k)=
      rowD (coefA I E back M w) Q.ell (Q.tc N) i := by
  unfold rowD edges
  rw [sum_filter]
  apply sum_congr rfl
  intro k hk
  have hki := (mem_erase.mp hk).1
  simp [centralImpulseD,centralImpulse,edgeD,coefA,hki]
  by_cases hz : Q.tc N<‖M (w i) (endImp I E back (w i) (w k))‖ <;> simp [hz]

theorem central_actual_kernel_meas {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (test : Bool) (hM : Measurable (Function.uncurry (centralImpulse I E back M)))
    (hK : Measurable (fun p : Phase×Phase×Phase=>centralSignedKernel χ Q E N I.b test p.1 p.2.1 p.2.2)) :
    Measurable (fun p : Phase×Phase×Phase=>centralActualKernel χ Q I E back M test p.1 p.2.1 p.2.2) := by
  have hm (F : Phase→Phase→Phase) (hF : Measurable (Function.uncurry F))
      (G : Phase×Phase×Phase→ℝ) (hG : Measurable G) :
      Measurable (fun p : Phase×Phase×Phase=>G (p.1,p.2.1,F p.1 p.2.2)) := by
    have h₁ : Measurable (fun p : Phase×Phase×Phase=>(p.1,p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have h₂ : Measurable (fun p : Phase×Phase×Phase=>F p.1 p.2.2) := hF.comp h₁
    have h₃ : Measurable (fun p : Phase×Phase×Phase=>(p.1,p.2.1,F p.1 p.2.2)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk h₂)
    exact hG.comp h₃
  exact hm _ hM _ hK

theorem central_actual_kernel_bound {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (I : Step N) (E : Env) (back : Bool)
    (M : Phase→Phase→Phase) (test : Bool) (W : Phase→Phase→ℝ)
    (h : ∀ x y a,|centralSignedKernel χ Q E N I.b test x y a|≤4*W x y*(min 1 (‖a‖^2/Q.ell^2)))
    (x y z : Phase) :
    |centralActualKernel χ Q I E back M test x y z|≤4*W x y*centralImpulseD Q I E back M x z := by
  unfold centralActualKernel centralImpulseD
  by_cases hz : Q.tc N<‖centralImpulse I E back M x z‖
  · rw [if_pos hz]; exact h _ _ _
  · simp [centralSignedKernel,hz]

theorem central_actual_theta_total {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (Q : Piece) (I : Step N)
    (E : Env) (back : Bool) (M : Phase→Phase→Phase) (w : Config N) (S : Finset (Fin N))
    (hell : 0<Q.ell) (htc : Q.tc N≤Q.ell) :
    centralFullTotal (centralActualKernel χ Q I E back M false) S w=
      ∑ i∈S,∑ j∈S.erase i,Q.P E N I.b (w i) (w j)*coefC (theta χ Q.ell) (coefA I E back M w) i := by
  unfold centralFullTotal
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold coefC
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hki := (mem_erase.mp hk).1
  unfold centralActualKernel centralSignedKernel centralImpulse
  simp only [coefA,if_neg hki,Bool.false_eq_true,ite_false]
  by_cases ha : Q.tc N<‖M (w i) (endImp I E back (w i) (w k))‖
  · rw [if_pos ha]
  · rw [if_neg ha]
    have hn : ‖Q.ell⁻¹ • M (w i) (endImp I E back (w i) (w k))‖≤1 := by
      rw [central_normal_norm hell]
      exact (div_le_one hell).2 ((le_of_not_gt ha).trans htc)
    rw [theta,central_chic_inner hχ _ hn]; ring

theorem central_actual_defect_total {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (I : Step N)
    (E : Env) (back : Bool) (M : Phase→Phase→Phase) (w : Config N) (S : Finset (Fin N)) :
    centralFullTotal (centralActualKernel χ Q I E back M true) S w=
      ∑ i∈S,∑ j∈S.erase i,∑ k∈edges (coefA I E back M w) (Q.tc N) i,
        trap χ Q.ell (Q.F E N I.b (w i) (w j)) (coefA I E back M w i k) 0 := by
  unfold centralFullTotal
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold edges
  rw [sum_filter]
  apply sum_congr rfl
  intro k hk
  simp [centralActualKernel,centralSignedKernel,centralImpulse,coefA,(mem_erase.mp hk).1]

theorem central_actual_diag_bound {N : ℕ} (χ : ℝ→ℝ) (Q : Piece) (I : Step N)
    (E : Env) (back : Bool) (M : Phase→Phase→Phase) (w : Config N) (S : Finset (Fin N))
    (test : Bool) {A Cf CM B : ℝ} (hell : 0<Q.ell) (hB : 0≤B)
    (hW : ∀ x y,0≤Q.U N*Q.I E N A I.b x y)
    (hK : ∀ x y z,|centralActualKernel χ Q I E back M test x y z|≤B*(Q.U N*Q.I E N A I.b x y)*centralImpulseD Q I E back M x z)
    (hdom : ∀ x z,‖centralImpulse I E back M x z‖≤coefEnvelope E N Cf CM I.b x z) :
    |centralOffSum S (fun i j=>centralActualKernel χ Q I E back M test (w i) (w j) (w j))|≤
      B*∑ i∈S,∑ j∈S.erase i,centralDiagWeight Q E N A Cf CM I.b (w i) (w j) := by
  unfold centralOffSum
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have hji := (mem_erase.mp hj).1
  have hd := hdom (w i) (w j)
  unfold centralDiagWeight
  apply (hK _ _ _).trans
  have he : centralImpulseD Q I E back M (w i) (w j)≤min 1 (coefEnvelope E N Cf CM I.b (w i) (w j)/Q.ell) := by
    have hd' : ‖coefA I E back M w i j‖≤coefEnvelope E N Cf CM I.b (w i) (w j) := by
      simpa [coefA,hji,centralImpulse] using hd
    have hb := central_edge_diag_le (a:=coefA I E back M w) (tc:=Q.tc N) hell hd'
    have he : ballVisitEdge (coefA I E back M w) Q.ell (Q.tc N) i j=centralImpulseD Q I E back M (w i) (w j) := by
      have heq : j∈edges (coefA I E back M w) (Q.tc N) i↔Q.tc N<‖centralImpulse I E back M (w i) (w j)‖ := by
        unfold edges centralImpulse
        rw [mem_filter,mem_erase]
        simp [coefA,hji]
      unfold ballVisitEdge centralImpulseD
      by_cases hz : Q.tc N<‖centralImpulse I E back M (w i) (w j)‖
      · rw [if_pos (heq.mpr hz),if_pos hz]
        simp [edgeD,coefA,hji,centralImpulse]
      · rw [if_neg (fun hh=>hz (heq.mp hh)),if_neg hz]
    rw [he] at hb
    exact hb
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg hB (hW _ _))).trans_eq (by ring)

end ChaosF.Proofs
