module
public import ChaosF.Section7.Proofs.CurShiftFrozenGood
public import ChaosF.Section7.Proofs.CurShiftCoarseVisit
public import ChaosF.Section7.Proofs.ArrProbeFineMeas
public import ChaosF.Section7.Proofs.CurShiftPair

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Fine visits in each actual array, with the common fast cutoff.
For the frozen array the receiver displacement tests are imposed
before varying offsets. -/
def curShiftFine (F : Pred) {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (B r : ℝ) (frozen : Bool)
    (p : Config N×(Fin N→Pos)) (i j : Fin N) : Prop :=
  let Z := shift p.1 p.2
  scBf N<‖(F.rel L.I.a Z i j F.α).2‖ ∧
    (if frozen then
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ p.1 i j t‖+L.I.h*‖deriv (Tcur F L χ p.1 i j) t‖≤B) ∧
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ p.1 j i t‖+L.I.h*‖deriv (Tcur F L χ p.1 j i) t‖≤B) ∧
      ∃ t∈Icc L.I.a L.I.b,‖ycur F L χ p.1 Z i j t‖≤2*r
    else ∃ t∈Icc L.I.a L.I.b,‖(F.dz L.I.a Z i j t).1‖≤2*r)

theorem cur_shift_rel_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.rel s Z j i t= -F.rel s Z i j t := by unfold Pred.rel; abel

theorem cur_shift_dz_swap {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) :
    F.dz s Z j i t= -F.dz s Z i j t := by unfold Pred.dz; abel

theorem cur_shift_y_swap {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (Zh Z : Config N)
    (i j : Fin N) (t : ℝ) : ycur F L χ Zh Z j i t= -ycur F L χ Zh Z i j t := by
  unfold ycur
  rw [cur_shift_rel_swap]
  change -(F.rel L.I.a Z i j t).1+Tcur F L χ Zh j i t-Tcur F L χ Zh i j t=_
  abel

theorem cur_shift_fine_symm {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ→ℝ) (B r : ℝ) (frozen : Bool)
    (p : Config N×(Fin N→Pos)) (i j : Fin N) :
    curShiftFine F L χ B r frozen p i j↔curShiftFine F L χ B r frozen p j i := by
  cases frozen
  · simp only [curShiftFine,cur_shift_rel_swap L.I.a (shift p.1 p.2) i j,Prod.snd_neg,norm_neg,
      Bool.false_eq_true,if_false,cur_shift_dz_swap L.I.a (shift p.1 p.2) i j,Prod.fst_neg]
  · simp only [curShiftFine,cur_shift_rel_swap L.I.a (shift p.1 p.2) i j,Prod.snd_neg,norm_neg,
      if_true,cur_shift_y_swap L χ p.1 (shift p.1 p.2) i j]
    tauto

theorem cur_shift_fine_meas {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (B r : ℝ) (frozen : Bool) (i j : Fin N) :
    MeasurableSet {p | curShiftFine F L χ B r frozen p i j} := by
  let Z := fun p : Config N×(Fin N→Pos)=>shift p.1 p.2
  have hZ : Measurable Z := by unfold Z shift; fun_prop
  have hb : L.I.b≤F.θ := hL.suffix.trans hL.stop
  have hfast : MeasurableSet {p : Config N×(Fin N→Pos) | scBf N<‖(F.rel L.I.a (Z p) i j F.α).2‖} :=
    measurableSet_lt measurable_const (((xv_speed_meas L.I.a i j P Bs T pad Cf cf hF).comp hZ).norm)
  cases frozen
  · have H := (arr_probe_fine_meas L.I.a P Bs T pad Cf cf hF L.I.a L.I.b (2*r) le_rfl hb i j).preimage hZ
    have he : {p | curShiftFine F L χ B r false p i j}=
      {p | scBf N<‖(F.rel L.I.a (Z p) i j F.α).2‖}∩Z ⁻¹'
      {Z | scBf N/2≤‖(F.rel L.I.a Z i j F.α).2‖ ∧ ∃ t∈Icc L.I.a L.I.b,‖(F.dz L.I.a Z i j t).1‖≤2*r} := by
      ext p
      have hb : 0<scBf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
      simp only [curShiftFine,ite_false,mem_inter_iff,mem_preimage,mem_setOf_eq,Z]
      constructor
      · rintro ⟨hv,hvis⟩
        exact ⟨hv,by linarith,hvis⟩
      · rintro ⟨hv,_,hvis⟩
        exact ⟨hv,hvis⟩
    rw [he]; exact hfast.inter H
  · have H := cur_frozen_visit_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε i j (2*r)
    have h₁ := (cur_frozen_good_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε i j B).preimage (measurable_fst : Measurable (Prod.fst : Config N×(Fin N→Pos)→Config N))
    have h₂ := (cur_frozen_good_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε j i B).preimage (measurable_fst : Measurable (Prod.fst : Config N×(Fin N→Pos)→Config N))
    have he : {p | curShiftFine F L χ B r true p i j}=
      {p : Config N×(Fin N→Pos) | scBf N<‖(F.rel L.I.a (Z p) i j F.α).2‖ ∧
      ∃ t∈Icc L.I.a L.I.b,‖ycur F L χ p.1 (Z p) i j t‖≤2*r} ∩
      Prod.fst ⁻¹' {Zh | ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤B} ∩
      Prod.fst ⁻¹' {Zh | ∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh j i t‖+L.I.h*‖deriv (Tcur F L χ Zh j i) t‖≤B} := by
      ext p; simp only [curShiftFine,if_true,mem_setOf_eq,mem_inter_iff,mem_preimage,Z]; tauto
    rw [he]; exact (H.inter h₁).inter h₂

/-- The coarse envelope for both visit arrays uses the short
current interval and hatted marks. It depends only on the two
designated coarse marks. -/
theorem cur_shift_fine_coarse {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (χ : ℝ→ℝ) (B r U : ℝ) (hB : 2*B≤scRf N) (hh : 0<L.I.h)
    (hU : 0<U) (hr : r≤scRho N) (hρ : 2*scRho N≤scRf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (p : Config N×(Fin N→Pos)) (hξ : ∀ k,‖p.2 k‖≤1)
    (i j : Fin N) (hi : ‖(p.1 i).2‖≤U) (hj : ‖(p.1 j).2‖≤U)
    (frozen : Bool) (hf : curShiftFine F L χ B r frozen p i j) :
    curCoarseVisit F L (7*scRf N) U Cf (p.1 i) (p.1 j) := by
  let Zh := p.1
  let Z := shift p.1 p.2
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
  have hhit : ∃ t∈Icc L.I.a L.I.b,‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N := by
    cases frozen
    · obtain ⟨_,t,ht,hv⟩ := hf
      have hsub : t∈Icc L.I.a F.θ := ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
      have H := (cap_pred_rel_errors L.I.a Z P Bs T pad Cf cf hF i j t hsub).1
      have H' := (norm_fst_le _).trans (nc_shift_bound L.I.a P Bs T pad Cf cf hF hexp Zh p.2 hξ i j t
        ⟨hL.start.trans ht.1,hsub.2⟩)
      change ‖(F.rel L.I.a Z i j t).1-(F.rel L.I.a Zh i j t).1‖≤_ at H'
      have H1 := norm_sub_le (F.dz L.I.a Z i j t).1 ((F.dz L.I.a Z i j t).1-(F.rel L.I.a Z i j t).1)
      rw [sub_sub_cancel] at H1
      have H2 := norm_sub_le (F.rel L.I.a Z i j t).1 ((F.rel L.I.a Z i j t).1-(F.rel L.I.a Zh i j t).1)
      rw [sub_sub_cancel] at H2
      change ‖(F.dz L.I.a Z i j t).1‖≤2*r at hv
      exact ⟨t,ht,by linarith⟩
    · obtain ⟨_,hi',hj',t,ht,hv⟩ := hf
      have hsub : t∈Icc L.I.a F.θ := ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
      have H := norm_sub_le (Tcur F L χ Zh i j t) (Tcur F L χ Zh j i t)
      have H1 := hi' t ht
      have H2 := hj' t ht
      have hy : ‖Tcur F L χ Zh i j t-Tcur F L χ Zh j i t‖≤scRf N := by
        linarith [mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ Zh i j) t)),mul_nonneg hh.le (norm_nonneg (deriv (Tcur F L χ Zh j i) t))]
      have H3 := norm_sub_le (ycur F L χ Zh Z i j t) (Tcur F L χ Zh i j t-Tcur F L χ Zh j i t)
      have he : ycur F L χ Zh Z i j t-(Tcur F L χ Zh i j t-Tcur F L χ Zh j i t)=(F.rel L.I.a Z i j t).1 := by unfold ycur; abel
      rw [he] at H3
      have H' := (norm_fst_le _).trans (nc_shift_bound L.I.a P Bs T pad Cf cf hF hexp Zh p.2 hξ i j t
        ⟨hL.start.trans ht.1,hsub.2⟩)
      change ‖(F.rel L.I.a Z i j t).1-(F.rel L.I.a Zh i j t).1‖≤_ at H'
      have H4 := norm_sub_le (F.rel L.I.a Z i j t).1 ((F.rel L.I.a Z i j t).1-(F.rel L.I.a Zh i j t).1)
      rw [sub_sub_cancel] at H4
      change ‖ycur F L χ Zh Z i j t‖≤2*r at hv
      exact ⟨t,ht,by linarith⟩
  obtain ⟨t,ht,hx⟩ := hhit
  exact cur_coarse_visit_of_hit L P Bs T pad Cf cf Λ hF hL hh (7*scRf N) U (by positivity) hU
    (Zh i) (Zh j) hi hj t ht hx

end ChaosF.Proofs
