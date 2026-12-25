module
public import ChaosF.Section6.Proofs.CurrentSignedGate
public import ChaosF.Section6.Proofs.CurrentTcurExtension
public import ChaosF.Section6.Proofs.PairCapFast

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

/-- All interpolated frozen-displacement paths have a common monotone
projection. The direction is fixed by the coarse relative velocity,
before either offset is sampled. -/
theorem current_signed_projection {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hb : 0<scBf N)
    (D : ℝ) (hD : 0≤D) (hsmall : 2*Cf*scTau N+4*scRf N+D≤scBf N/4)
    (hfast : scBf N/2≤‖(F.rel L.I.a Zh i j F.α).2‖)
    (Q : ℝ→Pos) (hQ : ContDiff ℝ 1 Q)
    (hQ' : ∀ t∈Icc L.I.a L.I.b, ‖deriv Q t‖≤D) :
    let w := ‖(F.rel L.I.a Zh i j F.α).2‖
    let Y := fun t=>(F.rel L.I.a (shift Zh ξ) i j t).1
    ∃ e : Pos,‖e‖=1 ∧ ∀ θ∈Icc (0:ℝ) 1, ∃ g' : ℝ→ℝ,
      (∀ t∈Icc L.I.a L.I.b, HasDerivAt (fun u=>inner ℝ e (Y u+θ • Q u)) (g' t) t) ∧
      ∀ t∈Icc L.I.a L.I.b,w/2≤g' t := by
  intro w Y
  let Z := shift Zh ξ
  let v := (F.rel L.I.a Zh i j F.α).2
  have hw : 0<w := (half_pos hb).trans_le hfast
  let e := w⁻¹ • v
  have he : ‖e‖=1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    change w⁻¹*w=1
    exact inv_mul_cancel₀ hw.ne'
  have hev : inner ℝ e v=w := by
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    change w⁻¹*w^2=w
    field_simp
  have hα := nc_shift_bound L.I.a P Bs T pad Cf cf hF hexp Zh ξ hξ i j F.α
    (left_mem_Icc.mpr hF.ok.order)
  have hα' : ‖(F.rel L.I.a Z i j F.α).2-v‖≤4*scRf N := (norm_snd_le _).trans hα
  have hwin (t : ℝ) (ht : t∈Icc F.α F.θ) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [ht.1,hF.ok.start,hF.env.data.pad_pos],
      by linarith [ht.2,hF.ok.stop,hF.env.data.pad_pos]⟩
  have hstep (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈Icc F.α F.θ :=
    ⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hder (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
      HasDerivAt Y (F.rel L.I.a Z i j t).2 t := by
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hF.env.flow.deriv L.I.a (hwin _ hF.mem) t (hwin _ (hstep t ht)) (Z i))).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t
      (hF.env.flow.deriv L.I.a (hwin _ hF.mem) t (hwin _ (hstep t ht)) (Z j)))
  refine ⟨e,he,?_⟩
  intro θ hθ
  let g' := fun t=>inner ℝ e ((F.rel L.I.a Z i j t).2+θ • deriv Q t)
  refine ⟨g',fun t ht=> (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt t
    ((hder t ht).add (((hQ.differentiable (by simp) t).hasDerivAt).const_smul θ)),?_⟩
  intro t ht
  have hv := cap_rel_vel_bound L.I.a Z P Bs T pad Cf cf hF i j t (hstep t ht)
  have hθb : ‖θ • deriv Q t‖≤D := by
    rw [norm_smul,Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hQ' t ht)
  have hd : ‖(F.rel L.I.a Z i j t).2+θ • deriv Q t-v‖≤
      2*Cf*scTau N+4*scRf N+D := by
    rw [show (F.rel L.I.a Z i j t).2+θ • deriv Q t-v =
      ((F.rel L.I.a Z i j t).2-(F.rel L.I.a Z i j F.α).2)+
      ((F.rel L.I.a Z i j F.α).2-v)+θ • deriv Q t by abel]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv hα')) hθb)
  have hin := abs_real_inner_le_norm e ((F.rel L.I.a Z i j t).2+θ • deriv Q t-v)
  rw [he,one_mul,inner_sub_right,hev] at hin
  have H := (abs_le.mp (hin.trans hd)).1
  change w/2≤ inner ℝ e ((F.rel L.I.a Z i j t).2+θ • deriv Q t)
  linarith

end ChaosF.Proofs
