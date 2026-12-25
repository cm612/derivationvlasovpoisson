module
public import ChaosF.Section7.Proofs.CurShiftFrozenVisit
public import ChaosF.Section7.Proofs.ArrProbeGlue

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- For a disjoint family with frozen displacements, conditional
independence is exact after fixing all remaining offsets: each
relative position uses only its own varying offset. -/
theorem cur_frozen_family_volume {F : Pred} {N k : ℕ} (s b : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hsb : s≤b) (hb : b≤F.θ) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hτ : 2*scTau N≤1/2) (hsv : 2*Cf*scTau N≤scBf N/8)
    (hrspace : 16*scRf N≤scBf N) (hρ : 2*scRho N≤scRf N)
    (r : ℝ) (hr : 0<r) (hrρ : r≤scRho N)
    (Z : Config N) (M : Fin k→Fin N×Fin N) (hM : IsMatching M)
    (j : Fin k↪Fin N) (hj : ∀ e,j e=(M e).1)
    (y : Fin k→ℝ→Pos)
    (hy : ∀ e t,t∈Icc s b→HasDerivAt (y e) (deriv (y e) t) t)
    (hyb : ∀ e t,t∈Icc s b→‖y e t‖≤scRf N ∧ ‖deriv (y e) t‖≤scBf N/8) :
    let Zx := fun x : Fin k→Pos=>shift Z (Function.extend j x 0)
    volume {x : Fin k→Pos | (∀ e,‖x e‖≤1) ∧ ∀ e,
      scBf N<‖(F.rel s (Zx x) (M e).1 (M e).2 F.α).2‖ ∧
      ∃ t∈Icc s b,‖(F.rel s (Zx x) (M e).1 (M e).2 t).1+y e t‖≤2*r}≤
      ENNReal.ofReal (((202*(4*Real.pi/3)*24^3)*(r/scRf N)^2)^k) := by
  classical
  intro Zx
  let A := fun e : Fin k=>{x : Pos | ‖x‖≤1 ∧
    scBf N<‖(F.rel s (shift Z (Function.update 0 (M e).1 x)) (M e).1 (M e).2 F.α).2‖ ∧
    ∃ t∈Icc s b,‖(F.rel s (shift Z (Function.update 0 (M e).1 x)) (M e).1 (M e).2 t).1+y e t‖≤2*r}
  have hne (e : Fin k) : (M e).1≠(M e).2 := by
    intro he
    have H : (Sum.inl e : Fin k⊕Fin k)=Sum.inr e := hM he
    cases H
  have hright (e : Fin k) : (M e).2∉Set.range j := by
    rintro ⟨d,hd⟩
    have H : (Sum.inl d : Fin k⊕Fin k)=Sum.inr e := hM ((hj d).symm.trans hd)
    cases H
  have hrel (e : Fin k) (x : Fin k→Pos) (t : ℝ) :
      F.rel s (Zx x) (M e).1 (M e).2 t=
      F.rel s (shift Z (Function.update 0 (M e).1 (x e))) (M e).1 (M e).2 t := by
    have hl : Function.extend j x 0 (M e).1=x e := by rw [←hj e,j.injective.extend_apply]
    have hr' : Function.extend j x 0 (M e).2=0 := by rw [Function.extend_apply' _ _ _ (hright e)]; rfl
    unfold Pred.rel Pred.path Zx shift
    rw [hl,hr',Function.update_self,Function.update_of_ne (hne e).symm]
    rfl
  have hsub : {x : Fin k→Pos | (∀ e,‖x e‖≤1) ∧ ∀ e,
      scBf N<‖(F.rel s (Zx x) (M e).1 (M e).2 F.α).2‖ ∧
      ∃ t∈Icc s b,‖(F.rel s (Zx x) (M e).1 (M e).2 t).1+y e t‖≤2*r}⊆Set.univ.pi A := by
    rintro x ⟨hx,hvis⟩
    apply Set.mem_univ_pi.mpr
    intro e
    obtain ⟨hfast,t,ht,hv⟩ := hvis e
    exact ⟨hx e,by rwa [←hrel],t,ht,by rwa [←hrel]⟩
  let C := (202*(4*Real.pi/3)*24^3)*(r/scRf N)^2
  have hC : 0≤C := by unfold C; positivity [Real.pi_pos]
  have hA (e : Fin k) := cur_frozen_visit_volume s b P Bs T pad Cf cf hF hsb hb hexp hτ hsv hrspace hρ
      r hr hrρ Z (M e).1 (M e).2 (hne e) (y e) (hy e) (hyb e)
  refine (measure_mono hsub).trans ?_
  rw [volume_pi,Measure.pi_pi]
  calc
    _ ≤ ∏ _e : Fin k,ENNReal.ofReal C := Finset.prod_le_prod' fun e _=>hA e
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←ENNReal.ofReal_pow hC]

end ChaosF.Proofs
