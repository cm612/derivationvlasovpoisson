module
public import ChaosF.Section7.Proofs.CurShiftFrozenGrid
public import ChaosF.Section7.Proofs.ArrProbeDiameter
public import ChaosF.Section7.Proofs.ArrProbeMotion

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Condition on the other actual endpoint and on all coarse marks
(which freeze the translation). A single receiver offset then has
quadratic volume of a fast fine visit on the current window.
The base array may include other previously fixed offsets. -/
theorem cur_frozen_visit_volume {F : Pred} {N : ℕ} (s b : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hsb : s≤b) (hb : b≤F.θ) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hτ : 2*scTau N≤1/2) (hsv : 2*Cf*scTau N≤scBf N/8)
    (hrspace : 16*scRf N≤scBf N) (hρ : 2*scRho N≤scRf N)
    (r : ℝ) (hr : 0<r) (hrρ : r≤scRho N)
    (Z : Config N) (i j : Fin N) (hij : i≠j)
    (y : ℝ→Pos) (hy : ∀ t∈Icc s b,HasDerivAt y (deriv y t) t)
    (hyb : ∀ t∈Icc s b,‖y t‖≤scRf N ∧ ‖deriv y t‖≤scBf N/8) :
    let Zx := fun x : Pos=>shift Z (Function.update 0 i x)
    volume {x : Pos | ‖x‖≤1 ∧ scBf N<‖(F.rel s (Zx x) i j F.α).2‖ ∧
      ∃ t∈Icc s b,‖(F.rel s (Zx x) i j t).1+y t‖≤2*r}≤
      ENNReal.ofReal ((202*(4*Real.pi/3)*24^3)*(r/scRf N)^2) := by
  classical
  intro Zx
  let v := (F.rel s Z i j F.α).2
  let w := ‖v‖
  let J := Icc s b
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N from by have := hF.two; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hb0 : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hsub : J⊆Icc s F.θ := Icc_subset_Icc le_rfl hb
  have hunit (x : Pos) (hx : ‖x‖≤1) : ∀ k : Fin N,‖(Function.update (0 : Fin N→Pos) i x) k‖≤1 := by
    intro k
    by_cases hk : k=i
    · subst k; simpa using hx
    · simp [Function.update_of_ne hk]
  have hvel (x : Pos) (hx : ‖x‖≤1) :
      ‖(F.rel s (Zx x) i j F.α).2-v‖≤4*scRf N :=
    (norm_snd_le _).trans (nc_shift_bound s P Bs T pad Cf cf hF hexp Z _ (hunit x hx) i j F.α
      ⟨le_rfl,hF.ok.order⟩)
  by_cases hw : scBf N/4≤w
  swap
  · have he : {x : Pos | ‖x‖≤1 ∧ scBf N<‖(F.rel s (Zx x) i j F.α).2‖ ∧
        ∃ t∈J,‖(F.rel s (Zx x) i j t).1+y t‖≤2*r}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,hfast,_⟩
      have H := (norm_sub_norm_le _ _).trans (hvel x hx)
      change ‖(F.rel s (Zx x) i j F.α).2‖-w≤_ at H
      linarith
    rw [he,measure_empty]
    exact bot_le
  have hw0 : 0<w := (by positivity : 0<scBf N/4).trans_le hw
  let S := J∩probeTimeSet (F:=F) s Z i j
  have hdiam (t : ℝ) (ht : t∈S) (u : ℝ) (hu : u∈S) : |t-u|≤100*scRf N/w :=
    arr_probe_diameter s Z P Bs T pad Cf cf hF i j hsv hw t ht.2 u hu.2
  let u := fun t=> -(F.E.φ t s (Z j)).1+y t
  let X := fun (x : Pos) t=>(F.E.φ t s ((Z i).1-scRf N • x,(Z i).2)).1+u t
  have hX (x : Pos) (t : ℝ) : X x t=(F.rel s (Zx x) i j t).1+y t := by
    have hi : Zx x i=((Z i).1-scRf N • x,(Z i).2) := by simp [Zx,shift]
    have hj : Zx x j=Z j := by simp [Zx,shift,hij.symm]
    unfold X u Pred.rel Pred.path
    rw [hi,hj]
    simp only [Prod.fst_sub]
    abel
  have hmod (x : Pos) (hx : ‖x‖≤1) : ∀ t∈J,∀ t'∈J,‖X x t-X x t'‖≤4*w*|t-t'| := by
    let Y := fun t=>(F.rel s (Zx x) i j t).1+y t
    let V := fun t=>(F.rel s (Zx x) i j t).2+deriv y t
    have hwin (t : ℝ) (ht : t∈J) : t∈paddedWindow F.E.T pad :=
      ⟨by linarith [hF.ok.start,hF.mem.1,ht.1,hF.env.data.pad_pos],
      by linarith [hF.ok.stop,(hsub ht).2,hF.env.data.pad_pos]⟩
    have ha := hwin s ⟨le_rfl,hsb⟩
    have hder (t : ℝ) (ht : t∈J) : HasDerivWithinAt Y (V t) J t := by
      have H : HasDerivAt (fun u=>(F.rel s (Zx x) i j u).1) (F.rel s (Zx x) i j t).2 t :=
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv s ha t (hwin t ht) _)).sub
        ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hF.env.flow.deriv s ha t (hwin t ht) _))
      exact (H.add (hy t ht)).hasDerivWithinAt
    have hbV (t : ℝ) (ht : t∈J) : ‖V t‖≤4*w := by
      have H := cap_rel_vel_bound s (Zx x) P Bs T pad Cf cf hF i j t
        ⟨hF.mem.1.trans ht.1,(hsub ht).2⟩
      have H₁ := (norm_sub_norm_le _ _).trans H
      have H₂ := (norm_sub_norm_le _ _).trans (hvel x hx)
      change ‖(F.rel s (Zx x) i j F.α).2‖-w≤_ at H₂
      unfold V
      have H₃ := norm_add_le (F.rel s (Zx x) i j t).2 (deriv y t)
      linarith [H₃,(hyb t ht).2]
    intro t ht t' ht'
    simp_rw [hX]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbV (convex_Icc s b) ht' ht
  have hhit (x : Pos) (hx : ‖x‖≤1) (t : ℝ) (ht : t∈J) (hhit : ‖X x t‖≤2*r) : t∈S := by
    refine ⟨ht,hsub ht,?_⟩
    have H := (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf hF hexp Z _ (hunit x hx) i j t
      ⟨hF.mem.1.trans ht.1,(hsub ht).2⟩)
    change ‖(F.rel s (Zx x) i j t).1-(F.rel s Z i j t).1‖≤_ at H
    rw [hX] at hhit
    have H₁ := norm_sub_le ((F.rel s (Zx x) i j t).1+y t) (y t)
    rw [add_sub_cancel_right] at H₁
    have H₂ := norm_sub_le (F.rel s (Zx x) i j t).1 ((F.rel s (Zx x) i j t).1-(F.rel s Z i j t).1)
    rw [sub_sub_cancel] at H₂
    linarith [(hyb t ht).1]
  let E := {x : Pos | (∀ t∈J,∀ u∈J,‖X x t-X x u‖≤4*w*|t-u|) ∧ ∃ t∈S,‖X x t‖≤2*r}
  have Hsub : {x : Pos | ‖x‖≤1 ∧ scBf N<‖(F.rel s (Zx x) i j F.α).2‖ ∧
      ∃ t∈J,‖(F.rel s (Zx x) i j t).1+y t‖≤2*r}⊆E := by
    rintro x ⟨hx,hfast,t,ht,hf⟩
    refine ⟨hmod x hx,t,hhit x hx t ht (by rwa [hX]),?_⟩
    rwa [hX]
  refine (measure_mono Hsub).trans ?_
  have hrR : r≤scRf N := by linarith
  have H := cur_shift_frozen_grid s b P Bs T pad Cf cf hF hexp hτ hb (Z i) u r w 4 2 hr hrR hw0
      (by norm_num) (by norm_num) S (fun _ ht=>ht.1) hdiam
  change volume E≤_ at H
  norm_num at H ⊢
  exact H

end ChaosF.Proofs
