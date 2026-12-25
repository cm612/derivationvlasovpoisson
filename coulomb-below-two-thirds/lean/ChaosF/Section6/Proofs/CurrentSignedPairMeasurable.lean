module
public import ChaosF.Section6.Proofs.CurrentSignedPairValue
public import ChaosF.Section6.Proofs.CurrentTcurExtension
public import ChaosF.Section6.Proofs.FrozenMeanIntegrand

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

/-- Measurability on the entire two-offset plane. A padded C¹ extension
of the frozen displacement and the time-clamped reference paths are
used only to represent the same integral on the actual time interval. -/
theorem current_pair_value_measurable {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Zh : Config N) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : P.Ok) :
    Measurable (currentPairValue F L χ Zh i j) := by
  have ha : 0≤L.I.a := hF.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos
    (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  obtain ⟨g₁,h₁,he₁⟩ := current_tcur_extension F L χ hχ Zh i j hF.env hF.two ha hb hL.order
  obtain ⟨g₂,h₂,he₂⟩ := current_tcur_extension F L χ hχ Zh j i hF.env hF.two ha hb hL.order
  let Z := currentPairArray Zh i j
  let p := fun x : (Pos×Pos)×ℝ=>(Z x.1,x.2)
  let X := fun x : (Pos×Pos)×ℝ=>(xvRel (F:=F) L.I.a i j (p x)).1
  let Q := fun x : (Pos×Pos)×ℝ=>g₁ x.2-g₂ x.2
  let V := fun x : (Pos×Pos)×ℝ=>frozenScoreExt (F:=F) L.I.a i j (p x)
  let K := fineK F.E F.Kt N
  have hZ : Measurable Z := Measurable.of_eval (fun k=>(current_pair_array_continuous Zh i j k).measurable)
  have hp : Measurable p := (hZ.comp measurable_fst).prodMk measurable_snd
  have hX : Measurable X := ((xv_rel_meas L.I.a i j P Bs T pad Cf cf hF).comp hp).fst
  have hQ : Measurable Q := (h₁.continuous.measurable.comp measurable_snd).sub
    (h₂.continuous.measurable.comp measurable_snd)
  have hPF : F.P.Ok := by rw [hF.prof]; exact hP
  have hV : Measurable V := (frozen_score_ext_meas L.I.a i j P Bs T pad Cf cf hF hPF).comp hp
  have hK : Measurable K := ((pi_core_continuous hF.env.cut he).sub hF.ok.smoothed.smooth.continuous).measurable
  let G := fun x : (Pos×Pos)×ℝ=>inner ℝ (K (X x+Q x)) (V x)
  let H := fun x : (Pos×Pos)×ℝ=>inner ℝ (K (X x)) (V x)
  have hG : Measurable G := (hK.comp (hX.add hQ)).inner hV
  have hH : Measurable H := (hK.comp hX).inner hV
  have hJ : ∀ t∈Icc L.I.a L.I.b,t∈Icc 0 F.E.T := fun _ ht=>⟨ha.trans ht.1,ht.2.trans hb⟩
  have hEq₁ (xy : Pos×Pos) : F.workAt L.I.a (Z xy) (ycur F L χ Zh (Z xy) i j)
      (Icc L.I.a L.I.b) i j=charge N*∫ t in Icc L.I.a L.I.b,G (xy,t) := by
    unfold Pred.workAt
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have hx := xv_rel_eq L.I.a i j (Z xy,t) (hJ t ht)
    have hv := frozen_score_ext_eq L.I.a i j (Z xy,t) (hJ t ht)
    dsimp [G,X,Q,V,p]
    rw [hx,hv,(he₁ t ht).1,(he₂ t ht).1]
    congr 2
    unfold ycur
    abel
  have hEq₂ (xy : Pos×Pos) : F.workAt L.I.a (Z xy) (fun t=>(F.rel L.I.a (Z xy) i j t).1)
      (Icc L.I.a L.I.b) i j=charge N*∫ t in Icc L.I.a L.I.b,H (xy,t) := by
    unfold Pred.workAt
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp [H,X,V,p]
    rw [xv_rel_eq L.I.a i j (Z xy,t) (hJ t ht),frozen_score_ext_eq L.I.a i j (Z xy,t) (hJ t ht)]
  have hEq : currentPairValue F L χ Zh i j =
      fun xy=>charge N*(∫ t in Icc L.I.a L.I.b,G (xy,t))-
        charge N*(∫ t in Icc L.I.a L.I.b,H (xy,t)) := by
    funext xy
    exact congrArg₂ (·-·) (hEq₁ xy) (hEq₂ xy)
  rw [hEq]
  exact (hG.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc L.I.a L.I.b))).measurable.const_mul _ |>.sub
    ((hH.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc L.I.a L.I.b))).measurable.const_mul _)

end ChaosF.Proofs
