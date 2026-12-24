module

public import ChaosF.Section7.Proofs.SignedShiftRegular
public import ChaosF.Section7.Proofs.MarkerMeasurable

@[expose] public section

namespace ChaosF.S7

open S6 MeasureTheory Set

private theorem on_physical_window {F : Pred} {N : ℕ} {Bs : ℕ → ℝ} (h : F.Ok N Bs) :
    Icc F.α F.θ ⊆ Icc 0 F.E.T := Icc_subset_Icc h.start h.stop

section

attribute [local irreducible] signedShiftExt Jhat

private theorem signed_shift_joint {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    {pad Cf cf : ℝ} {Bs : ℕ → ℝ} (he : F.E.Good pad Cf cf) (hf : F.Ok N Bs)
    (hJ : Measurable (fun Zh : Config N => Jhat F L χ Zh)) (i j : Fin N) :
    Measurable (fun p : (Config N × Config N) × ℝ =>
      signedShiftExt F L p.1.2 (Jhat F L χ p.1.1) i j p.2) := by
  let Ω := (Config N × Config N) × ℝ
  let W := (Config N × (Fin N → Phase)) × ℝ
  have hZ : Measurable (fun p : Ω => p.1.2) :=
    (measurable_snd : Measurable (Prod.snd : Config N × Config N → Config N)).comp measurable_fst
  have hZh : Measurable (fun p : Ω => p.1.1) :=
    (measurable_fst : Measurable (Prod.fst : Config N × Config N → Config N)).comp measurable_fst
  have ht : Measurable (Prod.snd : Ω → ℝ) := measurable_snd
  have hm : Measurable (fun p : Ω => ((p.1.2,Jhat F L χ p.1.1),p.2)) :=
    (hZ.prodMk (hJ.comp hZh)).prodMk ht
  have hw : Measurable (fun p : W => signedShiftExt F L p.1.1 p.1.2 i j p.2) :=
    (signedShiftExt_continuous F L he hf i j).measurable
  exact hw.comp hm

end

attribute [local irreducible] signedShiftExt Jhat incr Qhat Pred.coef Pred.workAt ypos predCoefExt predPredExt

set_option maxHeartbeats 2000000 in
/-- Joint measurability in the coarse marks and the shifted configuration.
Continuity is not required of the time marker. -/
theorem signed_incr_measurable (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (F : Pred) {N : ℕ} (L : Restart N) {Λ : ℝ}
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (i j : Fin N) : Measurable (fun p : Config N × Config N => incr F L χ p.1 p.2 i j) := by
  let Ω := Config N × Config N
  have hxN : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) hF.two
  have hx : (0:ℝ) < N := by exact_mod_cast hxN
  have hp : F.P.Ok := hF.prof.symm ▸ hP
  have ha' := on_physical_window hF.ok hF.mem
  have hJ : Icc L.I.b L.T' ⊆ Icc F.α F.θ :=
    Icc_subset_Icc (hL.start.trans hL.order) hL.stop
  have hJ' (u : ℝ) (hu : u ∈ Icc L.I.b L.T') : u ∈ Icc 0 F.E.T :=
    on_physical_window hF.ok (hJ hu)
  have hb' := hJ' L.I.b (left_mem_Icc.mpr hL.suffix)
  have hα := on_physical_window hF.ok (left_mem_Icc.mpr hF.ok.order)
  have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
    intro t ht
    have hu := on_physical_window hF.ok ht
    exact ⟨by linarith [hu.1,hF.env.data.pad_pos],by linarith [hu.2,hF.env.data.pad_pos]⟩
  have hm : Measurable (fun p : Ω => F.mark L.I.a p.2 L.Em i j) :=
    (marker_measurable F hF.env hp (hwin hF.mem) hwin _ hL.em_mem i j).comp measurable_snd
  have hmult : Measurable (fun p : Ω => F.mult L.I.a p.2 i j) :=
    (predMult_continuous F hF.env hF.ok hp hF.mem hxN i j).measurable.comp measurable_snd
  let y (p : Ω × ℝ) :=
    (predPredExt F L.I.a p.1.2 i j p.2-predPredExt F L.I.a p.1.2 j i p.2).1
  have hy : Measurable y :=
    (measurable_fst.comp ((predPredExt_measurable F hF.env hF.ok hF.mem hxN i j).sub
      (predPredExt_measurable F hF.env hF.ok hF.mem hxN j i))).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hJhat : Measurable (fun Zh : Config N => Jhat F L χ Zh) := by
    apply Measurable.of_eval
    intro k
    exact jhat_measurable F L χ hF.env hχ ha' hb' hxN k
  have hz' : Measurable (fun p : Ω × ℝ => p.1.2) :=
    (measurable_snd : Measurable (Prod.snd : Ω → Config N)).comp measurable_fst
  have hQ (r k : Fin N) : Measurable (fun p : Ω × ℝ =>
      signedShiftExt F L p.1.2 (Jhat F L χ p.1.1) r k p.2) :=
    signed_shift_joint F L χ hF.env hF.ok hJhat r k
  let q₁ : Ω × ℝ → Pos := fun p =>
    signedShiftExt F L p.1.2 (Jhat F L χ p.1.1) i j p.2
  let q₂ : Ω × ℝ → Pos := fun p =>
    signedShiftExt F L p.1.2 (Jhat F L χ p.1.1) j i p.2
  let q : Ω × ℝ → Pos := fun p => q₁ p - q₂ p
  have hq₁ : Measurable q₁ := hQ i j
  have hq₂ : Measurable q₂ := hQ j i
  have hq : Measurable q := Measurable.sub hq₁ hq₂
  let c₀ : Config N × ℝ → Pos := fun p => predCoefExt F L.I.a p.1 i j p.2
  let c : Ω × ℝ → Pos := fun p => c₀ (p.1.2,p.2)
  have hzt : Measurable (fun p : Ω × ℝ => (p.1.2,p.2)) :=
    hz'.prodMk (measurable_snd : Measurable (Prod.snd : Ω × ℝ → ℝ))
  have hc₀ : Measurable c₀ := (predCoefExt_continuous F hF.env hp i j).measurable
  have hc : Measurable c := hc₀.comp hzt
  have heps : 0 < F.E.ε N := by simp only [Env.ε,coreRadius]; positivity
  have hK : Continuous (fineK F.E F.Kt N) :=
    (Proofs.pi_core_continuous hF.env.cut heps).sub hF.ok.smoothed.smooth.continuous
  have hwork (f : Ω × ℝ → Pos) (hf : Measurable f) :
      Measurable (fun p : Ω =>
        charge N * ∫ t in Icc L.I.b L.T', inner ℝ (fineK F.E F.Kt N (f (p,t))) (c (p,t))) := by
    let g : Ω × ℝ → ℝ := fun p => inner ℝ (fineK F.E F.Kt N (f p)) (c p)
    have hg : Measurable g := (hK.measurable.comp hf).inner hc
    have hi : Measurable (fun p : Ω => ∫ t in Icc L.I.b L.T', g (p,t)) :=
      (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc L.I.b L.T'))).measurable
    exact (measurable_const : Measurable (fun _ : Ω => charge N)).mul hi
  have hy' (p : Ω) (u : ℝ) (hu : u ∈ Icc L.I.b L.T') :
      y (p,u) = ypos F L false p.2 i j u := by
    simp [y,ypos,Step.from',Pred.dz,predPredExt_eq F ha' (hJ' u hu) p.2]
  have hq' (p : Ω) (u : ℝ) (hu : u ∈ Icc L.I.b L.T') :
      q (p,u) = Qhat F L χ p.1 p.2 i j u := by
    simp [q,q₁,q₂,Qhat,dzQ,signedShiftExt_eq F L χ p.2 p.1 (hJ' u hu) ha' hb']
  have hc' (p : Ω) (u : ℝ) (hu : u ∈ Icc L.I.b L.T') :
      c (p,u) = F.coef L.I.a p.2 i j u :=
    predCoefExt_eq F hα ha' (hJ' u hu) p.2 i j
  have e₁ (p : Ω) :
      F.workAt L.I.a p.2 (fun t => ypos F L false p.2 i j t + Qhat F L χ p.1 p.2 i j t)
        (Icc L.I.b L.T') i j =
      charge N * ∫ t in Icc L.I.b L.T', inner ℝ (fineK F.E F.Kt N ((y+q) (p,t))) (c (p,t)) := by
    unfold Pred.workAt
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp [Pi.add_apply,hy' p u hu,hq' p u hu,hc' p u hu]
  have e₂ (p : Ω) :
      F.workAt L.I.a p.2 (ypos F L false p.2 i j) (Icc L.I.b L.T') i j =
      charge N * ∫ t in Icc L.I.b L.T', inner ℝ (fineK F.E F.Kt N (y (p,t))) (c (p,t)) := by
    unfold Pred.workAt
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    simp only [hy' p u hu,hc' p u hu]
  let a₁ : Ω → ℝ := fun p => F.mult L.I.a p.2 i j
  let a₂ : Ω → ℝ := fun p => F.mark L.I.a p.2 L.Em i j
  let W (f : Ω × ℝ → Pos) : Ω → ℝ := fun p =>
    charge N * ∫ t in Icc L.I.b L.T', inner ℝ (fineK F.E F.Kt N (f (p,t))) (c (p,t))
  have eq : (fun p : Ω => incr F L χ p.1 p.2 i j) = (a₁*a₂)*(W (y+q)-W y) := by
    funext p
    simp only [incr,e₁,e₂,Pi.mul_apply,Pi.sub_apply,a₁,a₂,W]
  rw [eq]
  exact (hmult.mul hm).mul ((hwork (y+q) (hy.add hq)).sub (hwork y hy))

end ChaosF.S7
