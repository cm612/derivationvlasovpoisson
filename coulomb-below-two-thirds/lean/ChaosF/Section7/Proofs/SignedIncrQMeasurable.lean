module

public import ChaosF.Section7.SignedDefs
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- The suffix shift admits a jointly measurable extension in the array
and integration time, agreeing with the actual shift on the full suffix. -/
theorem signed_incr_qhat_measurable {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (Zh : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (i j : Fin N) :
    ∃ Q : Config N × ℝ → Pos, Measurable Q ∧
      ∀ Z t, t ∈ Icc L.I.b L.T' → Q (Z,t)=Qhat F L χ Zh Z i j t := by
  let J := Icc L.I.b L.T'
  let κ := xvT L.I.b L.T'
  have hκ : Continuous κ := continuous_const.max (continuous_const.min continuous_id)
  have hκJ (t : ℝ) : κ t ∈ J := xvT_mem hL.suffix _
  have hκeq {t : ℝ} (ht : t∈J) : κ t=t := xvT_eq ht
  have hJ : J ⊆ Icc 0 F.E.T := Icc_subset_Icc
    (h.ok.start.trans (hL.start.trans hL.order)) (hL.stop.trans h.ok.stop)
  have hp := h.env.data.pad_pos
  have hw (t : ℝ) (ht : t ∈ Icc 0 F.E.T) : t ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hb := hw L.I.b (hJ ⟨le_rfl,hL.suffix⟩)
  have ha := hw L.I.a ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  let U (l : Fin N) : Config N × ℝ → Pos := fun z => Uhat F L χ Zh z.1 l (κ z.2)
  have hU (l : Fin N) : Measurable (U l) := by
    let zB := fun p : Config N × ℝ => F.E.φ L.I.b L.I.a (p.1 l)
    let W := Jhat F L χ Zh l
    have hB : Continuous zB :=
      h.env.flow.joint_continuous.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk ((continuous_apply l).comp continuous_fst)))
        (fun _ => ⟨hb,ha,mem_univ _⟩)
    have hc (v : Phase) : Continuous (fun p : Config N × ℝ => (F.E.φ (κ p.2) L.I.b (zB p+v)).1) := by
      apply Continuous.fst
      exact h.env.flow.joint_continuous.comp_continuous
        ((hκ.comp continuous_snd).prodMk (continuous_const.prodMk (hB.add continuous_const)))
        (fun p => ⟨hw _ (hJ (hκJ p.2)),hb,mem_univ _⟩)
    apply Continuous.measurable
    change Continuous (fun p : Config N × ℝ =>
      (F.E.φ (κ p.2) L.I.b (zB p+(L.I.h • W.1,W.2))).1-(F.E.φ (κ p.2) L.I.b (zB p)).1)
    exact (hc _).sub (by simpa only [add_zero] using hc 0)
  let x (l k : Fin N) : Config N × ℝ → Pos := fun z => (xvRel (F := F) L.I.a l k z).1
  let hForce (l k : Fin N) : Config N × ℝ → Pos := fun z =>
    F.KR (x l k z+U l z-U k z)-F.KR (x l k z)
  have hx (l k : Fin N) : Measurable (x l k) := (xv_rel_meas _ l k P Bs T pad Cf cf h).fst
  have hF (l k : Fin N) : Measurable (hForce l k) :=
    (h.ok.trunc.smooth.continuous.measurable.comp (((hx l k).add (hU l)).sub (hU k))).sub
      (h.ok.trunc.smooth.continuous.measurable.comp (hx l k))
  let H (l k : Fin N) : (Config N × ℝ) × ℝ → Pos := fun p =>
    (κ p.1.2-p.2) • hForce l k (p.1.1,p.2)
  have hH (l k : Fin N) : Measurable (H l k) :=
    ((hκ.measurable.comp measurable_fst.snd).sub measurable_snd).smul
      ((hF l k).comp (measurable_fst.fst.prodMk measurable_snd))
  let Q' (l r : Fin N) : Config N × ℝ → Pos := fun p =>
    charge N • ∑ k ∈ (Finset.univ.erase l).erase r, ∫ u in L.I.b..κ p.2, H l k (p,u)
  have hQ (l r : Fin N) : Measurable (Q' l r) := by
    unfold Q'
    exact (show Measurable (fun _ : Config N × ℝ => charge N) from measurable_const).smul
      (Finset.measurable_sum ((Finset.univ.erase l).erase r) fun k _ =>
        xv_integral_meas (H l k) (hH l k) L.I.b (fun p : Config N × ℝ => κ p.2)
          (hκ.measurable.comp measurable_snd) (fun p => (hκJ p.2).1))
  have hQ' (l r : Fin N) (Z : Config N) (t : ℝ) (ht : t∈J) :
      Q' l r (Z,t) = shiftQ F L (Uhat F L χ Zh Z) Z l r t := by
    unfold Q' shiftQ
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hκeq ht]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    have huJ : u∈J := ⟨hu.1,hu.2.trans ht.2⟩
    simp only [H,hForce,x,U,hκeq ht,hκeq huJ,xv_rel_eq L.I.a l k (Z,u) (hJ huJ)]
  refine ⟨fun p => Q' i j p-Q' j i p,(hQ i j).sub (hQ j i),?_⟩
  intro Z t ht
  change Q' i j (Z,t)-Q' j i (Z,t) = Qhat F L χ Zh Z i j t
  rw [hQ' i j Z t ht,hQ' j i Z t ht]
  rfl

end ChaosF.S7
