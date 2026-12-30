module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.PredRegular
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Section7.SignedDefs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

namespace ChaosF.S7

open S6 MeasureTheory Set

private theorem rproj_measurable (t : ℝ) : Measurable (rproj t) := by
  unfold rproj
  exact (measurable_const.min (measurable_const.div continuous_norm.measurable)).smul measurable_id

noncomputable def signedUext (F : Pred) {N : ℕ} (L : Restart N)
    (Z : Config N) (w : Fin N → Phase) (i : Fin N) (u : ℝ) : Pos :=
  let zb := predFlowExt F L.I.b L.I.a (Z i)
  (predFlowExt F u L.I.b (zb+(L.I.h • (w i).1,(w i).2))).1 -
    (predFlowExt F u L.I.b zb).1

theorem signedUext_continuous {N : ℕ} (F : Pred) (L : Restart N)
    {pad Cf cf : ℝ} (h : F.E.Good pad Cf cf) (i : Fin N) :
    Continuous (fun p : (Config N × (Fin N → Phase)) × ℝ =>
      signedUext F L p.1.1 p.1.2 i p.2) := by
  have hφ := predFlowExt_continuous F h
  have hZ : Continuous (fun p : (Config N × (Fin N → Phase)) × ℝ => p.1.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_fst)
  have hw : Continuous (fun p : (Config N × (Fin N → Phase)) × ℝ => p.1.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  have hz : Continuous (fun p : (Config N × (Fin N → Phase)) × ℝ => predFlowExt F L.I.b L.I.a (p.1.1 i)) :=
    hφ.comp (continuous_const.prodMk (continuous_const.prodMk hZ))
  have hshift := ((continuous_const (y := L.I.h)).smul hw.fst).prodMk hw.snd
  exact (hφ.comp (continuous_snd.prodMk (continuous_const.prodMk (hz.add hshift)))).fst.sub
    (hφ.comp (continuous_snd.prodMk (continuous_const.prodMk hz))).fst

noncomputable def signedShiftExt (F : Pred) {N : ℕ} (L : Restart N)
    (Z : Config N) (w : Fin N → Phase) (i j : Fin N) (t : ℝ) : Pos :=
  charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
    ∫ u in L.I.b..t, (t-u) •
      (F.KR ((predPathExt F L.I.a Z i u-predPathExt F L.I.a Z k u).1 +
        signedUext F L Z w i u-signedUext F L Z w k u) -
       F.KR ((predPathExt F L.I.a Z i u-predPathExt F L.I.a Z k u).1))

set_option maxHeartbeats 1000000 in
theorem signedShiftExt_continuous {N : ℕ} (F : Pred) (L : Restart N)
    {pad Cf cf : ℝ} {Bs : ℕ → ℝ} (h : F.E.Good pad Cf cf) (hF : F.Ok N Bs) (i j : Fin N) :
    Continuous (fun p : (Config N × (Fin N → Phase)) × ℝ =>
      signedShiftExt F L p.1.1 p.1.2 i j p.2) := by
  let ZW := Config N × (Fin N → Phase)
  let u (p : ZW × ℝ) := (p.1.1,p.2)
  have hu' : Continuous u := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  let g (k : Fin N) (p : ZW) (t : ℝ) :=
    F.KR ((predPathExt F L.I.a p.1 i t-predPathExt F L.I.a p.1 k t).1 +
      signedUext F L p.1 p.2 i t-signedUext F L p.1 p.2 k t) -
        F.KR ((predPathExt F L.I.a p.1 i t-predPathExt F L.I.a p.1 k t).1)
  have hg (k : Fin N) : Continuous (g k).uncurry := by
    have hA : Continuous (fun p : ZW × ℝ =>
        (predPathExt F L.I.a p.1.1 i p.2-predPathExt F L.I.a p.1.1 k p.2).1) :=
      (((predPathExt_continuous F h i).sub (predPathExt_continuous F h k)).fst).comp hu'
    have hu (l : Fin N) : Continuous (fun p : ZW × ℝ =>
        signedUext F L p.1.1 p.1.2 l p.2) := signedUext_continuous F L h l
    have hK := hF.trunc.smooth.continuous
    exact (hK.comp ((hA.add (hu i)).sub (hu k))).sub (hK.comp hA)
  change Continuous ((fun _ : ZW × ℝ => charge N) • fun p : ZW × ℝ =>
    ∑ k ∈ (Finset.univ.erase i).erase j, ∫ u in L.I.b..p.2, (p.2-u) • g k p.1 u)
  exact continuous_const.smul (continuous_finsetSum _ fun k _ => continuous_weighted_primitive (hg k) _)


theorem signedShiftExt_eq {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (Z Zh : Config N) {t : ℝ} (ht : t ∈ Icc 0 F.E.T)
    (ha : L.I.a ∈ Icc 0 F.E.T) (hb : L.I.b ∈ Icc 0 F.E.T) (i j : Fin N) :
    signedShiftExt F L Z (Jhat F L χ Zh) i j t =
      shiftQ F L (Uhat F L χ Zh Z) Z i j t := by
  unfold signedShiftExt shiftQ
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : u ∈ Icc 0 F.E.T := ⟨(le_min hb.1 ht.1).trans hu.1,
    hu.2.trans (max_le hb.2 ht.2)⟩
  simp [signedUext,Uhat,pinc,predPathExt,Pred.path,Pred.rel,
    predFlowExt_eq F hb ha,predFlowExt_eq F hu' ha,predFlowExt_eq F hu' hb]

set_option maxHeartbeats 1000000 in
theorem jhat_measurable {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    {pad Cf cf : ℝ} (h : F.E.Good pad Cf cf) (hχ : RadialCutoff χ)
    (ha : L.I.a ∈ Icc 0 F.E.T) (hb : L.I.b ∈ Icc 0 F.E.T) (hN : 0 < N)
    (i : Fin N) : Measurable (fun Zh : Config N => Jhat F L χ Zh i) := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have heps : 0 < F.E.ε N := by simp only [Env.ε,coreRadius]; positivity
  have hCore := Proofs.pi_core_continuous h.cut heps
  have hOut : Continuous (outForce χ F.E.ζ (F.E.ε N) (rr L)) := by
    unfold outForce RepulsiveChaos.radialForce
    exact hCore.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hCore)
  have hwin (t : ℝ) : RepulsiveChaos.tpClamp F.E.T t ∈ paddedWindow F.E.T pad := by
    have ht := RepulsiveChaos.tpClamp_mem h.data.T_pos.le t
    exact ⟨by linarith [ht.1,h.data.pad_pos],by linarith [ht.2,h.data.pad_pos]⟩
  have hField := dns_reference_clamped_field h.data (RepulsiveChaos.tpClamp F.E.T)
    (RepulsiveChaos.tpClamp_continuous _) hwin
  let g (Z : Config N) (u : ℝ) := charge N • ∑ k ∈ Finset.univ.erase i,
    outForce χ F.E.ζ (F.E.ε N) (rr L)
      (predPathExt F L.I.a Z i u-predPathExt F L.I.a Z k u).1 -
      E F.E.f (RepulsiveChaos.tpClamp F.E.T u) (predPathExt F L.I.a Z i u).1
  have hg : Continuous g.uncurry := by
    have hi := predPathExt_continuous (s := L.I.a) F h i
    exact ((continuous_const (y := charge N)).smul (continuous_finsetSum _ fun k _ =>
      hOut.comp ((hi.sub (predPathExt_continuous F h k)).fst))).sub
      (hField.comp (continuous_snd.prodMk hi.fst))
  let w (Z : Config N) (u : ℝ) := ((L.I.b-u)/L.I.h) • g Z u
  have hw : Continuous w.uncurry :=
    (((continuous_const.sub continuous_snd).div_const L.I.h)).smul hg
  have hc : Continuous (fun Z : Config N =>
      (∫ u in L.I.a..L.I.b, w Z u, ∫ u in L.I.a..L.I.b, g Z u)) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hw _ _).prodMk
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hg _ _)
  have he (Z : Config N) : jimp F L χ L.I.a Z i =
      (∫ u in L.I.a..L.I.b, w Z u, ∫ u in L.I.a..L.I.b, g Z u) := by
    have hE (u : ℝ) (hu : u ∈ uIcc L.I.a L.I.b) : g Z u =
        charge N • ∑ k ∈ Finset.univ.erase i,
          outForce χ F.E.ζ (F.E.ε N) (rr L) (F.rel L.I.a Z i k u).1 -
            E F.E.f u (F.path L.I.a Z i u).1 := by
      have hu' : u ∈ Icc 0 F.E.T := ⟨(le_min ha.1 hb.1).trans hu.1,
        hu.2.trans (max_le ha.2 hb.2)⟩
      simp [g,predPathExt,predFlowExt_eq F hu' ha,Pred.rel,Pred.path,
        RepulsiveChaos.tpClamp_of_mem hu']
    unfold jimp
    dsimp only
    congr 1
    · exact intervalIntegral.integral_congr fun u hu => by simp [w,hE u hu]
    · exact intervalIntegral.integral_congr fun u hu => (hE u hu).symm
  simp only [Jhat,he]
  exact (rproj_measurable _).comp hc.measurable

end ChaosF.S7
