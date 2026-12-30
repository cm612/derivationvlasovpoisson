module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.CurrentSignedPairIntegrands
public import RepulsiveChaos.Infra.Flow.Reference

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

/-- The frozen displacement is jointly measurable in the hatted
array and current time after clamping the time. Values on the actual
step are unchanged. This avoids choosing the good list measurably. -/
theorem current_tcur_joint_meas {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (i j : Fin N) :
    ∃ D : Config N×ℝ→Pos,Measurable D ∧ ∀ Zh t,t∈Icc L.I.a L.I.b→D (Zh,t)=Tcur F L χ Zh i j t := by
  let s := L.I.a
  let cl := fun t : ℝ=>max L.I.a (min t L.I.b)
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclm (t : ℝ) : cl t∈Icc L.I.a L.I.b := ⟨le_max_left _ _,max_le hL.order (min_le_right _ _)⟩
  have hcle (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : cl t=t := by unfold cl; rw [min_eq_left ht.2,max_eq_right ht.1]
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hT (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈Icc 0 F.E.T :=
    ⟨hF.ok.start.trans (hL.start.trans ht.1),ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hout : Continuous (outForce χ F.E.ζ (F.E.ε N) (rCur L)) := by
    unfold outForce RepulsiveChaos.radialForce
    exact (pi_core_continuous hF.env.cut he).sub
      ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul (pi_core_continuous hF.env.cut he))
  let Ecl := fun t=>RepulsiveChaos.tpClamp F.E.T t
  have hE := dns_reference_clamped_field hF.env.data Ecl
    (RepulsiveChaos.tpClamp_continuous _) (fun t=>by
      have ht := RepulsiveChaos.tpClamp_mem hF.env.data.T_pos.le t
      exact ⟨by linarith [ht.1,hF.env.data.pad_pos],by linarith [ht.2,hF.env.data.pad_pos]⟩)
  let g : (Config N×ℝ)×ℝ→Pos := fun p=>
    (cl p.1.2-p.2) • (charge N • ∑ k∈(Finset.univ.erase i).erase j,
      outForce χ F.E.ζ (F.E.ε N) (rCur L) (xvRel (F:=F) s i k (p.1.1,p.2)).1-
      E F.E.f (Ecl p.2) (xvPath (F:=F) s i (p.1.1,p.2)).1)
  have hp : Measurable (fun p : (Config N×ℝ)×ℝ=>(p.1.1,p.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hg : Measurable g := by
    unfold g
    apply (((hcl.measurable.comp measurable_fst.snd).sub measurable_snd).smul _)
    have hsum : Measurable (fun p : (Config N×ℝ)×ℝ=>∑ k∈(Finset.univ.erase i).erase j,
        outForce χ F.E.ζ (F.E.ε N) (rCur L) (xvRel (F:=F) s i k (p.1.1,p.2)).1) := by
      apply Finset.measurable_sum
      intro k _
      exact hout.measurable.comp (((xv_rel_meas s i k P Bs T pad Cf cf hF).comp hp).fst)
    have hfield : Measurable (fun p : (Config N×ℝ)×ℝ=> E F.E.f (Ecl p.2) (xvPath (F:=F) s i (p.1.1,p.2)).1) := by
      exact hE.measurable.comp (measurable_snd.prodMk (((xv_path_meas s i P Bs T pad Cf cf hF).comp hp).fst))
    exact (hsum.const_smul (charge N)).sub hfield
  let D := fun p : Config N×ℝ=>∫ u in s..cl p.2,g (p,u)
  refine ⟨D,xv_integral_meas g hg s _ (hcl.measurable.comp measurable_snd)
    (fun p=>(hclm p.2).1),?_⟩
  intro Zh t ht
  unfold D Tcur
  rw [hcle t ht]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  have hu' : u∈Icc L.I.a L.I.b := ⟨hu.1,hu.2.trans ht.2⟩
  have huT := hT u hu'
  dsimp only [g]
  rw [hcle t ht]
  simp_rw [xv_rel_eq s i _ (Zh,u) huT,xv_path_eq s i (Zh,u) huT]
  rw [show Ecl u=u from RepulsiveChaos.tpClamp_of_mem huT]

/-- Joint current signed pair measurability, now in both the frozen
and physically shifted arrays. -/
theorem current_signed_joint_meas {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hP : F.P.Ok)
    (i j : Fin N) :
    Measurable (fun p : Config N×Config N=>currentSignedWeight F L χ p.1 p.2 i j) := by
  obtain ⟨D₁,hD₁,hEq₁⟩ := current_tcur_joint_meas F L χ hχ P Bs T pad Cf cf Λ hF hL i j
  obtain ⟨D₂,hD₂,hEq₂⟩ := current_tcur_joint_meas F L χ hχ P Bs T pad Cf cf Λ hF hL j i
  have he : 0<F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  let K := fineK F.E F.Kt N
  let X : (Config N×Config N)×ℝ→Pos := fun p=>(xvRel (F:=F) L.I.a i j (p.1.2,p.2)).1
  let Y : (Config N×Config N)×ℝ→Pos := fun p=>X p+D₁ (p.1.1,p.2)-D₂ (p.1.1,p.2)
  let V : (Config N×Config N)×ℝ→Pos := fun p=>frozenScoreExt (F:=F) L.I.a i j (p.1.2,p.2)
  have hX : Measurable X := ((xv_rel_meas L.I.a i j P Bs T pad Cf cf hF).comp
    (measurable_fst.snd.prodMk measurable_snd)).fst
  have hY : Measurable Y := (hX.add (hD₁.comp (measurable_fst.fst.prodMk measurable_snd))).sub
    (hD₂.comp (measurable_fst.fst.prodMk measurable_snd))
  have hV : Measurable V := (frozen_score_ext_meas L.I.a i j P Bs T pad Cf cf hF hP).comp
    (measurable_fst.snd.prodMk measurable_snd)
  have hK : Measurable K := ((pi_core_continuous hF.env.cut he).sub hF.ok.smoothed.smooth.continuous).measurable
  let G := fun p=>inner ℝ (K (Y p)) (V p)
  let H := fun p=>inner ℝ (K (X p)) (V p)
  have hG : Measurable G := (hK.comp hY).inner hV
  have hH : Measurable H := (hK.comp hX).inner hV
  have hT (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈Icc 0 F.E.T :=
    ⟨hF.ok.start.trans (hL.start.trans ht.1),ht.2.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hEq (p : Config N×Config N) :
      currentSignedWeight F L χ p.1 p.2 i j=charge N*(∫ t in Icc L.I.a L.I.b,G (p,t))-
        charge N*(∫ t in Icc L.I.a L.I.b,H (p,t)) := by
    unfold currentSignedWeight Pred.workAt
    congr 2
    · apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp [G,Y,X,V,K]
      rw [xv_rel_eq L.I.a i j (p.2,t) (hT t ht),frozen_score_ext_eq L.I.a i j (p.2,t) (hT t ht),
        hEq₁ p.1 t ht,hEq₂ p.1 t ht]
      rfl
    · apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp [H,X,V,K]
      rw [xv_rel_eq L.I.a i j (p.2,t) (hT t ht),frozen_score_ext_eq L.I.a i j (p.2,t) (hT t ht)]
  simp_rw [hEq]
  exact ((hG.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc L.I.a L.I.b))).measurable.const_mul _).sub
    ((hH.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc L.I.a L.I.b))).measurable.const_mul _)

end ChaosF.Proofs
