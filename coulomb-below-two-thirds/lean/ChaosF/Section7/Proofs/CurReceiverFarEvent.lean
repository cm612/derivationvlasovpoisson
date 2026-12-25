module
public import ChaosF.Section7.Proofs.CurReceiverFarInstant
public import ChaosF.Section7.Proofs.CurReceiverFarMeas
public import ChaosF.Section7.Proofs.CurReceiverBadTime
public import ChaosF.Section7.Proofs.CurReceiverBadPrefix
public import ChaosF.Section7.Proofs.CurReceiverConfidence
public import ChaosF.Section7.Proofs.CurCapScale
public import ChaosF.Section6.Proofs.CoarseLawTransport
public import ChaosF.Section7.Proofs.OutFarRow
public import ChaosF.Section6.Proofs.PiAdd

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
/-- Centred far prefix on the hatted array without any velocity
restriction. Integrate the instantaneous good-time statement; the
exceptional duration is polynomially negligible. -/
theorem cur_receiver_far_event (P : Prof) (hP : P.Ok) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (Bs : ℕ→ℝ) (T pad Cf cf a : ℝ) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∃ N₀ : ℕ,∀ F : Pred,∀ N≥N₀,∀ L : Restart N,∀ Λ,
      F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F Λ → L.InnerL → F.E.ε N≤rCur L/16 →
      ∃ G : Set (Config N),SampleGood a 1 (Measure.pi fun _ : Fin N=>F.hatLaw N L.I.a) G ∧
        ∀ Z∈G,∀ i,∀ t∈Icc L.I.a L.I.b,
          ‖∫ u in L.I.a..t,
            (∑ j∈Finset.univ.erase i,charge N • outForce χ F.E.ζ (F.E.ε N)
              (scD N*likelihoodScale N^(1/3:ℝ)) (F.rel L.I.a Z i j u).1) -
              ChaosF.E F.E.f u (F.path L.I.a Z i u).1‖≤
                C*L.I.h*(scD N*likelihoodScale N^(1/3:ℝ)) := by
  classical
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,fun F N _ L Λ hF _ _ _=>(hCf hF.env.data.C_pos).elim⟩
  obtain ⟨D,hD,Nl,hl⟩ := coarse_laws P hP Bs T pad Cf cf
  obtain ⟨C,hC,hInst⟩ := cur_receiver_far_instant χ hχ Cf cf D (a+5) hCf hD.le (by positivity)
  obtain ⟨Nlog,hlog⟩ := out_far_threshold
  obtain ⟨Nr,hr⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small D (501919*eta) 1 0 (by norm_num [eta]) one_pos)
  refine ⟨C+16+Cf,by positivity,Nl+Nlog+Nr,?_⟩
  intro F N hN L Λ hF hL hI hεr
  have hN2 := hF.two
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  let R := scD N*likelihoodScale N^(1/3:ℝ)
  let q := charge N
  let δ := (N:ℝ)^(-(4:ℝ))
  obtain ⟨hrpos,hrR,hR1,_,hRr,hqR,hRcube,_⟩ := cur_receiver_scales hN2
  obtain ⟨hrc,hdc⟩ := cur_scales_exact hN2 L hI
  have hRpos : 0<R := hrpos.trans_le hrR
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hεR : F.E.ε N≤R/16 := by rw [hrc] at hεr; linarith
  have hh : 0<L.I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  have hDr : D*scRf N≤1 := by
    have H := hr N (by omega)
    rw [pow_zero,mul_one] at H
    unfold scRf powScale
    convert H using 1 <;> norm_num
  let μ := F.hatLaw N L.I.a
  obtain ⟨hprob,hlo,hhi,_⟩ := hl F N L.I.a (by omega) hF μ (Or.inl rfl)
  letI := hprob
  let M := Measure.pi fun _ : Fin N=>μ
  let K := outForce χ F.E.ζ (F.E.ε N) R
  let k := fun t : ℝ=>min L.I.b (max L.I.a t)
  have hk' (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : k t=t := by simp [k,max_eq_right ht.1,min_eq_right ht.2]
  have hwin (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : t∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,ht.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hL.suffix,hL.stop,ht.2,hF.env.data.pad_pos]⟩
  have haW := hwin L.I.a ⟨le_rfl,hL.order⟩
  let Y := curFarRow F L χ
  have hYm (i : Fin N) : Measurable (fun p=>Y p i) := cur_far_row_meas L P Bs T pad Cf cf Λ hF hL χ hχ hε i
  let path := fun p : ℝ×Config N=>fun i=>F.E.φ (k p.1) L.I.a (p.2 i)
  have hY (v : ℝ) (Z : Config N) (i : Fin N) : Y (v,Z) i=
    (∑ j∈Finset.univ.erase i,q • K ((path (v,Z) i).1-(path (v,Z) j).1))-ChaosF.E F.E.f (k v) (path (v,Z) i).1 := rfl
  let B : Set (ℝ×Config N) := ⋃ i,{p | C*R<‖Y p i‖}
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun i=>measurableSet_lt measurable_const (hYm i).norm
  have hb (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : M {Z | (t,Z)∈B}≤ENNReal.ofReal (δ*Real.exp (-a*likelihoodScale N)) := by
    let φ := F.E.φ t L.I.a
    let ν := μ.map φ
    obtain ⟨hφ,hmap⟩ := coarse_reference_transport hF.env.data hF.env.flow haW (hwin t ht)
    haveI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).mpr hprob
    obtain ⟨hlo',hhi'⟩ := coarse_law_transport hF.env.data hF.env.flow haW (hwin t ht) μ _ _ hlo hhi
    obtain ⟨G,hGm,hGp,hG⟩ := hInst hN2 hF.env.data (hwin t ht) hF.env.cut hε hRpos hεR hRcube hqR hDr hRr ν hlo' hhi'
    let tr := fun Z : Config N=>fun i=>φ (Z i)
    have htr : Measurable tr := Measurable.of_eval fun i=>hφ.measurable.comp (measurable_pi_apply i)
    have htrmap : M.map tr=Measure.pi fun _ : Fin N=>ν := Measure.pi_map_pi (fun _=>hφ.measurable.aemeasurable)
    have hsub : {Z | (t,Z)∈B}⊆tr ⁻¹' Gᶜ := by
      intro Z hZ
      obtain ⟨i,hi⟩ := mem_iUnion.mp hZ
      intro hgood
      have H := hG (tr Z) hgood i
      change C*R<‖Y (t,Z) i‖ at hi
      rw [hY] at hi
      simp only [path,hk' t ht] at hi
      exact (not_lt_of_ge H) hi
    refine (measure_mono hsub).trans ?_
    rw [←Measure.map_apply htr hGm.compl,htrmap]
    exact hGp.trans (ENNReal.ofReal_le_ofReal (cur_receiver_confidence hN2 a (hlog N (by omega) hN2).1))
  obtain ⟨G,hGm,hGp,hG⟩ := cur_receiver_bad_time M L.I.a L.I.b L.I.h δ (Real.exp (-a*likelihoodScale N))
    hL.order hh hL.len (Real.rpow_pos_of_pos hn _) (Real.exp_pos _).le B hBm hb
  refine ⟨G,⟨hGm,by simpa only [one_mul] using hGp⟩,?_⟩
  intro Z hZ i t ht
  let bad := {u : ℝ | (u,Z)∈B}
  have hbadm : MeasurableSet bad := hBm.preimage (measurable_id.prodMk measurable_const)
  have hbad : volume (bad∩Icc L.I.a L.I.b)≤ENNReal.ofReal (L.I.h*δ) := by
    have h := hG Z hZ
    have he : bad∩Icc L.I.a L.I.b={t∈Icc L.I.a L.I.b | (t,Z)∈B} := by
      ext u; simp [bad,and_comm]
    rw [he]
    exact h
  have hYcap (u : ℝ) (hu : u∈Icc L.I.a L.I.b) : ‖Y (u,Z) i‖≤16/R^2+Cf := by
    rw [hY]
    have hE := hF.env.data.field_score_derivatives u (hwin u hu) ((path (u,Z) i).1,0) 0 (by omega)
    simp only [norm_iteratedFDeriv_zero] at hE
    rw [hk' u hu]
    have hE' : ‖ChaosF.E F.E.f u (path (u,Z) i).1‖≤Cf := by linarith [norm_nonneg (score F.E.f u ((path (u,Z) i).1,0))]
    have hrow : ‖∑ j∈Finset.univ.erase i,q • K ((path (u,Z) i).1-(path (u,Z) j).1)‖≤16/R^2 := by
      calc
        _ ≤ ∑ j∈Finset.univ.erase i,‖q • K ((path (u,Z) i).1-(path (u,Z) j).1)‖ := norm_sum_le _ _
        _ ≤ ∑ _j∈Finset.univ.erase i,q*(16/R^2) := Finset.sum_le_sum fun j _=>by
          rw [norm_smul,Real.norm_of_nonneg (by unfold q charge; positivity)]
          exact mul_le_mul_of_nonneg_left (xt_out_le hχ hF.env.cut hε hRpos _).2 (by unfold q charge; positivity)
        _ ≤ (N:ℝ)*(q*(16/R^2)) := by
          rw [Finset.sum_const,nsmul_eq_mul]
          have hcard : ((Finset.univ.erase i).card:ℝ)≤(N:ℝ) := by
            exact_mod_cast (show (Finset.univ.erase i).card≤N from by simpa using Finset.card_le_univ (Finset.univ.erase i))
          exact mul_le_mul_of_nonneg_right hcard (by unfold q charge; positivity)
        _ = _ := by unfold q charge; field_simp
    exact (norm_sub_le _ _).trans (add_le_add hrow hE')
  have hgood (u : ℝ) (hu : u∈Icc L.I.a L.I.b) (hnot : u∉bad) : ‖Y (u,Z) i‖≤C*R := by
    by_contra! hh
    exact hnot (mem_iUnion.mpr ⟨i,hh⟩)
  have H := cur_receiver_bad_prefix (fun u=>Y (u,Z) i) L.I.a L.I.b L.I.h δ (C*R) (16/R^2+Cf)
    hL.order hh.le hL.len (Real.rpow_nonneg hn.le _) (by positivity) (by positivity) bad hbadm hbad hYcap hgood t ht
  have hδM : δ*(16/R^2+Cf)≤(16+Cf)*R := by
    have hδq : δ=q^4 := by unfold δ q charge; rw [Real.rpow_neg hn.le,inv_pow]; congr 1; exact Real.rpow_natCast (N:ℝ) 4
    rw [hδq]
    have hq0 : 0≤q := by unfold q charge; positivity
    have hq1 : q≤1 := by unfold q charge; exact inv_le_one_of_one_le₀ hn1
    have hqq : q^4≤q := by nlinarith [mul_nonneg (pow_nonneg hq0 3) (sub_nonneg.mpr hq1),mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq1),mul_nonneg hq0 (sub_nonneg.mpr hq1)]
    have hδR : q^4≤R := hqq.trans hqR
    have hδR' : q^4/R^2≤R := by
      apply (div_le_iff₀ (sq_pos_of_pos hRpos)).mpr
      calc
        q^4≤q^3 := by nlinarith [mul_nonneg (pow_nonneg hq0 3) (sub_nonneg.mpr hq1)]
        _ ≤ R^3 := pow_le_pow_left₀ hq0 hqR _
        _ = _ := by ring
    calc
      _ = 16*(q^4/R^2)+Cf*q^4 := by ring
      _ ≤ 16*R+Cf*R := add_le_add (mul_le_mul_of_nonneg_left hδR' (by norm_num)) (mul_le_mul_of_nonneg_left hδR hCf.le)
      _ = _ := by ring
  have hactual : (∫ u in L.I.a..t,Y (u,Z) i)=∫ u in L.I.a..t,
    (∑ j∈Finset.univ.erase i,charge N • K (F.rel L.I.a Z i j u).1)-ChaosF.E F.E.f u (F.path L.I.a Z i u).1 := by
    rw [intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hu' : u∈Icc L.I.a L.I.b := ⟨hu.1.le,hu.2.trans ht.2⟩
    change Y (u,Z) i=(∑ j∈Finset.univ.erase i,charge N • K (F.rel L.I.a Z i j u).1)-ChaosF.E F.E.f u (F.path L.I.a Z i u).1
    rw [hY]
    simp only [path,hk' u hu',q,Pred.rel,Pred.path,Prod.fst_sub]
  rw [←hactual]
  exact H.trans ((mul_le_mul_of_nonneg_left (add_le_add (le_refl (C*R)) hδM) hh.le).trans_eq (show L.I.h*(C*R+(16+Cf)*R)=(C+16+Cf)*L.I.h*R by ring))

end ChaosF.Proofs
