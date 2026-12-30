module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.CurShiftAcceleration
public import ChaosF.Section7.Proofs.CurCapScale

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6 S7
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem cur_shift_position_error {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hI : L.InnerL)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Lip : ℝ≥0) (hLip : LipschitzWith Lip χ)
    (hε : 0<F.E.ε N) (hr : 0<rCur L) (hεr : F.E.ε N≤rCur L/16)
    (hRr : 32*scRf N≤rCur L) (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (i j : Fin N)
    (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
    let Z := shift Zh ξ
    let S := (Finset.univ.erase i).erase j
    let r := rCur L
    let h := L.I.h
    let C := 256*(64+4*(Lip:ℝ))
    ‖(F.corr L.I.a Z i j t).1-Tcur F L χ Zh i j t‖≤
      h^2*scRf N*(2*Cf+C*∑ k∈S,L.I.Bker F.E false r (Zh i) (Zh k))+
        h*∑ k∈S,curNearImp F L χ Z i k := by
  intro Z S r h C
  have hN := hF.two
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<h := by unfold h; rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  have hC : 0≤C := by unfold C; positivity
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have hCf := hF.env.data.C_pos
  let invB := fun k u=>(max r ‖(F.rel L.I.a Zh i k u).1‖^3)⁻¹
  let near := fun k u=>‖F.KR (F.rel L.I.a Z i k u).1-outForce χ F.E.ζ (F.E.ε N) r (F.rel L.I.a Z i k u).1‖
  let m := fun u=>2*Cf*scRf N+C*scRf N*charge N*(∑ k∈S,invB k u)+charge N*∑ k∈S,near k u
  have ha : L.I.a∈Icc 0 F.E.T := ⟨hF.ok.start.trans hL.start,hL.order.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hpZ (k : Fin N) := pi_path_cont L.I.a Z pad Cf cf hF.env ha ha.1 hb k
  have hpZh (k : Fin N) := pi_path_cont L.I.a Zh pad Cf cf hF.env ha ha.1 hb k
  have hKc : Continuous (outForce χ F.E.ζ (F.E.ε N) r) := by
    have he : outForce χ F.E.ζ (F.E.ε N) r=fun x=>(1-χ (‖x‖/(r/4))) • coreForce F.E.ζ (F.E.ε N) x := by funext x; exact xt_out_factor _ _ _ _ _
    rw [he]
    exact (continuous_const.sub (hχ.smooth.continuous.comp (continuous_norm.div_const _))).smul (pi_core_continuous hF.env.cut hε)
  have hBint (k : Fin N) : IntegrableOn (invB k) (Icc L.I.a L.I.b) := by
    have hc : ContinuousOn (fun u=>max r ‖(F.rel L.I.a Zh i k u).1‖) (Icc L.I.a L.I.b) :=
      continuousOn_const.sup' ((hpZh i).sub (hpZh k)).fst.norm
    exact ((hc.pow 3).inv₀ (fun u _=>ne_of_gt (pow_pos (hr.trans_le (le_max_left _ _)) _))).integrableOn_Icc
  have hnint (k : Fin N) : IntegrableOn (near k) (Icc L.I.a L.I.b) := by
    have hp := ((hpZ i).sub (hpZ k)).fst
    exact (((hF.ok.trunc.smooth.continuous.comp_continuousOn hp).sub (hKc.comp_continuousOn hp)).norm).integrableOn_Icc
  have hBsum : IntegrableOn (fun u=>∑ k∈S,invB k u) (Icc L.I.a L.I.b) := integrable_finsetSum _ fun k _=>hBint k
  have hnsum : IntegrableOn (fun u=>∑ k∈S,near k u) (Icc L.I.a L.I.b) := integrable_finsetSum _ fun k _=>hnint k
  have hm : IntegrableOn m (Icc L.I.a L.I.b) := (((integrableOn_const measure_Icc_lt_top.ne).add
    (hBsum.const_mul (C*scRf N*charge N)))).add (hnsum.const_mul _)
  have hm0 (u : ℝ) : 0≤m u := by
    unfold m
    have h₁ : 0≤∑ k∈S,invB k u := Finset.sum_nonneg fun k _=>by unfold invB; positivity
    have h₂ : 0≤∑ k∈S,near k u := Finset.sum_nonneg fun k _=>norm_nonneg _
    positivity
  let g := fun u=>F.acc L.I.a Z i j u-curFrozenAcc F L χ Zh i j u
  have hpt (u : ℝ) (hu : u∈Icc L.I.a t) : ‖(t-u) • g u‖≤h*m u := by
    have hu' : u∈Icc L.I.a L.I.b := ⟨hu.1,hu.2.trans ht.2⟩
    have hbound := cur_shift_acc_majorant L P Bs T pad Cf cf Λ hF hL χ hχ Lip hLip hε hr hεr hRr hexp Zh ξ hξ i j u hu'
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    exact mul_le_mul (show t-u≤h by dsimp [h]; linarith [hu.1,ht.2,hL.len]) hbound (norm_nonneg _) hh.le
  have hg : ContinuousOn g (Icc L.I.a t) := by
    have hsub : Icc L.I.a t⊆Ioo (-pad/2) (F.E.T+pad/2) := fun u hu=>⟨by linarith [hu.1,ha.1,hF.env.data.pad_pos],by linarith [hu.2,ht.2,hb,hF.env.data.pad_pos]⟩
    have hA := (cap_acc_cont L.I.a Z P Bs T pad Cf cf hF i j).mono hsub
    let E := fun u=>ChaosF.E F.E.f u (F.path L.I.a Zh i u).1
    let k := fun u : ℝ=>min L.I.b (max L.I.a u)
    have hk (u : ℝ) : k u∈Icc L.I.a L.I.b := ⟨le_min hL.order (le_max_left _ _),min_le_left _ _⟩
    have hk' (u : ℝ) (hu : u∈Icc L.I.a L.I.b) : k u=u := by unfold k; rw [max_eq_right hu.1,min_eq_right hu.2]
    have hc := dns_reference_clamped_field hF.env.data k (continuous_const.min (continuous_const.max continuous_id))
      (fun u=>⟨by linarith [(hk u).1,ha.1,hF.env.data.pad_pos],by linarith [(hk u).2,hb,hF.env.data.pad_pos]⟩)
    have hE : ContinuousOn E (Icc L.I.a L.I.b) := by
      apply (hc.continuousOn.comp (continuousOn_id.prodMk (hpZh i).fst) (fun _ _=>mem_univ _)).congr
      intro u hu
      simp [E,hk' u hu]
    have hK (k : Fin N) : ContinuousOn (fun u=>outForce χ F.E.ζ (F.E.ε N) r (F.rel L.I.a Zh i k u).1) (Icc L.I.a L.I.b) :=
      hKc.comp_continuousOn ((hpZh i).sub (hpZh k)).fst
    have hS : ContinuousOn (fun u=>∑ k∈S,outForce χ F.E.ζ (F.E.ε N) r (F.rel L.I.a Zh i k u).1) (Icc L.I.a L.I.b) :=
      continuousOn_finsetSum _ fun k _=>hK k
    have hA' : ContinuousOn (curFrozenAcc F L χ Zh i j) (Icc L.I.a L.I.b) :=
      ((show ContinuousOn (fun _ : ℝ=>charge N) (Icc L.I.a L.I.b) from continuousOn_const).smul hS).sub hE
    exact hA.sub (hA'.mono (Icc_subset_Icc le_rfl ht.2))
  have hA : ContinuousOn (F.acc L.I.a Z i j) (uIcc L.I.a t) := by
    apply (cap_acc_cont L.I.a Z P Bs T pad Cf cf hF i j).mono
    rw [uIcc_of_le ht.1]
    exact fun u hu=>⟨by linarith [hu.1,ha.1,hF.env.data.pad_pos],by linarith [hu.2,ht.2,hb,hF.env.data.pad_pos]⟩
  have hA' : ContinuousOn (curFrozenAcc F L χ Zh i j) (uIcc L.I.a t) := by
    rw [uIcc_of_le ht.1] at hA ⊢
    have H := hA.sub hg
    exact H.congr (fun u _=>by change curFrozenAcc F L χ Zh i j u=F.acc L.I.a Z i j u-g u; unfold g; abel)
  have hw : ContinuousOn (fun u : ℝ=>t-u) (uIcc L.I.a t) := (continuous_const.sub continuous_id).continuousOn
  have heq : (F.corr L.I.a Z i j t).1-Tcur F L χ Zh i j t=∫ u in L.I.a..t,(t-u) • g u := by
    change (∫ u in L.I.a..t,(t-u) • F.acc L.I.a Z i j u)-(∫ u in L.I.a..t,(t-u) • curFrozenAcc F L χ Zh i j u)=_
    have H : (∫ u in L.I.a..t,(t-u) • F.acc L.I.a Z i j u-(t-u) • curFrozenAcc F L χ Zh i j u)=_ :=
      intervalIntegral.integral_sub (hw.smul hA).intervalIntegrable (hw.smul hA').intervalIntegrable
    rw [←H]
    apply intervalIntegral.integral_congr
    intro u _
    unfold g
    change (t-u) • F.acc L.I.a Z i j u-(t-u) • curFrozenAcc F L χ Zh i j u=(t-u) • (F.acc L.I.a Z i j u-curFrozenAcc F L χ Zh i j u)
    rw [smul_sub]
  rw [heq]
  have H := guard_integral_majorant L.I.a L.I.b L.I.a t le_rfl ht.1 ht.2 _ (fun u=>h*m u)
    (hm.const_mul h) (fun u=>mul_nonneg hh.le (hm0 u)) hpt
  refine H.trans ?_
  rw [integral_const_mul]
  unfold m
  have hmass : ∫ _ : ℝ in Icc L.I.a L.I.b,2*Cf*scRf N=2*Cf*scRf N*(L.I.b-L.I.a) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hL.order,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hBsum' : IntegrableOn (fun u=>C*scRf N*charge N*(∑ k∈S,invB k u)) (Icc L.I.a L.I.b) := hBsum.const_mul _
  have hnSum' : IntegrableOn (fun u=>charge N*(∑ k∈S,near k u)) (Icc L.I.a L.I.b) := hnsum.const_mul _
  have hc := (integrableOn_const measure_Icc_lt_top.ne : IntegrableOn (fun _ : ℝ=>2*Cf*scRf N) (Icc L.I.a L.I.b))
  have hIntEq : (∫ u in Icc L.I.a L.I.b,2*Cf*scRf N+C*scRf N*charge N*(∑ k∈S,invB k u)+charge N*(∑ k∈S,near k u))=
      2*Cf*scRf N*(L.I.b-L.I.a)+
        C*scRf N*charge N*(∑ k∈S,∫ u in Icc L.I.a L.I.b,invB k u)+
        charge N*(∑ k∈S,∫ u in Icc L.I.a L.I.b,near k u) := by
    calc
      _ = (∫ u in Icc L.I.a L.I.b,2*Cf*scRf N+C*scRf N*charge N*(∑ k∈S,invB k u))+
          ∫ u in Icc L.I.a L.I.b,charge N*(∑ k∈S,near k u) := by exact integral_add (hc.add hBsum') hnSum'
      _ = (∫ u in Icc L.I.a L.I.b,2*Cf*scRf N)+(∫ u in Icc L.I.a L.I.b,C*scRf N*charge N*(∑ k∈S,invB k u))+
          ∫ u in Icc L.I.a L.I.b,charge N*(∑ k∈S,near k u) := by congr 1; exact integral_add hc hBsum'
      _ = _ := by rw [hmass,integral_const_mul,integral_const_mul,integral_finsetSum _ (fun k _=>hBint k),integral_finsetSum _ (fun k _=>hnint k)]
  rw [hIntEq]
  have heB (k : Fin N) : charge N*(∫ u in Icc L.I.a L.I.b,invB k u)=h*L.I.Bker F.E false r (Zh i) (Zh k) := by
    unfold Step.Bker invB h
    rw [intervalIntegral.integral_of_le hL.order,←integral_Icc_eq_integral_Ioc]
    change _=L.I.h*(charge N/L.I.h*(∫ u in Icc L.I.a L.I.b,(max r ‖(F.rel L.I.a Zh i k u).1‖^3)⁻¹))
    field_simp [show L.I.h≠0 from hh.ne']
  have heN (k : Fin N) : charge N*(∫ u in Icc L.I.a L.I.b,near k u)=curNearImp F L χ Z i k := rfl
  have heBs : charge N*(∑ k∈S,∫ u in Icc L.I.a L.I.b,invB k u)=h*(∑ k∈S,L.I.Bker F.E false r (Zh i) (Zh k)) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _=>heB k
  have heNs : charge N*(∑ k∈S,∫ u in Icc L.I.a L.I.b,near k u)=∑ k∈S,curNearImp F L χ Z i k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _=>heN k
  rw [mul_assoc (C*scRf N),heBs,heNs]
  have hlen := mul_le_mul_of_nonneg_left hL.len (show 0≤2*Cf*scRf N by positivity)
  change 2*Cf*scRf N*(L.I.b-L.I.a)≤2*Cf*scRf N*h at hlen
  have H' := mul_le_mul_of_nonneg_left hlen hh.le
  nlinarith only [H']

end ChaosF.Proofs
