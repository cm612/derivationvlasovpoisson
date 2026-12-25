module
public import ChaosF.Section7.Proofs.CurSlowTime
public import ChaosF.Section7.Proofs.CurSlowIntegrable
public import ChaosF.Section7.Proofs.CurSlowOmit
public import ChaosF.Section7.Proofs.CurScaledExponents
public import ChaosF.Section6.Proofs.PairCapScales
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Metric S6 S7 Filter
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
theorem cur_slow_pointwise {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (hP : P.Ok)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hε : 0<F.E.ε N) (hερ : F.E.ε N≤scRho N) (hb : 0<scBf N) (hρb : scRho N≤scBf N)
    (hv : 2*Cf*scTau N≤scBf N/2) (Z : Config N) (i j : Fin N) (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
    |(1-P.ω (‖(F.rel L.I.a Z i j F.α).2‖/scBf N))*
      inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1)
        (score F.E.f t (F.path L.I.a Z i t)-score F.E.f t (F.path L.I.a Z j t))|≤
      (3*Cf*scBf N)*curSlowInstant (fineK F.E F.Kt N) (scBf N) (F.path L.I.a Z i t) (F.path L.I.a Z j t) := by
  classical
  let b := scBf N
  let K := fineK F.E F.Kt N
  let w := ‖(F.rel L.I.a Z i j F.α).2‖
  let ν := volume.restrict (Icc L.I.a L.I.b)
  let G := fun t=>curSlowInstant K b (F.path L.I.a Z i t) (F.path L.I.a Z j t)
  let W := fun t=>(1-P.ω (w/b))*inner ℝ (K (F.rel L.I.a Z i j t).1)
    (score F.E.f t (F.path L.I.a Z i t)-score F.E.f t (F.path L.I.a Z j t))
  have hC := hF.env.data.C_pos
  have hq : 0≤charge N := by unfold charge; positivity
  have ha : L.I.a∈Icc 0 F.E.T := ⟨hF.ok.start.trans hL.start,hL.order.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hb' : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  change |W t|≤(3*Cf*b)*G t
  have hG0 : 0≤G t := by unfold G curSlowInstant; rw [Set.indicator_apply]; split <;> simp [norm_nonneg]
  by_cases hw : 2*b≤w
  · have hω : P.ω (w/b)=1 := hP.ω.2.2.2 _ ((le_div_iff₀ hb).mpr hw)
    rw [show W t=0 by simp [W,hω],abs_zero]
    exact mul_nonneg (by positivity) hG0
  have hsub : t∈Icc F.α F.θ := ⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hrel := cap_rel_vel_bound L.I.a Z P Bs T pad Cf cf hF i j t hsub
  have hrelvel : ‖(F.rel L.I.a Z i j t).2‖≤3*b := by
    have ht := norm_add_le ((F.rel L.I.a Z i j t).2-(F.rel L.I.a Z i j F.α).2) ((F.rel L.I.a Z i j F.α).2)
    rw [sub_add_cancel] at ht
    linarith
  have hwin : t∈paddedWindow F.E.T pad := ⟨by linarith [ht.1,ha.1,hF.env.data.pad_pos],by linarith [ht.2,hb',hF.env.data.pad_pos]⟩
  have hω := hP.ω.2.1 (w/b)
  by_cases hx : scRho N≤‖(F.rel L.I.a Z i j t).1‖
  · unfold W
    have hzero : K (F.rel L.I.a Z i j t).1=0 := cap_fine_support hF.env.cut hF.ok.smoothed hε hερ hx
    rw [hzero,inner_zero_left,mul_zero,abs_zero]
    exact mul_nonneg (by positivity) hG0
  · have hscore := RepulsiveChaos.shell_score_lip hF.env.data.toRepulsive hwin (F.path L.I.a Z i t) (F.path L.I.a Z j t)
    have hphase : ‖F.rel L.I.a Z i j t‖≤3*b := by rw [Prod.norm_def]; exact max_le (by linarith) hrelvel
    have hscore' := hscore.trans (mul_le_mul_of_nonneg_left hphase hC.le)
    have hG' : G t=‖K (F.rel L.I.a Z i j t).1‖ := by
      unfold G curSlowInstant
      rw [Set.indicator_of_mem]
      · rw [mul_one]; rfl
      · rw [Metric.mem_ball,dist_comm,dist_eq_norm]
        change ‖(F.rel L.I.a Z i j t).2‖<4*b
        linarith
    rw [hG']
    unfold W
    rw [abs_mul,abs_of_nonneg (by linarith : 0≤1-P.ω (w/b))]
    calc
      _ ≤ |inner ℝ (K (F.rel L.I.a Z i j t).1)
          (score F.E.f t (F.path L.I.a Z i t)-score F.E.f t (F.path L.I.a Z j t))| :=
        mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      _ ≤ _ := (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hscore' (norm_nonneg _)).trans_eq (by ring))

set_option maxHeartbeats 600000 in
theorem cur_slow_instant_integrable {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (hP : P.Ok)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hε : 0<F.E.ε N) (hερ : F.E.ε N≤scRho N) (hb : 0<scBf N) (hρb : scRho N≤scBf N)
    (hv : 2*Cf*scTau N≤scBf N/2) (Z : Config N) (i j : Fin N) :
    IntegrableOn (fun t=>curSlowInstant (fineK F.E F.Kt N) (scBf N)
      (F.path L.I.a Z i t) (F.path L.I.a Z j t)) (Icc L.I.a L.I.b) := by
  classical
  let b := scBf N
  let K := fineK F.E F.Kt N
  let w := ‖(F.rel L.I.a Z i j F.α).2‖
  let ν := volume.restrict (Icc L.I.a L.I.b)
  let G := fun t=>curSlowInstant K b (F.path L.I.a Z i t) (F.path L.I.a Z j t)
  let W := fun t=>(1-P.ω (w/b))*inner ℝ (K (F.rel L.I.a Z i j t).1)
    (score F.E.f t (F.path L.I.a Z i t)-score F.E.f t (F.path L.I.a Z j t))
  have hC := hF.env.data.C_pos
  have hq : 0≤charge N := by unfold charge; positivity
  have ha : L.I.a∈Icc 0 F.E.T := ⟨hF.ok.start.trans hL.start,hL.order.trans (hL.suffix.trans (hL.stop.trans hF.ok.stop))⟩
  have hb' : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hpath (i : Fin N) := pi_path_cont L.I.a Z pad Cf cf hF.env ha ha.1 hb' i
  have hKc : Continuous K := (pi_core_continuous hF.env.cut hε).sub hF.ok.smoothed.smooth.continuous
  have hKcap (w : Pos) : ‖K w‖≤(2+max 0 (Bs 0))/(F.E.ε N)^2 :=
      (cap_fine_bound hF.env.cut hF.ok.smoothed hε hερ _).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hε.le (le_max_left _ _) 2))
  exact cur_slow_instant_on (F.path L.I.a Z i) (F.path L.I.a Z j) K hKc b L.I.a L.I.b _
    (by positivity) hKcap (hpath i) (hpath j)

set_option maxHeartbeats 600000 in
theorem cur_slow_domination {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (hP : P.Ok)
    (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hε : 0<F.E.ε N) (hερ : F.E.ε N≤scRho N) (hb : 0<scBf N) (hρb : scRho N≤scBf N)
    (hv : 2*Cf*scTau N≤scBf N/2) (Z : Config N) (i j : Fin N) :
    charge N*|∫ t in L.I.a..L.I.b, (1-P.ω (‖(F.rel L.I.a Z i j F.α).2‖/scBf N))*
      inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1)
        (score F.E.f t (F.path L.I.a Z i t)-score F.E.f t (F.path L.I.a Z j t))|≤
      curSlowKernel F L Cf (Z i) (Z j) := by
  classical
  let b := scBf N
  let K := fineK F.E F.Kt N
  let w := ‖(F.rel L.I.a Z i j F.α).2‖
  let ν := volume.restrict (Icc L.I.a L.I.b)
  let G := fun t=>curSlowInstant K b (F.path L.I.a Z i t) (F.path L.I.a Z j t)
  let W := fun t=>(1-P.ω (w/b))*inner ℝ (K (F.rel L.I.a Z i j t).1)
    (score F.E.f t (F.path L.I.a Z i t)-score F.E.f t (F.path L.I.a Z j t))
  have hC := hF.env.data.C_pos
  have hq : 0≤charge N := by unfold charge; positivity
  have hGi : Integrable G ν := cur_slow_instant_integrable L P hP Bs T pad Cf cf Λ hF hL hε hερ hb hρb hv Z i j
  have hW (t : ℝ) (ht : t∈Icc L.I.a L.I.b) : |W t|≤(3*Cf*b)*G t :=
    cur_slow_pointwise L P hP Bs T pad Cf cf Λ hF hL hε hερ hb hρb hv Z i j t ht
  change charge N*|∫ t in L.I.a..L.I.b,W t|≤_
  rw [intervalIntegral.integral_of_le hL.order,←integral_Icc_eq_integral_Ioc]
  have h := norm_integral_le_of_norm_le (μ:=ν) (f:=W) (hGi.const_mul (3*Cf*b))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; rw [Real.norm_eq_abs]; exact hW t ht)
  have h' : |∫ t,W t ∂ν|≤(3*Cf*b)*(∫ t,G t ∂ν) := by
    have he : (∫ t,(3*Cf*b)*G t ∂ν)=(3*Cf*b)*(∫ t,G t ∂ν) := integral_const_mul _ _
    change |∫ t,W t ∂ν|≤(∫ t,(3*Cf*b)*G t ∂ν) at h
    exact h.trans_eq he
  have he : curSlowKernel F L Cf (Z i) (Z j)=charge N*((3*Cf*b)*(∫ t,G t ∂ν)) := by
    unfold curSlowKernel G ν b Pred.path
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left h' hq

set_option maxHeartbeats 600000 in
theorem cur_slow_proof (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (a : ℝ) (ha : 0<a) (Cl : ℝ) (ml : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → L.Ok F (Cl * logScale N ^ ml) → L.InnerL →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f L.I.a N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∑ i ∈ Finset.univ \ O, ∑ j ∈ (Finset.univ \ O).erase i, charge N * |∫ t in L.I.a..L.I.b, (1 - P.ω (‖(F.rel L.I.a Z i j F.α).2‖ / scBf N)) *
          inner ℝ (fineK F.E F.Kt N (F.rel L.I.a Z i j t).1) (score F.E.f t (F.path L.I.a Z i t) - score F.E.f t (F.path L.I.a Z j t))| ≤ tiny L c := by
  obtain ⟨B,hB,k,No,ho⟩ := cur_small_mass_omit (α:=Phase) a ha
  obtain ⟨Ns,hs⟩ := cap_scales Cf
  let C := 3*Cf^2*(4*Real.pi*(2+max 0 (Bs 0)))*64*RepulsiveChaos.ballVol
  obtain ⟨Nm,hm⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small C (16066*eta) 1 0 (by norm_num [eta]) one_pos)
  obtain ⟨Na,habs⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small B (5000*eta) 1 k (by norm_num [eta]) one_pos)
  refine ⟨B,5000*eta,hB,by norm_num [eta],k,No+Ns+Nm+Na,?_⟩
  intro F N L hNN hF hL hI
  have hN := hF.two
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh : 0<L.I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hn _
  obtain ⟨hε,hρ,hR,hτ,hb,hερ,hρR,hv,hspace⟩ := hs N (by omega) F.E.β hF.env.beta
  obtain ⟨hDm,hDs,hDb,hDr⟩ := cur_slow_kernel_mass L P Bs T pad Cf cf _ hF hL hε hερ hρ hb hh
  let s := scH N*(N:ℝ)^(-10000*eta)
  have hs0 : 0<s := by unfold s scH powScale; positivity
  let M := charge N*(3*Cf*scBf N)*L.I.h*((2+max 0 (Bs 0))/(F.E.ε N)^2)
  have hM : 0≤M := by unfold M charge; positivity [hF.env.data.C_pos.le]
  have hscale : C*(charge N*L.I.h*scRho N*scBf N^4)≤s*likelihoodScale N/(N:ℝ)^2 := by
    rw [hI.1]
    have h := cur_slow_exponent hN
    change charge N*scH N*scRho N*scBf N^4=(N:ℝ)^(-16066*eta)*(s*likelihoodScale N/(N:ℝ)^2) at h
    rw [h,←mul_assoc]
    have hsave := hm N (by omega)
    rw [pow_zero,mul_one] at hsave
    exact mul_le_of_le_one_left (by unfold likelihoodScale; positivity) (by simpa only [neg_mul] using hsave)
  have haW : L.I.a∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hL.start,hF.env.data.pad_pos],by linarith [hL.order,hL.suffix,hL.stop,hF.ok.stop,hF.env.data.pad_pos]⟩
  let μ := markLaw F.E.f L.I.a
  letI : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hF.env.data.toRepulsive _ haW).1
  obtain ⟨G,hGm,hGp,hG⟩ := ho N (by omega) hN μ (curSlowKernel F L Cf) s M hs0 hM hDm hDs hDb
    (fun z=>(hDr z).trans ((show C*charge N*L.I.h*scRho N*scBf N^4=C*(charge N*L.I.h*scRho N*scBf N^4) by ring).le.trans hscale))
  refine ⟨G,⟨hGm,?_⟩,?_⟩
  · change (Measure.pi (fun _ : Fin N=>μ)) Gᶜ≤_
    simpa only [one_mul] using hGp
  intro Z hZ
  obtain ⟨O,hO,hSum⟩ := hG Z hZ
  refine ⟨O,hO,?_⟩
  have hρb : scRho N≤scBf N := by linarith
  have hv' : 2*Cf*scTau N≤scBf N/2 := by linarith [show 0≤scRf N/scTau N by positivity]
  refine (Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>
    cur_slow_domination L P hP Bs T pad Cf cf _ hF hL hε hερ hb hρb hv' Z i j).trans (hSum.trans ?_)
  have hpower : (N:ℝ)^(-5000*eta)*(N:ℝ)^(-5000*eta)=(N:ℝ)^(-10000*eta) := by rw [←Real.rpow_add hn]; congr 1; ring
  calc
    s*(B*logScale N^k*likelihoodScale N) =
      (B*logScale N^k*(N:ℝ)^(-5000*eta))*tiny L (5000*eta) := by
        unfold s tiny
        rw [hI.1,←hpower]
        ring
    _ ≤ _ := mul_le_of_le_one_left (by unfold tiny likelihoodScale; positivity) (by simpa only [neg_mul,logScale] using habs N (by omega))

end ChaosF.Proofs
