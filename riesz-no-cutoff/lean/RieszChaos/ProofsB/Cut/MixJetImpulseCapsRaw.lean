module

public import RieszChaos.ProofsB.Cut.MixJetAnnulusVariation
public import RieszChaos.ProofsB.Mid.MidCenteredBounds

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Interval
set_option maxHeartbeats 700000 in
theorem cut_mix_active_residence {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hfieldData : UniformBoundedLipschitzField α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ r ν : ℝ,0<r→0<ν→
      let E := {u : ℝ|u∈Icc 0 L ∧ ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤r ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖}
      volume E≤ENNReal.ofReal (10*r/ν) := by
  obtain ⟨M,hM,hLip⟩ := cut_mix_flow_lip hfieldData hframe
  obtain ⟨K,hK,hfield⟩ := hfieldData.lipschitz
  let D := K*M
  have hD : 0≤D := mul_nonneg hK hM
  let L₀ := min 1 (1/(2*(1+D)))
  have hL₀ : 0<L₀ := by unfold L₀; positivity
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ hsL z z' r ν hr hν E
  have hL1 : L≤1 := hLL₀.trans (min_le_left _ _)
  have hLD : D*L≤1/2 := by
    have hl := hLL₀.trans (min_le_right _ _)
    have H := (le_div_iff₀ (show 0<2*(1+D) by positivity)).mp hl
    nlinarith
  let Y (u : ℝ) := (Φ (s+u) s z).1-(Φ (s+u) s z').1
  let W (u : ℝ) := (Φ (s+u) s z).2-(Φ (s+u) s z').2
  have hwin (u : ℝ) (hu : u∈Icc 0 L) : s+u∈profileTimeInterval T := ⟨by linarith [hs.1,hu.1],by linarith [hu.2]⟩
  have hdiam (a b : ℝ) (ha : a∈E) (hb : b∈E) (hab : a≤b) : b-a≤5*r/ν := by
    obtain ⟨haI,haY,haW⟩ := ha
    obtain ⟨hbI,hbY,hbW⟩ := hb
    have hab0 : 0≤b-a := sub_nonneg.mpr hab
    have habL : b-a≤L := by linarith [haI.1,hbI.2]
    have hsub : Icc a b⊆Icc 0 L := Icc_subset_Icc haI.1 hbI.2
    have hWder (u : ℝ) (hu : u∈Icc a b) :
        HasDerivWithinAt W (rieszField α f (s+u) (Φ (s+u) s z).1-rieszField α f (s+u) (Φ (s+u) s z').1) (Icc a b) u := by
      have hU := hwin u (hsub hu)
      have hd (q : Phase) := hframe.characteristics.deriv (s+u) hU s hs q
      have hx : MapsTo (fun t : ℝ=>s+t) (Icc a b) (profileTimeInterval T) := fun t ht=>hwin t (hsub ht)
      have hshift : HasDerivWithinAt (fun t : ℝ=>s+t) 1 (Icc a b) u := by
        exact ((hasDerivAt_id u).const_add s).hasDerivWithinAt
      have H (q : Phase) : HasDerivWithinAt (fun t=>Φ (s+t) s q) (vlasovField α f (s+u) (Φ (s+u) s q)) (Icc a b) u := by
        have HH := (hd q).scomp u hshift hx
        rw [one_smul] at HH
        convert HH using 1 <;> rfl
      have hp (q : Phase) := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (H q)
      exact (hp z).sub (hp z')
    have hYder (u : ℝ) (hu : u∈Icc a b) : HasDerivWithinAt Y (W u) (Icc a b) u := by
      have hU := hwin u (hsub hu)
      have hd (q : Phase) := hframe.characteristics.deriv (s+u) hU s hs q
      have hx : MapsTo (fun t : ℝ=>s+t) (Icc a b) (profileTimeInterval T) := fun t ht=>hwin t (hsub ht)
      have hshift : HasDerivWithinAt (fun t : ℝ=>s+t) 1 (Icc a b) u := by
        exact ((hasDerivAt_id u).const_add s).hasDerivWithinAt
      have H (q : Phase) : HasDerivWithinAt (fun t=>Φ (s+t) s q) (vlasovField α f (s+u) (Φ (s+u) s q)) (Icc a b) u := by
        have HH := (hd q).scomp u hshift hx
        rw [one_smul] at HH
        convert HH using 1 <;> rfl
      have hp (q : Phase) := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (H q)
      exact (hp z).sub (hp z')
    have hYbound (u : ℝ) (hu : u∈Icc a b) : ‖Y u‖≤M*(r+‖W a‖) := by
      have hcomp (q : Phase) : Φ (s+u) s q=Φ (s+u) (s+a) (Φ (s+a) s q) :=
        (hframe.characteristics.composition (s+u) (hwin u (hsub hu)) (s+a) (hwin a haI) s hs q).symm
      have H := hLip (s+a) (hwin a haI) (s+u) ⟨by linarith [hu.1],(hwin u (hsub hu)).2⟩
        (Φ (s+a) s z) (Φ (s+a) s z')
      rw [←hcomp z,←hcomp z'] at H
      refine (norm_fst_le _).trans (H.trans (mul_le_mul_of_nonneg_left ?_ hM))
      rw [Prod.norm_def]
      exact max_le (by change ‖Y a‖≤r+‖W a‖; linarith [haY,norm_nonneg (W a)]) (by change ‖W a‖≤r+‖W a‖; linarith)
    have hE (u : ℝ) (hu : u∈Icc a b) :
        ‖rieszField α f (s+u) (Φ (s+u) s z).1-rieszField α f (s+u) (Φ (s+u) s z').1‖≤D*(r+‖W a‖) := by
      have H := hfield (s+u) (hwin u (hsub hu)) ((Φ (s+u) s z).1,0) ((Φ (s+u) s z').1,0)
      have H' : ‖rieszField α f (s+u) (Φ (s+u) s z).1-rieszField α f (s+u) (Φ (s+u) s z').1‖≤K*‖Y u‖ := by
        simpa [Y,position,phaseDist,phaseNorm,phaseNormSq,Prod.fst_sub,Prod.snd_sub,Real.sqrt_sq_eq_abs,abs_norm] using H
      exact H'.trans ((mul_le_mul_of_nonneg_left (hYbound u hu) hK).trans_eq (by unfold D; ring))
    have hWbound (u : ℝ) (hu : u∈Icc a b) : ‖W u-W a‖≤D*(r+‖W a‖)*(b-a) := by
      have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hWder hE (left_mem_Icc.mpr hab) hu
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)] at H
      exact H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 a) (by positivity))
    let R (u : ℝ) := Y u-(u-a)•W a
    have hRder (u : ℝ) (hu : u∈Icc a b) : HasDerivWithinAt R (W u-W a) (Icc a b) u :=
      (hYder u hu).sub (by simpa only [one_smul,id_eq] using (((hasDerivAt_id u).sub_const a).smul_const (W a)).hasDerivWithinAt)
    have H := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hRder hWbound (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    have hRa : R a=Y a := by simp [R]
    rw [hRa,Real.norm_eq_abs,abs_of_nonneg hab0] at H
    have H' : (b-a)*‖W a‖≤2*r+D*(r+‖W a‖)*(b-a)*(b-a) := by
      have ht := norm_sub_le (Y b-Y a) (R b-Y a)
      have he : (Y b-Y a)-(R b-Y a)=(b-a)•W a := by unfold R; abel
      rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg hab0] at ht
      have H'' := norm_sub_le (Y b) (Y a)
      linarith
    have hLD' : D*(b-a)≤1/2 := (mul_le_mul_of_nonneg_left habL hD).trans hLD
    have hL' : b-a≤1 := habL.trans hL1
    have H₁ := mul_le_mul_of_nonneg_right hLD' (show 0≤(r+‖W a‖)*(b-a) by positivity)
    have H₂ := mul_le_mul_of_nonneg_left hL' hr.le
    have H₃ : (b-a)*ν≤(b-a)*‖W a‖ := mul_le_mul_of_nonneg_left haW hab0
    apply (le_div_iff₀ hν).mpr
    nlinarith only [H',H₁,H₂,H₃]
  by_cases hne : E.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hne,measure_empty]; exact bot_le
  obtain ⟨a,ha⟩ := hne
  have hsub : E⊆Icc (a-5*r/ν) (a+5*r/ν) := by
    intro b hb
    rcases le_total a b with hab|hab
    · have H := hdiam a b ha hb hab
      exact ⟨by linarith [show 0≤5*r/ν by positivity],by linarith⟩
    · have H := hdiam b a hb ha hab
      exact ⟨by linarith,by linarith [show 0≤5*r/ν by positivity]⟩
  refine (measure_mono hsub).trans_eq ?_
  rw [Real.volume_Icc]
  congr 1
  ring


set_option maxHeartbeats 700000 in
theorem cut_mix_active_shell_integral {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hfieldData : UniformBoundedLipschitzField α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ r ν M : ℝ,0<r→0<ν→0≤M→
      ∀ b : ℝ→ℝ≥0∞,
      (∀ u, b u ≤ ({u : ℝ|u∈Icc 0 L ∧ ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤r ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun _=>ENNReal.ofReal M) u) →
      ∫⁻ u, b u ≤ ENNReal.ofReal (M*(10*r/ν)) := by
  obtain ⟨L₀,hL₀,H⟩ := cut_mix_active_residence hfieldData hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ htime z z' r ν M hr hν hM b hb
  let E : Set ℝ := {u : ℝ|u∈Icc 0 L ∧ ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤r ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖}
  have hE : volume E≤ENNReal.ofReal (10*r/ν) :=
    H s hs L hL hLL₀ htime z z' r ν hr hν
  calc
    ∫⁻ u, b u ≤ ∫⁻ u, E.indicator (fun _=>ENNReal.ofReal M) u := lintegral_mono hb
    _ ≤ ENNReal.ofReal M * volume E := lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (10*r/ν) := mul_le_mul_of_nonneg_left hE bot_le
    _ = ENNReal.ofReal (M*(10*r/ν)) := (ENNReal.ofReal_mul hM).symm


set_option maxHeartbeats 700000 in
theorem cut_mix_dyadic_active_integral {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hfieldData : UniformBoundedLipschitzField α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ c ν M p : ℝ,0<c→0<ν→0≤M→1<p→
      ∀ b : ℕ→ℝ→ℝ≥0∞,
      (∀ n, AEMeasurable (b n) volume) →
      (∀ n u, b n u ≤ ({u : ℝ|u∈Icc 0 L ∧
        ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖≤c*2^n ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun _=>ENNReal.ofReal (M*(c*2^n)^(-p))) u) →
      ∫⁻ u, ∑' n, b n u ≤ ENNReal.ofReal ((10*M*c^(1-p)/ν)/(1-(2:ℝ)^(1-p))) := by
  obtain ⟨L₀,hL₀,H⟩ := cut_mix_active_shell_integral hfieldData hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ htime z z' c ν M p hc hν hM hp b hm hb
  let K := 10*M*c^(1-p)/ν
  let q : ℝ := 2^(1-p)
  have hK : 0≤K := by unfold K; positivity
  have hq : 0≤q := by unfold q; positivity
  have hq1 : q<1 := by
    unfold q
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcalc (n : ℕ) : M*(c*2^n)^(-p)*(10*(c*2^n)/ν)=K*q^n := by
    have hr : 0<c*2^n := by positivity
    have hrp : (c*2^n)^(-p)*(c*2^n)=(c*2^n)^(1-p) := by
      calc
        _ = (c*2^n)^(-p)*(c*2^n)^(1:ℝ) := by rw [Real.rpow_one]
        _ = (c*2^n)^((-p)+1) := (Real.rpow_add hr _ _).symm
        _ = _ := by congr 1; ring
    calc
      _ = 10*M*((c*2^n)^(-p)*(c*2^n))/ν := by ring
      _ = 10*M*(c*2^n)^(1-p)/ν := by rw [hrp]
      _ = K*q^n := by
        rw [Real.mul_rpow hc.le (by positivity), ←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),
          mul_comm (n:ℝ) (1-p), Real.rpow_mul (by norm_num : 0≤(2:ℝ)), Real.rpow_natCast]
        unfold K q
        ring
  rw [lintegral_tsum hm]
  calc
    _ ≤ ∑' n, ENNReal.ofReal (K*q^n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [←hcalc]
      exact H s hs L hL hLL₀ htime z z' (c*2^n) ν (M*(c*2^n)^(-p))
        (by positivity) hν (by positivity) (b n) (hb n)
    _ = ENNReal.ofReal (∑' n, K*q^n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity)
        ((summable_geometric_of_lt_one hq hq1).mul_left K)).symm
    _ = _ := by
      rw [tsum_mul_left,tsum_geometric_of_lt_one hq hq1]
      unfold K q
      simp only [div_eq_mul_inv]


set_option maxHeartbeats 700000 in
theorem cut_mix_singular_active_integral {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hfieldData : UniformBoundedLipschitzField α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ c ν M p : ℝ,0<c→0<ν→0≤M→1<p→
      ∀ b : ℝ→ℝ≥0∞,
      (∀ u, b u ≤ ({u : ℝ|u∈Icc 0 L ∧
        c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun u=>ENNReal.ofReal (M*‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖^(-p))) u) →
      ∫⁻ u, b u ≤ ENNReal.ofReal ((10*(M*2^p)*c^(1-p)/ν)/(1-(2:ℝ)^(1-p))) := by
  obtain ⟨L₀,hL₀,H⟩ := cut_mix_dyadic_active_integral hfieldData hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ htime z z' c ν M p hc hν hM hp b hb
  let Y (u : ℝ) := ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖
  let W (u : ℝ) := ‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖
  let E (n : ℕ) : Set ℝ := {u|u∈Icc 0 L ∧ Y u≤c*2^n ∧ ν≤W u}
  let a (n : ℕ) (u : ℝ) := (E n).indicator (fun _=>ENNReal.ofReal ((M*2^p)*(c*2^n)^(-p))) u
  have hw (u : ℝ) (hu : u∈Icc 0 L) : s+u∈profileTimeInterval T :=
    ⟨by linarith [hs.1,hu.1],by linarith [hu.2]⟩
  have hφ (q : Phase) : ContinuousOn (fun u=>Φ (s+u) s q) (Icc 0 L) := by
    have H' : ContinuousOn (fun u=>Φ u s q) (profileTimeInterval T) :=
      fun u hu=>(hframe.characteristics.deriv u hu s hs q).continuousWithinAt
    exact H'.comp (continuous_const.add continuous_id').continuousOn (fun u hu=>hw u hu)
  have hY : ContinuousOn Y (Icc 0 L) := ((hφ z).fst.sub (hφ z').fst).norm
  have hW : ContinuousOn W (Icc 0 L) := ((hφ z).snd.sub (hφ z').snd).norm
  have hEm (n : ℕ) : MeasurableSet (E n) := by
    have h1 := hY.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=c*2^n))
    have h2 := hW.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a:=ν))
    have he : E n=(Icc 0 L ∩ Y ⁻¹' Iic (c*2^n)) ∩ (Icc 0 L ∩ W ⁻¹' Ici ν) := by
      ext u; simp [E]; tauto
    rw [he]
    exact (h1.inter h2).measurableSet
  have ham (n : ℕ) : AEMeasurable (a n) volume :=
    (measurable_const.indicator (hEm n)).aemeasurable
  have hmajor (u : ℝ) : b u≤∑' n, a n u := by
    apply (hb u).trans
    by_cases hactive : u∈Icc 0 L ∧ c≤Y u ∧ ν≤W u
    · have hY0 : 0<Y u := hc.trans_le hactive.2.1
      obtain ⟨n,hn₁,hn₂⟩ := exists_nat_pow_near ((le_div_iff₀ hc).mpr (by simpa using hactive.2.1)) (by norm_num : (1:ℝ)<2)
      have hn₁' : c*2^n≤Y u := by
        have hh := (le_div_iff₀ hc).mp hn₁
        linarith
      have hn₂' : Y u≤c*2^(n+1) := by
        have hh := (div_lt_iff₀ hc).mp hn₂
        linarith
      have hmem : u∈E (n+1) := ⟨hactive.1,hn₂',hactive.2.2⟩
      have hr0 : 0<c*2^(n+1) := by positivity
      have hr : c*2^(n+1)≤2*Y u := by rw [pow_succ]; linarith
      have hpow := Real.rpow_le_rpow_of_nonpos hr0 hr (show -p≤0 by linarith)
      have hpow' : (Y u)^(-p)≤2^p*(c*2^(n+1))^(-p) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hY0.le] at hpow
        have Hmul := mul_le_mul_of_nonneg_left hpow (show 0≤(2:ℝ)^p by positivity)
        rw [←mul_assoc,←Real.rpow_add (by norm_num : (0:ℝ)<2),add_neg_cancel,Real.rpow_zero,one_mul] at Hmul
        exact Hmul
      change (Set.indicator {u : ℝ|u∈Icc 0 L ∧ c≤Y u ∧ ν≤W u}
        (fun u=>ENNReal.ofReal (M*Y u^(-p))) u)≤_
      rw [indicator_of_mem hactive]
      refine le_trans ?_ (ENNReal.le_tsum (n+1))
      change _ ≤ (E (n+1)).indicator (fun _=>ENNReal.ofReal ((M*2^p)*(c*2^(n+1))^(-p))) u
      rw [indicator_of_mem hmem]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left hpow' hM).trans_eq (by ring)
    · change (Set.indicator {u : ℝ|u∈Icc 0 L ∧ c≤Y u ∧ ν≤W u}
        (fun u=>ENNReal.ofReal (M*Y u^(-p))) u)≤_
      rw [indicator_of_notMem hactive]
      exact bot_le
  refine (lintegral_mono hmajor).trans ?_
  exact H s hs L hL hLL₀ htime z z' c ν (M*2^p) p hc hν (by positivity) hp a ham (fun _ _=>le_rfl)


set_option maxHeartbeats 700000 in
theorem cut_mix_annulus_raw_impulse {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hfieldData : UniformBoundedLipschitzField α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ L₀ : ℝ,0<L₀ ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→L≤L₀→s+L≤T+1→
      ∀ z z' : Phase,∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ χ,SmoothCutoff χ →
      ∀ w : ℝ→ℝ, (∀ u∈Icc 0 L,|w u|≤1) →
      ‖∫ u in (0:ℝ)..L,w u • midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')‖≤
        (10*2^α*c^(1-α)/ν)/(1-(2:ℝ)^(1-α)) := by
  obtain ⟨L₀,hL₀,H⟩ := cut_mix_singular_active_integral hfieldData hframe
  refine ⟨L₀,hL₀,?_⟩
  intro s hs L hL hLL₀ hsL z z' c B ν hc hB hν χ hχ w hw
  let R (u : ℝ) := w u • midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')
  let b := (Ioc 0 L).indicator (fun u=>ENNReal.ofReal ‖R u‖)
  have hb (u : ℝ) : b u≤ ({u : ℝ|u∈Icc 0 L ∧
        c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
        ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} : Set ℝ).indicator
          (fun u=>ENNReal.ofReal (1*‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖^(-α))) u := by
    by_cases hu : u∈Ioc 0 L
    · have hu' : u∈Icc 0 L := ⟨hu.1.le,hu.2⟩
      have H' := mid_annulus_raw_bound (α:=α) hχ hc hB hν (Φ (s+u) s z) (Φ (s+u) s z')
      have hr : ‖R u‖≤‖midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')‖ := by
        unfold R
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw u hu')
      change (Ioc 0 L).indicator (fun u=>ENNReal.ofReal ‖R u‖) u≤_
      rw [indicator_of_mem hu]
      refine (ENNReal.ofReal_le_ofReal hr).trans ?_
      by_cases ha : c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧ ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖
      · have hm : u∈{u : ℝ|u∈Icc 0 L ∧
            c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
            ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} := ⟨hu',ha⟩
        rw [indicator_of_mem hm]
        simpa [Set.indicator,ha] using H'
      · have hm : u∉{u : ℝ|u∈Icc 0 L ∧
            c≤‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖ ∧
            ν≤‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖} := fun h=>ha h.2
        rw [indicator_of_notMem hm]
        simpa [Set.indicator,ha] using H'
    · change (Ioc 0 L).indicator (fun u=>ENNReal.ofReal ‖R u‖) u≤_
      rw [indicator_of_notMem hu]
      exact bot_le
  have hI := H s hs L hL hLL₀ hsL z z' c ν 1 α hc hν zero_le_one hα b hb
  change ‖∫ u in (0:ℝ)..L,R u‖≤_
  rw [intervalIntegral.integral_of_le hL]
  have hm := norm_integral_le_lintegral_norm (μ:=volume.restrict (Ioc 0 L)) R
  have hIe : (∫⁻ u in Ioc 0 L,ENNReal.ofReal ‖R u‖)≤
      ENNReal.ofReal ((10*2^α*c^(1-α)/ν)/(1-(2:ℝ)^(1-α))) := by
    rw [←lintegral_indicator measurableSet_Ioc]
    simpa only [one_mul] using hI
  have hq : (2:ℝ)^(1-α)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine hm.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hIe).trans_eq ?_)
  exact ENNReal.toReal_ofReal (by positivity)


set_option maxHeartbeats 700000 in
theorem cut_mix_raw_impulse_common_lip {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hfieldData : UniformBoundedLipschitzField α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ 0≤C ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0<L→L≤L₀→s+L≤T+1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ w : ℝ→ℝ, Continuous w→(∀ u∈Icc 0 L,|w u|≤1)→
      ∀ x y v v' b : Pos,
      ‖midRawImpulse α χ c B ν L s Φ w (x,v') (y,v'+b)-
        midRawImpulse α χ c B ν L s Φ w (x,v) (y,v+b)‖≤
        C*(L^3*c^(-α)/ν)*‖v'-v‖ := by
  obtain ⟨K,hK,HK⟩ := cut_mix_common_velocity_variation hfieldData hframe
  obtain ⟨D,hD,HD⟩ := mid_annulus_raw_difference hα hχ
  obtain ⟨L₀,hL₀,HS⟩ := cut_mix_singular_active_integral hfieldData hframe
  let Q := 10*(2:ℝ)^(1+α)*(2:ℝ)^α/(1-(2:ℝ)^(-α))
  have hQ : 0≤Q := by
    have hq : (2:ℝ)^(-α)<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    unfold Q; positivity
  let C := D*K*(Q+1)
  have hC : 0≤C := by unfold C; positivity
  refine ⟨L₀,C,hL₀,hC,?_⟩
  intro s hs L hL hLL₀ htime c B ν hc hB hν w hw hwb x y v v' b
  let F (v : Pos) := midRawImpulse α χ c B ν L s Φ w (x,v) (y,v+b)
  let ε := c/(2*(K+1)*L^3)
  have hε : 0<ε := by unfold ε; positivity
  apply mid_local_global_lip F hε (show 0≤C*(L^3*c^(-α)/ν) by positivity) ?_ v v'
  intro v v' hv
  let a := v'-v
  let z : Phase := (x,v)
  let z' : Phase := (y,v+b)
  let q : Phase := (x,v')
  let q' : Phase := (y,v'+b)
  let Y (u : ℝ) := ‖(Φ (s+u) s z).1-(Φ (s+u) s z').1‖
  let W (u : ℝ) := ‖(Φ (s+u) s z).2-(Φ (s+u) s z').2‖
  let E : Set ℝ := {u|u∈Icc 0 L ∧ c/2≤Y u ∧ ν≤W u}
  let M := D*K*L^3*‖a‖
  let Z := D*c^(-α)/ν*(K*L^2*‖a‖)
  have hM : 0≤M := by unfold M; positivity
  have hZ : 0≤Z := by unfold Z; positivity
  have hsmall : K*L^3*‖a‖≤c/2 := by
    have H := (le_div_iff₀ (show 0<2*(K+1)*L^3 by positivity)).mp hv
    have hnonneg : 0≤2*L^3*‖a‖ := by positivity
    nlinarith only [H,hnonneg]
  let R (u : ℝ) := w u • (midAnnulusRaw α χ c B ν (Φ (s+u) s q) (Φ (s+u) s q')-
    midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z'))
  have hφ (r : Phase) : ContinuousOn (fun u=>Φ (s+u) s r) (Icc 0 L) := by
    have H : ContinuousOn (fun u=>Φ u s r) (profileTimeInterval T) :=
      fun u hu=>(hframe.characteristics.deriv u hu s hs r).continuousWithinAt
    exact H.comp (continuous_const.add continuous_id').continuousOn
      (fun u hu=>⟨by linarith [hs.1,hu.1],by linarith [hu.2]⟩)
  have hR (r r' : Phase) : IntervalIntegrable
      (fun u=>w u • midAnnulusRaw α χ c B ν (Φ (s+u) s r) (Φ (s+u) s r')) volume 0 L := by
    have hpair : ContinuousOn (fun u : ℝ=>(Φ (s+u) s r, Φ (s+u) s r')) (Icc 0 L) := (hφ r).prodMk (hφ r')
    have hcont : ContinuousOn (fun u=>midAnnulusRaw α χ c B ν (Φ (s+u) s r) (Φ (s+u) s r')) (Icc 0 L) := by
      have H := (mid_annulus_raw_continuous hα hχ hc hB hν).comp_continuousOn hpair
      convert H using 1 <;> rfl
    have hprod : ContinuousOn (fun u=>w u • midAnnulusRaw α χ c B ν (Φ (s+u) s r) (Φ (s+u) s r')) (Icc 0 L) := by
      have H := (hw.continuousOn (s:=Icc 0 L)).smul hcont
      convert H using 1 <;> rfl
    exact hprod.intervalIntegrable_of_Icc hL.le
  have hpoint (u : ℝ) (hu : u∈Icc 0 L) : ‖R u‖≤
      (if u∈E then M*(Y u)^(-(1+α)) else 0)+Z := by
    have hx : v+a=v' := by unfold a; abel
    have hy : v+b+a=v'+b := by unfold a; abel
    obtain ⟨h1,h2⟩ := HK s hs (s+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩ x y v (v+b) a
    rw [hx,hy,add_sub_cancel_left] at h1 h2
    have hb1 : ‖(Φ (s+u) s q).1-(Φ (s+u) s q').1-
      ((Φ (s+u) s z).1-(Φ (s+u) s z').1)‖≤K*L^3*‖a‖ :=
      h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu.1 hu.2 3) hK) (norm_nonneg _))
    have hb2 : ‖(Φ (s+u) s q).2-(Φ (s+u) s q').2-
      ((Φ (s+u) s z).2-(Φ (s+u) s z').2)‖≤K*L^2*‖a‖ :=
      h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hu.1 hu.2 2) hK) (norm_nonneg _))
    have h := HD c B ν hc hB hν (Φ (s+u) s z) (Φ (s+u) s z') (Φ (s+u) s q) (Φ (s+u) s q') (hb1.trans hsmall)
    unfold R
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hwb u hu)).trans (h.trans ?_)
    apply add_le_add
    · change (if c/2≤Y u ∧ ν≤W u then _ else 0)≤_
      have he : u∈E ↔ c/2≤Y u ∧ ν≤W u := ⟨fun h=>h.2,fun h=>⟨hu,h⟩⟩
      by_cases ha : c/2≤Y u ∧ ν≤W u
      · rw [if_pos ha,if_pos (he.mpr ha)]
        exact (mul_le_mul_of_nonneg_left hb1 (by positivity)).trans_eq (by unfold M Y; ring)
      · rw [if_neg ha,if_neg (fun h=>ha (he.mp h))]
    · exact mul_le_mul_of_nonneg_left hb2 (by positivity)
  have hI : ‖F v'-F v‖=‖∫ u in (0:ℝ)..L,R u‖ := by
    unfold F midRawImpulse
    rw [←intervalIntegral.integral_sub (hR q q') (hR z z')]
    congr 2
    funext u
    exact (smul_sub _ _ _).symm
  rw [hI,intervalIntegral.integral_of_le hL.le]
  let S := E.indicator (fun u=>ENNReal.ofReal (M*(Y u)^(-(1+α))))
  let G := (Ioc 0 L).indicator (fun _=>ENNReal.ofReal Z)
  have hG : Measurable G := measurable_const.indicator measurableSet_Ioc
  have hmajor (u : ℝ) : (Ioc 0 L).indicator (fun u=>ENNReal.ofReal ‖R u‖) u≤S u+G u := by
    by_cases hu : u∈Ioc 0 L
    · have hu' : u∈Icc 0 L := ⟨hu.1.le,hu.2⟩
      rw [indicator_of_mem hu]
      have h := ENNReal.ofReal_le_ofReal (hpoint u hu')
      have hnonneg : 0≤(if u∈E then M*(Y u)^(-(1+α)) else 0) := by split_ifs <;> positivity
      rw [ENNReal.ofReal_add hnonneg hZ] at h
      refine h.trans ?_
      change _ ≤ E.indicator _ u+(Ioc 0 L).indicator _ u
      rw [indicator_of_mem hu]
      by_cases he : u∈E <;> simp [he]
    · rw [indicator_of_notMem hu]; exact bot_le
  have hS := HS s hs L hL.le hLL₀ htime z z' (c/2) ν M (1+α)
    (by positivity) hν hM (by linarith) S (fun _=>le_rfl)
  have hQeq : (10*(M*2^(1+α))*(c/2)^(1-(1+α))/ν)/(1-(2:ℝ)^(1-(1+α))) =
      Q*M*c^(-α)/ν := by
    rw [show 1-(1+α)=-α by ring,Real.div_rpow hc.le (by norm_num : 0≤(2:ℝ)),
      Real.rpow_neg (by norm_num : 0≤(2:ℝ)),div_inv_eq_mul]
    unfold Q
    rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    ring
  rw [hQeq] at hS
  have hGint : (∫⁻ u,G u)≤ENNReal.ofReal (Z*L) := by
    unfold G
    rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc,sub_zero,ENNReal.ofReal_mul hZ]
  have hmain : (∫⁻ u in Ioc 0 L,ENNReal.ofReal ‖R u‖)≤
      ENNReal.ofReal (C*(L^3*c^(-α)/ν)*‖v'-v‖) := by
    rw [←lintegral_indicator measurableSet_Ioc]
    refine (lintegral_mono hmajor).trans ?_
    rw [lintegral_add_right _ hG]
    refine (add_le_add hS hGint).trans_eq ?_
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold C M Z a
    ring
  exact (norm_integral_le_lintegral_norm (μ:=volume.restrict (Ioc 0 L)) R).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain).trans_eq (ENNReal.toReal_ofReal (by positivity)))

end RieszChaos.ProofsB
