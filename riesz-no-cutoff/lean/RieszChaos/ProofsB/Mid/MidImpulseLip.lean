module

public import RieszChaos.ProofsB.Mid.MidLocalGlobal

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set MeasureTheory
open scoped ENNReal Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Raw annulus is continuous on phase pairs, including at the origin
and the two cutoff transitions. -/
theorem mid_annulus_raw_continuous {α c B ν : ℝ} {χ : ℝ→ℝ} (hα : 1<α)
    (hχ : SmoothCutoff χ) (hc : 0<c) (hB : c≤B) (hν : 0<ν) :
    Continuous (fun p : Phase×Phase=>midAnnulusRaw α χ c B ν p.1 p.2) := by
  have hχc := hχ.contDiffOn.continuousOn
  have hc1 : Continuous (fun p : Phase×Phase=>‖p.1.2-p.2.2‖/ν) :=
    (continuous_fst.snd.sub continuous_snd.snd).norm.div_const ν
  have hχ' : Continuous (fun p : Phase×Phase=>χ (‖p.1.2-p.2.2‖/ν)) := by
    rw [←continuousOn_univ]
    exact hχc.comp hc1.continuousOn (fun p _=>show 0≤‖p.1.2-p.2.2‖/ν from by positivity)
  have hF : Continuous (midAnnulusSpace α χ c B) :=
    (rk_regKernel_contDiff hα hχ hc).continuous.sub (rk_regKernel_contDiff hα hχ (hc.trans_le hB)).continuous
  have hF' : Continuous (fun p : Phase×Phase=>midAnnulusSpace α χ c B (p.1.1-p.2.1)) :=
    hF.comp (continuous_fst.fst.sub continuous_snd.fst)
  have H : Continuous (fun p : Phase×Phase=>(1-χ (‖p.1.2-p.2.2‖/ν)) • midAnnulusSpace α χ c B (p.1.1-p.2.1)) :=
    (continuous_const.sub hχ').smul hF'
  convert H using 1
  funext p
  exact mid_annulus_raw_factor hc hB p.1 p.2

/-- Impulse with a bounded continuous clock (in particular the
triangular clock in N1). -/
noncomputable def midRawImpulse (α : ℝ) (χ : ℝ→ℝ) (c B ν L s : ℝ)
    (Φ : ℝ→ℝ→Phase→Phase) (w : ℝ→ℝ) (z z' : Phase) : Pos :=
  ∫ u in (0:ℝ)..L, w u • midAnnulusRaw α χ c B ν (Φ (s+u) s z) (Φ (s+u) s z')

/-- The true raw annular impulse is globally Lipschitz in the common
velocity with scale L³ c^-α / ν. No differentiability of characteristics
in the phase input is assumed: local differences and residence suffice. -/
theorem mid_raw_impulse_common_lip {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ 0≤C ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0<L→L≤L₀→s+L≤T+1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ w : ℝ→ℝ, Continuous w→(∀ u∈Icc 0 L,|w u|≤1)→
      ∀ x y v v' b : Pos,
      ‖midRawImpulse α χ c B ν L s Φ w (x,v') (y,v'+b)-
        midRawImpulse α χ c B ν L s Φ w (x,v) (y,v+b)‖≤
        C*(L^3*c^(-α)/ν)*‖v'-v‖ := by
  obtain ⟨K,hK,HK⟩ := mid_common_velocity_variation hbase hframe
  obtain ⟨D,hD,HD⟩ := mid_annulus_raw_difference hα hχ
  obtain ⟨L₀,hL₀,HS⟩ := mid_singular_active_integral hbase hframe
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
