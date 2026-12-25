module

public import ChaosF.Section4.Proofs.SttMA
public import ChaosF.Section4.Proofs.SttTop
public import ChaosF.Section4.Proofs.SttH
public import ChaosF.Section4.Proofs.SttFg
public import ChaosF.Section4.Proofs.SttLd
public import ChaosF.Section6.Proofs.PairCapKernel

/-! # `signed_to_triple`, P5: the other inner forces, `stt_InnPiece` -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open ChaosF ChaosF.S4

variable {N : ℕ}

/-- `∫_from^t (t-v) F(v) dv` is at most `h ∫_I |F|`. -/
lemma stt_duh_norm (I : Step N) {E : Env} (ht : I.InTime E.T) (hh : 0 ≤ I.h) (back : Bool) (F : ℝ → Pos)
    (hF : ContinuousOn F (Icc I.a I.b)) (t : ℝ) (htm : t ∈ Icc I.a I.b) :
    ‖stt_duh I back F t‖ ≤ I.h * ∫ v in I.a..I.b, ‖F v‖ := by
  have hfr := stt_from_mem (E := E) I ht back
  have hFn : IntervalIntegrable (fun v => I.h * ‖F v‖) volume I.a I.b :=
    (continuousOn_const.mul hF.norm).intervalIntegrable_of_Icc ht.order
  have hsub : uIcc (I.from' back) t ⊆ Icc I.a I.b := uIcc_subset_Icc hfr htm
  have h1 : ‖stt_duh I back F t‖ ≤ |∫ v in (I.from' back)..t, I.h * ‖F v‖| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_ ?_
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
      have hv' := hsub (uIoc_subset_uIcc hv)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := ht.length
      exact abs_le.2 ⟨by linarith [htm.1, hv'.2], by linarith [htm.2, hv'.1]⟩
    · exact (continuousOn_const.mul (hF.norm.mono hsub)).intervalIntegrable
  have h2 : |∫ v in (I.from' back)..t, I.h * ‖F v‖| ≤ ∫ v in I.a..I.b, I.h * ‖F v‖ := by
    have hnn : ∀ v, 0 ≤ I.h * ‖F v‖ := fun v => mul_nonneg hh (norm_nonneg _)
    have h := intervalIntegral.abs_integral_mono_interval (μ := volume) (c := I.a) (d := I.b) (a := I.from' back) (b := t)
      (f := fun v => I.h * ‖F v‖)
      (by
        rw [uIoc_of_le ht.order]
        intro v hv
        have h1 := hsub (uIoc_subset_uIcc hv)
        have h2 : v ∈ Ioc (min (I.from' back) t) (max (I.from' back) t) := hv
        exact ⟨lt_of_le_of_lt (le_min hfr.1 htm.1) h2.1, h1.2⟩)
      (ae_of_all _ hnn) hFn
    rwa [abs_of_nonneg (intervalIntegral.integral_nonneg ht.order fun v _ => hnn v)] at h
  refine (h1.trans h2).trans_eq ?_
  rw [intervalIntegral.integral_const_mul]

/-- **The displacement from the other inner forces**: `|w_ij(t)| ≤ 128 h ∑_{k} b_ik`, `k` ranging over the retained
sources whose reference distance to `i` is at most `d♭`. -/
theorem stt_inn_w (I : Step N) (E : Env) (Z : ℝ → Config N) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hZ : E.Solution Z)
    (ht : I.InTime E.T) (hh : 0 < I.h) (he : 0 < E.ε N) {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hf : 0 < Step.dFlat N) (hfd : Step.dFlat N ≤ I.d) (hef : E.ε N ≤ Step.dFlat N/16)
    {Λ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)} (hl : I.IsList Z Λ m₁ S) (hS : S ⊆ S₀) (back : Bool)
    (hrel : ∀ i ∈ S₀, ∀ k ∈ S₀, i ≠ k → ∀ u ∈ Icc I.a I.b,
      ‖((Z u i).1 - (Z u k).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u k).1)‖ ≤
        max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u k).1‖/2)
    (hspeed : ∀ i ∈ S₀, ‖(Z (I.from' back) i).2‖ ≤ logScale N^2)
    (hdwell : ∀ z z' : Phase, ‖z.2‖ ≤ logScale N^2 → ‖z'.2‖ ≤ logScale N^2 →
      (∫ v in Icc I.a I.b, charge N/(ratioRho I E back z z' v)^2) ≤ 16*I.pb E back z z')
    (i j : Fin N) (hi : i ∈ S) :
    ContinuousOn (stt_Fin E χ Z i j) (Icc I.a I.b) ∧
      ∀ t ∈ Icc I.a I.b, ‖stt_duh I back (stt_Fin E χ Z i j) t‖ ≤
        I.h * (128 * ∑ k ∈ ((S.erase i).erase j).filter
          (fun k => I.pr E back (Z (I.from' back) i) (Z (I.from' back) k) ≤ Step.dFlat N),
            I.pb E back (Z (I.from' back) i) (Z (I.from' back) k)) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hphys (k : Fin N) : ContinuousOn (fun u => (Z u k).1) (Icc I.a I.b) := by
    intro u _
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k).hasFDerivAt.comp_hasDerivAt u
      (hZ.2 u)).continuousAt.fst).continuousWithinAt
  have hK : Continuous (E.K N) := pointwise_core_cont hE.cut he
  have hin : Continuous (radialForce χ (E.K N) (Step.dFlat N/4)) := by
    unfold radialForce
    exact (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  set G := fun (k : Fin N) (v : ℝ) => charge N • radialForce χ (E.K N) (Step.dFlat N/4) ((Z v i).1 - (Z v k).1) with hG
  have hGc (k : Fin N) : ContinuousOn (G k) (Icc I.a I.b) :=
    (hin.comp_continuousOn ((hphys i).sub (hphys k))).const_smul (charge N)
  have hF : ContinuousOn (stt_Fin E χ Z i j) (Icc I.a I.b) := continuousOn_finsetSum _ fun k _ => hGc k
  refine ⟨hF, fun t htm => (stt_duh_norm I ht hh.le back _ hF t htm).trans (mul_le_mul_of_nonneg_left ?_ hh.le)⟩
  set z := Z (I.from' back) with hz
  set C := ((S.erase i).erase j).filter (fun k => I.pr E back (z i) (z k) ≤ Step.dFlat N) with hC
  have hiS₀ := hS hi
  -- a source which contributes is retained and has reference distance at most `d♭`
  have hcontr (k : Fin N) (hki : k ≠ i) (v : ℝ) (hv : v ∈ Icc I.a I.b)
      (hx : ‖(Z v i).1 - (Z v k).1‖ < Step.dFlat N/2) :
      k ∈ S ∧ max (E.ε N) ‖(I.ref E Z back v i).1 - (I.ref E Z back v k).1‖ ≤
          2 * max (E.ε N) ‖(Z v i).1 - (Z v k).1‖ ∧ I.pr E back (z i) (z k) ≤ Step.dFlat N := by
    have hkS : k ∈ S := by
      refine hl.closed i hi (mem_filter.mpr ⟨mem_univ _, SimpleGraph.Adj.reachable ?_⟩)
      exact ⟨hki.symm, Or.inl ⟨v, hv, by linarith⟩⟩
    have hr := hrel i hiS₀ k (hS hkS) hki.symm v hv
    set x := (Z v i).1 - (Z v k).1 with hxd
    set y := (I.ref E Z back v i).1 - (I.ref E Z back v k).1 with hyd
    have h2 : max (E.ε N) ‖y‖ ≤ 2 * max (E.ε N) ‖x‖ := by
      have h3 : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        have := norm_sub_le x (x - y)
        rwa [sub_sub_cancel] at this
      have h4 := le_max_left (E.ε N) ‖x‖
      have h5 := le_max_right (E.ε N) ‖x‖
      refine max_le (by linarith) ?_
      rcases le_total ‖y‖ (E.ε N) with h|h
      · linarith
      · rw [max_eq_right h] at hr
        linarith
    refine ⟨hkS, h2, ?_⟩
    have h6 := (stt_pr_bounds I E back (z i) (z k) he ht.order).2 v hv
    refine h6.trans (h2.trans ?_)
    have h7 : max (E.ε N) ‖x‖ ≤ Step.dFlat N/2 := max_le (by linarith) hx.le
    linarith
  -- the pointwise bound of the force
  have hterm (k : Fin N) (hk : k ∈ (univ.erase i).erase j) (v : ℝ) (hv : v ∈ Icc I.a I.b) :
      ‖G k v‖ ≤ if k ∈ C then 8 * (charge N/(ratioRho I E back (z i) (z k) v)^2) else 0 := by
    have hkj : k ≠ j := ne_of_mem_erase hk
    have hki : k ≠ i := ne_of_mem_erase (mem_of_mem_erase hk)
    have h0 : 0 ≤ 8 * (charge N/(ratioRho I E back (z i) (z k) v)^2) :=
      mul_nonneg (by norm_num) (div_nonneg hq (sq_nonneg _))
    by_cases hx : ‖(Z v i).1 - (Z v k).1‖ < Step.dFlat N/2
    swap
    · have e : G k v = 0 := by
        rw [hG]
        simp only [radialForce]
        rw [hχ.outer _ (by rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith [not_lt.mp hx]), zero_smul, smul_zero]
      rw [e, norm_zero]
      split_ifs
      exacts [h0, le_rfl]
    obtain ⟨hkS, h2, hpr⟩ := hcontr k hki v hv hx
    have hkC : k ∈ C := mem_filter.mpr ⟨mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, hkS⟩⟩, hpr⟩
    rw [ite_eq_left hkC]
    set x := (Z v i).1 - (Z v k).1 with hxd
    set ρ := ratioRho I E back (z i) (z k) v with hρ
    have h2' : ρ ≤ 2 * max (E.ε N) ‖x‖ := h2
    have hρ0 : 0 < ρ := he.trans_le (le_max_left _ _)
    have hm0 : 0 < max (E.ε N) ‖x‖ := he.trans_le (le_max_left _ _)
    have h3 : ‖radialForce χ (E.K N) (Step.dFlat N/4) x‖ ≤ 2/(max (E.ε N) ‖x‖)^2 := by
      unfold radialForce
      have hr := hχ.range (‖x‖/(Step.dFlat N/4))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (cap_core_bound hE.cut he x)
    have h4 : 2/(max (E.ε N) ‖x‖)^2 ≤ 8/ρ^2 := by
      rw [div_le_div_iff₀ (pow_pos hm0 2) (pow_pos hρ0 2)]
      have := pow_le_pow_left₀ hρ0.le h2' 2
      nlinarith
    rw [hG]
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq]
    refine (mul_le_mul_of_nonneg_left (h3.trans h4) hq).trans_eq ?_
    ring
  have hCsub : C ⊆ (univ.erase i).erase j := by
    intro k hk
    exact erase_subset_erase _ (erase_subset_erase _ (subset_univ _)) (mem_filter.mp hk).1
  have hρc (k : Fin N) : ContinuousOn (fun v => charge N/(ratioRho I E back (z i) (z k) v)^2) (Icc I.a I.b) := by
    unfold ratioRho
    exact continuousOn_const.div ((stt_dist_cont hE I ht Z back i k (E.ε N)).pow 2)
      fun v _ => pow_ne_zero 2 (he.trans_le (le_max_left _ _)).ne'
  have hsum : ∀ v ∈ Icc I.a I.b, ‖stt_Fin E χ Z i j v‖ ≤
      ∑ k ∈ C, 8 * (charge N/(ratioRho I E back (z i) (z k) v)^2) := by
    intro v hv
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k hk => hterm k hk v hv).trans_eq ?_)
    rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr hCsub]
  have hint (k : Fin N) : IntervalIntegrable (fun v => 8 * (charge N/(ratioRho I E back (z i) (z k) v)^2)) volume I.a I.b :=
    (continuousOn_const.mul (hρc k)).intervalIntegrable_of_Icc ht.order
  refine (intervalIntegral.integral_mono_on ht.order (hF.norm.intervalIntegrable_of_Icc ht.order)
    ((continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (hρc k)).intervalIntegrable_of_Icc ht.order)
    hsum).trans ?_
  refine (intervalIntegral.integral_finsetSum fun k _ => hint k).trans_le ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hkS := mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hk).1)
  have h := stt_dwell_int I E back (z i) (z k) ht (hdwell (z i) (z k) (hspeed i hiS₀) (hspeed k (hS hkS)))
  rw [intervalIntegral.integral_const_mul]
  have h' : ∫ v in I.a..I.b, charge N/(ratioRho I E back (z i) (z k) v)^2 ≤ 16 * I.pb E back (z i) (z k) := h
  linarith

/-- `N h³ d♭ ≤ p h N^{-600η}`. -/
lemma stt_inn_scale (hN : 1 ≤ N) :
    (N:ℝ) * scH N ^ 3 * Step.dFlat N ≤ likelihoodScale N * scH N * (N:ℝ) ^ (-(600 * eta)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold Step.dFlat scd scH likelihoodScale powScale
  have e : (N:ℝ) = (N:ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
  nth_rw 1 [e]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  simp only [← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; norm_num [eta])

set_option maxHeartbeats 800000 in
/-- **P5**: the other inner forces. -/
theorem stt_innPiece (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (r : RunConst) : stt_InnPiece χ T pad Cf cf r := by
  classical
  intro a ha Cl ml m₁
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,fun E hE => (hCf hE.data.C_pos).elim⟩⟩
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hCl : 0≤Cl
  swap
  · refine ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,?_⟩⟩
    intro E hE hET N _ hN
    refine ⟨∅,fun _=>univ,by simp,by simp,?_⟩
    intro te hte Z hZ hpass R hR j hj I S₀ S hl
    obtain ⟨s,_,hs⟩ := hl.square false
    have hsum : 0≤∑ i∈S₀,s i^2 := sum_nonneg fun _ _=>sq_nonneg _
    have hH : 0<scH N := by unfold scH powScale; positivity
    have hL : 1≤logScale N := eib_L_ge_one hN
    have hneg : Cl*logScale N^ml*scH N<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hCl) (by positivity)) hH
    linarith
  obtain ⟨C,hC,m,mt,n₂,hfarT⟩ := stt_farTest χ T pad Cf cf r a ha Cl ml m₁
  obtain ⟨CH,hCH,n₁,hHb⟩ := stt_Hbound_int χ hχ pad Cf cf
  obtain ⟨n₃,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨n₄,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₅,hsmallr⟩ := fdiff_reg_small Cl hCl ml
  obtain ⟨n₆,hcore⟩ := miss_core_small
  obtain ⟨n₇,hsmall⟩ := cap_small_power (3/10) (1/16) (by norm_num) (by norm_num)
  set Ctot := CH*(2048*Cl+128*C) with hCtot
  have hCtot0 : 0≤Ctot := mul_nonneg hCH.le (add_nonneg (mul_nonneg (by norm_num) hCl) (mul_nonneg (by norm_num) hC.le))
  set M := ml+m with hM
  obtain ⟨n₉,hsm⟩ := RepulsiveChaos.polylog_le_rpow (400 * eta) Ctot (by norm_num [eta]) M hCtot0
  refine ⟨C,hC,m,mt,fun C' m' => ⟨100*eta,by norm_num [eta],?_⟩⟩
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ (max n₇ n₉)))))),?_⟩
  intro E hE hET N hN hN2
  refine frame_tested_map (hfarT E hE hET N (by omega) hN2) (fun te hte Z hZ hAll => ?_)
  intro R hR j hj I S₀ S hl
  obtain ⟨S₁,hS₁,hlist,hfarP⟩ := hAll R hR j hj S₀ S hl
  refine ⟨S₁,hS₁,hlist,?_⟩
  intro back S'' hS'' hl''
  have hte' : te∈obsMesh T N := hET ▸ hte
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have hI : I.Inner := ⟨rfl,rfl⟩
  have ht : I.InTime T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.length
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hL : 1≤logScale N := eib_L_ge_one hN2
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 (Or.inl hI)
  obtain ⟨he,_,_⟩ := price_core_range E hE hN2
  have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I (Or.inl hI)
  have hf : 0<Step.dFlat N := by
    unfold Step.dFlat scd powScale; positivity
  have hfd : Step.dFlat N≤I.d := by
    rw [hI.2]
    unfold Step.dFlat
    refine mul_le_of_le_one_right (by unfold scd powScale; positivity) ?_
    unfold powScale
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
  have hef : E.ε N≤Step.dFlat N/16 := by
    have h1 : E.ε N≤(N:ℝ)^(-(7/10):ℝ) := by
      unfold Env.ε coreRadius
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.beta.1])
    have h2 : (N:ℝ)^(-(7/10):ℝ)≤Step.dFlat N*(N:ℝ)^(-(3/10):ℝ) := by
      unfold Step.dFlat scd powScale
      rw [←Real.rpow_add hn,←Real.rpow_add hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    have h3 := mul_le_mul_of_nonneg_left (hsmall N (by omega)) hf.le
    exact (h1.trans (h2.trans h3)).trans_eq (by ring)
  have heR : E.ε N≤dPlus I.h N := by
    have := ratio_d_le_near I hN2 (Or.inl hI)
    linarith
  have hRpos : 0<dPlus I.h N := (far_square_scales I hN2 hI).1
  set Λ := Cl*logScale N^ml with hΛd
  have hΛ : 0≤Λ := mul_nonneg hCl (by positivity)
  have hS''S₁ : S''⊆S₁ := hS''
  have hS'S : S''⊆S₀ := (hS''.trans hS₁).trans hl.sub
  set z := Z (I.from' back) with hz
  have hP := (hl.prices back).1
  have hIP := (hl.prices back).2
  have hFP := hfarP back
  have hq : 0≤charge N := by unfold charge; positivity
  have hrel : ∀ i∈S₀,∀ k∈S₀,i≠k → ∀ u∈Icc I.a I.b,
      ‖((Z u i).1-(Z u k).1)-((I.ref E Z back u i).1-(I.ref E Z back u k).1)‖≤
        max (E.ε N) ‖(I.ref E Z back u i).1-(I.ref E Z back u k).1‖/2 := by
    intro i hi k hk hik u hu
    refine (hl.relative back i hi k hk hik u hu).trans ?_
    rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using (hsmallr N (by omega) hN2).2) (by positivity)
  have hdw (y y' : Phase) (hy : ‖y.2‖≤logScale N^2) (hy' : ‖y'.2‖≤logScale N^2) :
      (∫ v in Icc I.a I.b,charge N/(ratioRho I E back y y' v)^2)≤16*I.pb E back y y' :=
    (hdwell N (by omega) hN2 I (Or.inl hI) E hE ht' back y y' hy hy').1
  set b := fun i j : Fin N => I.pb E back (z i) (z j) with hbd
  set ρ := fun i j : Fin N => I.pr E back (z i) (z j) with hρd
  set P := fun i j : Fin N => I.near E back (z i) (z j) with hPd
  set B := fun i j : Fin N => I.Bker E back (dPlus I.h N) (z i) (z j) with hBd
  obtain ⟨_,hBp,_⟩ := far_B_basic I E hE ht' hh (dPlus I.h N) hRpos back
  have hρ0 (i k : Fin N) : 0<ρ i k := he.trans_le (stt_pr_bounds I E back (z i) (z k) he ht'.order).1
  have hb0 (i k : Fin N) : 0≤b i k := div_nonneg hq (mul_nonneg (hρ0 i k).le
    (le_trans (div_nonneg (hρ0 i k).le hh.le) (le_max_right _ _)))
  set C3 := fun (W : Finset (Fin N)) (i j : Fin N) => ((W.erase i).erase j).filter (fun k => ρ i k≤Step.dFlat N) with hC3
  have hC3m (i j : Fin N) (W W' : Finset (Fin N)) (hW : W⊆W') : ∑ k∈C3 W i j,b i k≤∑ k∈C3 W' i j,b i k :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (erase_subset_erase _ (erase_subset_erase _ hW)))
      fun k _ _ => hb0 i k
  set G3 := fun i j : Fin N => ∫ u in I.a..I.b,charge N/max (E.ε N) ‖(I.path E back u (z i)).1-(I.path E back u (z j)).1‖^3 with hG3d
  have hN1 : 0≤powScale 1 N := Real.rpow_nonneg hn.le _
  have hterm (i : Fin N) (hi : i∈S'') (j : Fin N) :
      |∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t (I.path E back t (z i)) (I.path E back t (z j))
        (stt_duh I back (stt_Fin E χ Z i j) t)|≤
        CH*powScale 1 N*(I.h*(128*∑ k∈C3 S'' i j,b i k)*G3 i j) := by
    obtain ⟨hFc,hw⟩ := stt_inn_w I E Z hE hZ ht' hh he hχ hf hfd hef hl'' hS'S back hrel hP.speed hdw i j hi
    have h := hHb E hE N (by omega) I ht' Z back i j _ (stt_duh_cont I ht' back _ hFc)
      (fun _ => I.h*(128*∑ k∈C3 S'' i j,b i k)) continuousOn_const hw
    refine h.trans_eq ?_
    rw [intervalIntegral.integral_const_mul]
  set SN := ∑ i∈S₀,∑ j∈(S₀.erase i).filter (P i),∑ k∈C3 S₀ i j, I.h*b i j*b i k/ρ i j with hSN
  set SF := ∑ i∈S₁,∑ j∈(S₁.erase i).filter (fun j => ¬P i j),∑ k∈C3 S₁ i j, B i j*b i k with hSF
  have hSNb : SN≤Λ*(N*I.h^3*Step.dFlat N) := hIP.sum₂
  have hSFb : SF≤C*logScale N^m*(N*I.h*Step.dFlat N) := hFP.inn
  have hnear (i : Fin N) (hi : i∈S'') (j : Fin N) (hj : j∈(S''.erase i).filter (P i)) :
      I.h*(128*∑ k∈C3 S'' i j,b i k)*G3 i j≤2048*∑ k∈C3 S₀ i j, I.h*b i j*b i k/ρ i j := by
    have hG : G3 i j≤16*(b i j/ρ i j) :=
      stt_near_X I E back (z i) (z j) ht' he hq (stt_dist_cont hE I ht' Z back i j (E.ε N))
        (hdw (z i) (z j) (hP.speed i (hS'S hi)) (hP.speed j (hS'S (mem_of_mem_erase (mem_filter.mp hj).1))))
    have h0 : 0≤I.h*(128*∑ k∈C3 S'' i j,b i k) :=
      mul_nonneg hh.le (mul_nonneg (by norm_num) (sum_nonneg fun k _ => hb0 i k))
    refine (mul_le_mul_of_nonneg_left hG h0).trans ?_
    have h1 : I.h*(128*∑ k∈C3 S'' i j,b i k)*(16*(b i j/ρ i j))=
        2048*((I.h*b i j/ρ i j)*∑ k∈C3 S'' i j,b i k) := by ring
    have h2 : ∑ k∈C3 S₀ i j, I.h*b i j*b i k/ρ i j=(I.h*b i j/ρ i j)*∑ k∈C3 S₀ i j,b i k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [h1,h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC3m i j _ _ hS'S)
      (div_nonneg (mul_nonneg hh.le (hb0 i j)) (hρ0 i j).le)) (by norm_num)
  have hfar (i : Fin N) (j : Fin N) (hj : ¬P i j) :
      I.h*(128*∑ k∈C3 S'' i j,b i k)*G3 i j≤(128*I.h^2)*∑ k∈C3 S₁ i j, B i j*b i k := by
    have hG : G3 i j≤I.h*B i j :=
      stt_far_X I E back (z i) (z j) ht' he hq hh hRpos (not_le.mp hj)
        (stt_dist_cont hE I ht' Z back i j (E.ε N)) (stt_dist_cont hE I ht' Z back i j (dPlus I.h N))
    have h0 : 0≤I.h*(128*∑ k∈C3 S'' i j,b i k) :=
      mul_nonneg hh.le (mul_nonneg (by norm_num) (sum_nonneg fun k _ => hb0 i k))
    refine (mul_le_mul_of_nonneg_left hG h0).trans ?_
    have h1 : I.h*(128*∑ k∈C3 S'' i j,b i k)*(I.h*B i j)=(128*I.h^2)*(B i j*∑ k∈C3 S'' i j,b i k) := by ring
    rw [h1,← mul_sum]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC3m i j _ _ hS''S₁) (hBp _ _).1) (by positivity)
  have hsum : |stt_tInn χ N E Z I back S''|≤CH*powScale 1 N*(2048*SN+(128*I.h^2)*SF) := by
    change |∑ i∈S'',∑ j∈S''.erase i,∫ t in I.a..I.b, Step.Hform N E χ (nearK E χ N) (stt_r E N) t
          (I.path E back t (z i)) (I.path E back t (z j)) (stt_duh I back (stt_Fin E χ Z i j) t)|≤_
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_)
    refine (sum_le_sum fun i hi => sum_le_sum fun j _ => hterm i hi j).trans ?_
    simp_rw [←mul_sum _ _ (CH*powScale 1 N)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCH.le hN1)
    have hsplit : ∀ i∈S'',∑ j∈S''.erase i,I.h*(128*∑ k∈C3 S'' i j,b i k)*G3 i j≤
        2048*(∑ j∈(S₀.erase i).filter (P i),∑ k∈C3 S₀ i j, I.h*b i j*b i k/ρ i j)+
        (128*I.h^2)*(∑ j∈(S₁.erase i).filter (fun j => ¬P i j),∑ k∈C3 S₁ i j, B i j*b i k) := by
      intro i hi
      rw [←sum_filter_add_sum_filter_not (S''.erase i) (P i)]
      refine add_le_add ?_ ?_
      · refine (sum_le_sum fun j hj => hnear i hi j hj).trans ?_
        rw [←mul_sum]
        refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (erase_subset_erase _ hS'S)) fun j _ _ => sum_nonneg fun k _ => ?_) (by norm_num)
        exact div_nonneg (mul_nonneg (mul_nonneg hh.le (hb0 i j)) (hb0 i k)) (hρ0 i j).le
      · refine (sum_le_sum fun j hj => hfar i j (mem_filter.mp hj).2).trans ?_
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (erase_subset_erase _ hS''S₁)) fun j _ _ => sum_nonneg fun k _ =>
            mul_nonneg (hBp _ _).1 (hb0 i k)) (by positivity)
    refine (sum_le_sum hsplit).trans ?_
    rw [sum_add_distrib,←mul_sum,←mul_sum,hSN,hSF]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    · exact sum_le_sum_of_subset_of_nonneg hS'S fun i _ _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
        div_nonneg (mul_nonneg (mul_nonneg hh.le (hb0 i j)) (hb0 i k)) (hρ0 i j).le
    · exact sum_le_sum_of_subset_of_nonneg hS''S₁ fun i _ _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
        mul_nonneg (hBp _ _).1 (hb0 i k)
  set X := (N:ℝ)*scH N^3*Step.dFlat N with hX
  have hX0 : 0≤X := by
    have : 0≤scH N := by unfold scH powScale; positivity
    exact mul_nonneg (mul_nonneg hn.le (pow_nonneg this _)) hf.le
  have hhH : I.h=scH N := hI.1
  have hLM1 : logScale N^ml≤logScale N^M := pow_le_pow_right₀ hL (by omega)
  have hLM2 : logScale N^m≤logScale N^M := pow_le_pow_right₀ hL (by omega)
  have htot : |stt_tInn χ N E Z I back S''|≤powScale 1 N*(Ctot*logScale N^M)*X := by
    have h1 : 2048*SN≤2048*Cl*logScale N^M*X := by
      have h2 : SN≤Cl*logScale N^M*X := by
        refine hSNb.trans ?_
        rw [hhH,←hX,hΛd]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLM1 hCl) hX0
      linarith
    have h3 : (128*I.h^2)*SF≤128*C*logScale N^M*X := by
      have h4 := mul_le_mul_of_nonneg_left hSFb (show 0≤128*I.h^2 by positivity)
      have e : (128*I.h^2)*(C*logScale N^m*(N*I.h*Step.dFlat N))=128*C*logScale N^m*X := by
        rw [hX,hhH]; ring
      rw [e] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLM2 (mul_nonneg (by norm_num) hC.le)) hX0)
    refine hsum.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h3) (mul_nonneg hCH.le hN1)).trans_eq ?_)
    rw [hCtot]; ring
  have hp0' : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hHH : 0≤scH N := by unfold scH powScale; positivity
  have h1 := hsm N (by omega)
  have e : powScale 1 N*((N:ℝ)^(400*eta))*(N:ℝ)^(-(600*eta))≤(N:ℝ)^(-(100*eta)) := by
    unfold powScale
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN1) hX0
  refine htot.trans (h2.trans ?_)
  refine (mul_le_mul_of_nonneg_left (stt_inn_scale (show 1≤N by omega))
    (mul_nonneg hN1 (Real.rpow_nonneg hn.le _))).trans ?_
  have e2 : powScale 1 N*((N:ℝ)^(400*eta))*(likelihoodScale N*scH N*(N:ℝ)^(-(600*eta)))=
      (powScale 1 N*((N:ℝ)^(400*eta))*(N:ℝ)^(-(600*eta)))*(likelihoodScale N*scH N) := by ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right e (mul_nonneg hp0' hHH)

end ChaosF.Proofs
