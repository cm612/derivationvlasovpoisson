module

public import RieszChaos.ProofsB.Cut.MixJetImpulseCapsRaw
public import RieszChaos.ProofsB.Cut.MixJetMeanLip
public import RieszChaos.ProofsB.Cut.MixJetMeanRows
public import RieszChaos.ProofsB.Cut.MixJetLocalDifference
public import RieszChaos.ProofsB.Cut.MixJetImpulseRows
public import RieszChaos.ProofsB.Mid.MidN2Adapter

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 MeasureTheory Set Filter
open scoped ENNReal Interval

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 770000 in
private theorem cut_mix_N2_A_eq_centered (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {N : ℕ} (hN : 1 ≤ N) {s L c B ν : ℝ}
    (hs : s ∈ Icc 0 D.T) (hL : 0 < L) (hL1 : L ≤ 1)
    (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (z z' : Phase) :
    n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ z z' =
      midCenteredImpulse D.α D.χ c B ν L s (D.F N) D.flow.Φ (fun u => 1-u/L) z z' := by
  have hs' := profileTimeInterval_subset hs
  have ht (u : ℝ) (hu : u∈Icc 0 L) : s+u∈profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 (hu.2.trans hL1)⟩
  have hw : Continuous (fun u : ℝ=>1-u/L) := continuous_const.sub (continuous_id.div_const L)
  have hφ (q : Phase) : ContinuousOn (fun u=>D.flow.Φ (s+u) s q) (Icc 0 L) := by
    have H : ContinuousOn (fun u=>D.flow.Φ u s q) (profileTimeInterval D.T) :=
      fun u hu=>(D.frame.characteristics.deriv u hu s hs' q).continuousWithinAt
    exact H.comp (continuous_const.add continuous_id').continuousOn ht
  have hpair : ContinuousOn (fun u : ℝ=>(D.flow.Φ (s+u) s z,D.flow.Φ (s+u) s z')) (Icc 0 L) :=
    (hφ z).prodMk (hφ z')
  have hcont := (mid_annulus_raw_continuous D.hα.1 D.hχ hc hcB hν).comp_continuousOn hpair
  change ContinuousOn (fun u : ℝ => midAnnulusRaw D.α D.χ c B ν
    (D.flow.Φ (s+u) s z) (D.flow.Φ (s+u) s z')) (Icc 0 L) at hcont
  have hprod := (hw.continuousOn (s := Icc 0 L)).smul hcont
  change ContinuousOn (fun u : ℝ => (1-u/L) • midAnnulusRaw D.α D.χ c B ν
    (D.flow.Φ (s+u) s z) (D.flow.Φ (s+u) s z')) (Icc 0 L) at hprod
  have hI := hprod.intervalIntegrable_of_Icc (μ:=volume) hL.le
  have hM := cut_mix_mean_interval D hm hN hs hL.le hL1 hc hcB hν hw z
  unfold n2A midCenteredImpulse midRawImpulse
  rw [←intervalIntegral.integral_sub hI hM]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hL.le] at hu
  rw [centredKernel, mid_N2_raw_eq, cut_mix_N2_mean_eq D hm hN (ht u hu) hs' hc hcB hν, smul_sub]

set_option maxHeartbeats 750000 in
theorem cut_mix_impulse_caps (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {d ε : ℝ} (hd : 0 ≤ d) (hda : d ≤ 2-D.α) (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ L : ℝ, 0 < L → L ≤ H →
      ∀ c B ν : ℝ, 0 < c → c ≤ B → c ≤ 1 → 0 < ν → ν ≤ 1 →
        let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
        Measurable (Function.uncurry A) ∧
        (∀ z z', ‖A z z'‖ ≤ C*c^(-1+d)/ν) ∧
        ∀ x y v v' b : Pos, ‖A (x,v') (y,v'+b)-A (x,v) (y,v+b)‖ ≤
          C*(N:ℝ)^ε*(L+L^3*c^(-2+d)/ν)*‖v'-v‖ := by
  have hpath := (cut_path_trial D).field_boundedLipschitz
  obtain ⟨H₁,hH₁,HR⟩ := cut_mix_annulus_raw_impulse D.hα.1 hpath D.frame
  obtain ⟨H₂,C₂,hH₂,hC₂,HLip⟩ := cut_mix_raw_impulse_common_lip D.hα.1 hpath D.frame D.hχ
  obtain ⟨K,hK,HK⟩ := cut_mix_flow_lip hpath D.frame
  obtain ⟨M,hM,HM⟩ := cut_mix_mean_rows D hm
  obtain ⟨A₀,hA₀,HA⟩ := cut_mix_local_density_difference D hm hε (δ := 1) one_pos
  let C₀ := 10*(2:ℝ)^D.α/(1-(2:ℝ)^(1-D.α))
  have hC₀ : 0 ≤ C₀ := by
    have H := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2)
      (by linarith [D.hα.one_lt] : 1-D.α<0)
    dsimp [C₀]
    positivity
  let C := C₀+M+C₂+A₀*K*M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let H := min 1 (min H₁ H₂)
  refine ⟨H,lt_min one_pos (lt_min hH₁ hH₂),min_le_left _ _,C,hC,?_⟩
  filter_upwards [HA,eventually_ge_atTop (1:ℕ)] with N hloc hN
  intro s hs L hL hLH c B ν hc hcB hc1 hν hν1 A
  have hs' := profileTimeInterval_subset hs
  have hL1 := hLH.trans (min_le_left _ _)
  have hl₁ := hLH.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hl₂ := hLH.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsL : s+L ≤ D.T+1 := add_le_add hs.2 hL1
  have hT (t : ℝ) (ht : t ∈ Icc s (s+L)) : t ∈ profileTimeInterval D.T :=
    ⟨hs.1.trans ht.1,ht.2.trans hsL⟩
  have hf t ht := D.meas N hN t ht
  have hpos (t : ℝ) (ht : t ∈ profileTimeInterval D.T) (q : Phase) : 0 < D.F N t q := by
    obtain ⟨_,_,_,h,_⟩ := cut_mix_slice_ratios D hm N hN t ht
    exact h q
  have hNreal : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hone : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hNreal hε.le
  have hlip := cut_mix_annulus_mean_impulse D.hα.1 hpath D.frame D.hχ
    (show 0 ≤ A₀*(N:ℝ)^ε by positivity) (show 0 < (N:ℝ)^(-(1:ℝ)) by positivity)
    hf hpos hloc K hK HK
  let w := fun u : ℝ => 1-u/L
  have hwm : Continuous w := continuous_const.sub (continuous_id.div_const L)
  have hw (u : ℝ) (hu : u ∈ Icc 0 L) : |w u| ≤ 1 := by
    have h0 := div_nonneg hu.1 hL.le
    have h1 := (div_le_one hL).mpr hu.2
    dsimp [w]
    rw [abs_of_nonneg (by linarith)]
    linarith
  obtain ⟨HV,HM'⟩ := hlip s hs' L hL hsL c B ν M hc hcB hν hM
    (fun t ht z => (HM N hN t (hT t ht) c B ν hc hcB hν z).1)
    (fun t ht z => (HM N hN t (hT t ht) c B ν hc hcB hν z).2)
    w hw (cut_mix_mean_interval D hm hN hs hL.le hL1 hc hcB hν hwm)
  have hAeq : ∀ z z', A z z' =
      midCenteredImpulse D.α D.χ c B ν L s (D.F N) D.flow.Φ w z z' :=
    cut_mix_N2_A_eq_centered D hm hN hs hL hL1 hc hcB hν
  have hp1 : c^(1-D.α) ≤ c^(-1+d) := Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
  have hp2 : c^(-D.α) ≤ c^(-2+d) := Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
  have hp3 : 1 ≤ c^(-1+d) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc1 (by linarith [D.hα.one_lt])
  have hp4 : 1 ≤ c^(-1+d)/ν := (le_div_iff₀ hν).mpr (by linarith)
  refine ⟨cut_mix_impulse_measurable D hs hL.le hL1 hc hcB hν hwm.measurable, ?_,?_⟩
  · intro z z'
    rw [hAeq]
    have hraw := HR s hs' L hL.le hl₁ hsL z z' c B ν hc hcB hν D.χ D.hχ w hw
    have hr : ‖midRawImpulse D.α D.χ c B ν L s D.flow.Φ w z z'‖ ≤ C₀*c^(-1+d)/ν := by
      refine hraw.trans ?_
      have HH := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hC₀) hν.le
      convert HH using 1
      dsimp [C₀]
      ring
    have hb : M*L ≤ M*(c^(-1+d)/ν) := mul_le_mul_of_nonneg_left (hL1.trans hp4) hM
    refine (norm_sub_le _ _).trans ((add_le_add hr ((HV z).trans hb)).trans ?_)
    have H := mul_le_mul_of_nonneg_right
      (show C₀+M ≤ C by dsimp [C]; nlinarith [mul_nonneg (mul_nonneg hA₀ hK) hM])
      (show 0 ≤ c^(-1+d)/ν by positivity)
    convert H using 1 <;> ring
  · intro x y v v' b
    simp_rw [hAeq]
    let F := fun z : Phase => ∫ u in (0:ℝ)..L,w u • midAnnulusMean D.α D.χ c B ν (D.F N) (s+u) (D.flow.Φ (s+u) s z)
    have hraw := HLip s hs' L hL hl₂ hsL c B ν hc hcB hν w hwm hw x y v v' b
    have hraw' : ‖midRawImpulse D.α D.χ c B ν L s D.flow.Φ w (x,v') (y,v'+b)-
        midRawImpulse D.α D.χ c B ν L s D.flow.Φ w (x,v) (y,v+b)‖ ≤ C₂*(L^3*c^(-2+d)/ν)*‖v'-v‖ :=
      hraw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) hν.le) hC₂) (norm_nonneg _))
    have heq : midCenteredImpulse D.α D.χ c B ν L s (D.F N) D.flow.Φ w (x,v') (y,v'+b)-
        midCenteredImpulse D.α D.χ c B ν L s (D.F N) D.flow.Φ w (x,v) (y,v+b) =
        (midRawImpulse D.α D.χ c B ν L s D.flow.Φ w (x,v') (y,v'+b)-
          midRawImpulse D.α D.χ c B ν L s D.flow.Φ w (x,v) (y,v+b))-(F (x,v')-F (x,v)) := by
      unfold midCenteredImpulse F
      abel
    rw [heq]
    refine (norm_sub_le _ _).trans ((add_le_add hraw' (HM' x v v')).trans ?_)
    have hc₂ : C₂ ≤ C*(N:ℝ)^ε :=
      (show C₂ ≤ C by dsimp [C]; nlinarith [mul_nonneg (mul_nonneg hA₀ hK) hM]).trans
        (le_mul_of_one_le_right hC hone)
    have hc₁ : A₀*K*M ≤ C := by dsimp [C]; linarith
    have H₁ := mul_le_mul_of_nonneg_right hc₂ (show 0 ≤ (L^3*c^(-2+d)/ν)*‖v'-v‖ by positivity)
    have H₂ := mul_le_mul_of_nonneg_right hc₁ (show 0 ≤ (N:ℝ)^ε*L*‖v'-v‖ by positivity)
    nlinarith only [H₁,H₂]
end RieszChaos.ProofsB
