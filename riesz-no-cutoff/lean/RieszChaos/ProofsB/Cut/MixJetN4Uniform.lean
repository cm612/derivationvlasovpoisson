module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetN4Fixed
public import RieszChaos.ProofsB.Cut.MixJetN4Scale
public import RieszChaos.ProofsB.Cut.MixJetCommonScale
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveRow
public import RieszChaos.ProofsB.Cut.NineTrial

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_N4_uniform (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α) {η : ℝ} (hη : 0<η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
      let a := sc z
      let p := cut_mix_p D (a.h N) (a.r N) N s
      let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
      ∀ w : ℝ→ℝ, Measurable w → (∀ u∈Icc 0 (a.L N),|w u|≤1) →
      let U (i k : Phase) := ∫ u in (0:ℝ)..(a.L N), w u • centredKernel D.α (D.F N) D.χ
        (a.B N) (a.c N) (a.nu N) D.flow.Φ (s+u) s i k
      ∀ lam∈Icc (0:ℝ) 1,
      midRawL2 (D.F N) s (fun X : Config N => ((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k =>
        midPrimitiveG p ((X i).1,(X i).2+(lam/(N:ℝ))•A (X i) (X k)) (X j) (U (X i) (X k)))) ≤
        C*(N:ℝ)^η*a.L N*midU a N := by
  let ε := min (η/8) (min (hsc.delta/4) (1/2))
  have hε : 0<ε := lt_min (by positivity) (lt_min (by positivity [hsc.delta_pos]) (by norm_num))
  have hεd : ε≤hsc.delta/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε<1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨d,A₁,hd,hdhalf,hdₐ,hA₁,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨Hs,Ca,K₀,C₀,C₂,hHs,hHs1,hCa,hK₀,hC₀,hC₂,HT⟩ :=
    cut_mix_common_shift D hm hα2 hd hdhalf hdₐ hε (show 0<hsc.delta/2 by positivity [hsc.delta_pos])
  obtain ⟨Hn,Cn,E,hHn,hHn1,hCn,hE,HN⟩ := cut_mix_N4_fixed D hm ha hα2 hd hdhalf hdₐ
  obtain ⟨H₀,hH₀,hH₀1,Cp,hCp,HP⟩ := cut_mix_primitive_row D hm ha hε
  obtain ⟨Cg,hCg,HG⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).1 ε hε
  obtain ⟨_,_,HGm⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).2.1 false ε hε
  obtain ⟨Cs,hCs,HS⟩ := cut_nine_trial D hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  let H := min Hs (min Hn (1/4))
  have hH : 0<H := lt_min hHs (lt_min hHn (by norm_num))
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh hH₀
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL hH
  have Hthreshold := cut_mix_common_scale hsc hε hεd hε1 hCa hK₀ Hpow
    (HA.mono fun N h z hz=>(h z hz).2.2.1)
  let F := Real.sqrt (Cn+C₂)+E+33*(Cn+C₂)
  let D₀ := 2+Cg+Cs+Cp+Cj
  have hD₀ : 1≤D₀ := by unfold D₀; linarith
  refine ⟨Real.sqrt 720*F*D₀^7,by positivity,?_⟩
  filter_upwards [HA,HT,HG,HGm,HS,HJ,Hh,HL,Hhsmall,HLsmall,Hthreshold,hsc.r_le_h,hsc.positive_lengths,
    shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (2:ℕ)]
    with N hpow ht hg hgm hS hj hh hl hhsm hlsm hth hrh hp hb hN z hz s hs a p A w hwm hwb U lam hlam
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hn : 1≤N := by omega
  have hn0 : 0<N := by omega
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn
  have hnR : 0<(N:ℝ) := by linarith
  have hNp : 1≤(N:ℝ)^ε := Real.one_le_rpow hn1 hε.le
  have hh₀ : a.h N≤H₀ := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hhsm)
  have hh1 := hh₀.trans hH₀1
  have hLH : a.L N≤H :=
    (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsm))
  have hB4 : 4*a.B N≤1 := by
    have h := hBL.trans (hLH.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  obtain ⟨hsmall,hsmallL,hsize⟩ := hth z hz
  obtain ⟨hAm,hAb,hMm,hM0,hM2,Hshift⟩ := ht s hs _ hL (hLH.trans (min_le_left _ _))
    _ _ _ hc hcB hB4 hν hν1 hsmall hsmallL hsize
  have hSlice := hS s (profileTimeInterval_subset hs)
  obtain ⟨hgd,hDgm,⟨Q,hQ,hDb⟩,hG2,hD2,hD1,_,_⟩ := hg z hz s hs
  let G := Cg*(N:ℝ)^ε*midG a N
  let M₂ := Cg*(N:ℝ)^ε*midM2 a N
  let M₁ := Cg*(N:ℝ)^ε*midM1 a N
  let P := Cp*(N:ℝ)^ε*(Real.sqrt (a.h N)*a.r N^d)
  have hG : 0≤G := by unfold G midG; positivity
  have hM₂ : 0≤M₂ := by unfold M₂ midM2 midG; positivity
  have hM₁ : 0≤M₁ := by unfold M₁ midM1 midD; positivity
  have hP : 0≤P := by unfold P; positivity
  let U₀ := 2*a.L N*a.c N^(-D.α)
  have hUb : ∀ i k,‖U i k‖≤U₀ := by
    intro i k
    have hb' := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun u=>w u • centredKernel D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) D.flow.Φ (s+u) s i k)
      (C := 2*a.c N^(-D.α)) (a := 0) (b := a.L N)
    refine (hb' ?_).trans_eq (by unfold U₀; rw [sub_zero,abs_of_pos hL]; ring)
    intro u hu
    rw [uIoc_of_le hL.le] at hu
    let μ := vlasovMeasure (D.F N) s
    let _ : IsProbabilityMeasure μ := hSlice.prob
    let R := rawKernel D.α D.χ (a.B N) (a.c N) (a.nu N) D.flow.Φ (s+u) s
    have hR := norm_rawKernel_le_cpow D.hα.pos D.hχ hB hc hν hcB D.flow.Φ (s+u) s
    have hm' : ‖∫ y,R i y ∂μ‖ ≤ a.c N^(-D.α) :=
      (norm_integral_le_integral_norm _).trans (by
        simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun _=>norm_nonneg _)
          (integrable_const _) (ae_of_all _ (hR i)))
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans
      ((norm_sub_le _ _).trans ((add_le_add (hR i k) hm').trans_eq (by ring)))
  have HM := HN hN hs hSlice hr (hrh z hz) hh1 hc hcB hBL hB4 hν hν1 hL
    (hLH.trans ((min_le_right _ _).trans (min_le_left _ _))) P G M₂ M₁ Q _ C₀ C₂
    hP hG hM₂ hM₁ hQ (by positivity) hC₂ (HP N hN d hd hdₐ _ _ s hr (hrh z hz) hh₀ hs)
    (hgm z hz s hs).1 hgd hDgm hDb hG2 hD2 hD1 hAm hAb hMm hM0 hM2 Hshift w hwm hwb U₀
    (by unfold U₀; positivity) hUb lam hlam
  let q := D₀*(N:ℝ)^ε
  let J : ℝ := shellJ (a.B N) (a.c N)
  have hq : 1≤q := one_le_mul_of_one_le_of_one_le hD₀ hNp
  have hNq : (N:ℝ)^ε≤q := le_mul_of_one_le_left (by positivity) hD₀
  have hJ : J+1≤q := by
    have h := hj z hz
    unfold J q D₀
    nlinarith [mul_nonneg hCg (show 0≤(N:ℝ)^ε by positivity),
      mul_nonneg hCp (show 0≤(N:ℝ)^ε by positivity),mul_nonneg hCs (show 0≤(N:ℝ)^ε by positivity)]
  have hBpow : a.B N^d ≤ q*a.B N^a.d := by
    rw [show d=d-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hn z hz _ (hpow z hz).2.2.2.1 (by linarith)).trans hNq) (by positivity)
  have hrpow : a.r N^d ≤ q*a.r N^a.d := by
    rw [show d=d-a.d+a.d by ring,Real.rpow_add hr]
    exact mul_le_mul_of_nonneg_right ((Hpow N hn z hz _ (hpow z hz).1 ((hrh z hz).trans hh1)).trans hNq) (by positivity)
  have hgq : Cg*(N:ℝ)^ε≤q := mul_le_mul_of_nonneg_right (by unfold D₀; linarith) (by positivity)
  have hpq : Cp*(N:ℝ)^ε≤q := mul_le_mul_of_nonneg_right (by unfold D₀; linarith) (by positivity)
  have hsq : Cs*(N:ℝ)^ε+1≤q := by
    unfold q D₀
    nlinarith [mul_nonneg hCg (show 0≤(N:ℝ)^ε by positivity),
      mul_nonneg hCp (show 0≤(N:ℝ)^ε by positivity),mul_nonneg hCj (show 0≤(N:ℝ)^ε by positivity)]
  have Hscale := cut_mix_N4_scale a hn0 hq (show 0≤Cn+C₂ by positivity) hE
    (show 0≤Cs*(N:ℝ)^ε+1 by positivity) (show 0≤Cp*(N:ℝ)^ε by positivity) hsq hpq
    (show 0≤J by unfold J; positivity) hJ hG hM₂ hM₁
    (mul_le_mul_of_nonneg_right hgq (by unfold midG; positivity))
    (mul_le_mul_of_nonneg_right hgq (by unfold midM2 midG; positivity))
    (mul_le_mul_of_nonneg_right hgq (by unfold midM1 midD; positivity))
    hB hL hr hhpos hBpow hrpow
  have hqpow : q^7 ≤ D₀^7*(N:ℝ)^η := by
    unfold q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 7,←Real.rpow_mul hnR.le]
    gcongr
    have := min_le_left (η/8) (min (hsc.delta/4) (1/2))
    change ε≤η/8 at this
    norm_num
    linarith
  have hU : 0 ≤ midU a N := by simp only [midU,midG,midC2,midM2,midM1,midD]; positivity
  refine HM.trans ((mul_le_mul_of_nonneg_left (by simpa [F,P,J] using Hscale) (Real.sqrt_nonneg _)).trans ?_)
  calc
    _ ≤ Real.sqrt 720*(F*(D₀^7*(N:ℝ)^η)*a.L N*midU a N) := by gcongr
    _ = _ := by ring

end RieszChaos.ProofsB
