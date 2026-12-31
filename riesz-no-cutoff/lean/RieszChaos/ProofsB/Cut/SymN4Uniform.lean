module

public import RieszChaos.ProofsB.Cut.SymN4Fixed
public import RieszChaos.ProofsB.Cut.SymN4Scale
public import RieszChaos.ProofsB.Cut.SymPhysicalCommonMajorant
public import RieszChaos.ProofsB.Cut.SymMidJetsRows
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent
public import RieszChaos.ProofsB.N2.N2Scales

@[expose] public section
namespace RieszChaos.ProofsB
open CoulombCutoff RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_sym_N4_uniform (D : CutTrial) (R₀ : ℕ → ℝ) (hsy : cut_sym_data D R₀)
    (hfixed : cut_sym_fixed D R₀)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z ∈ K,(sc z).d ≤ 0)
    (hbaseRows : cut_sym_M3_base_rows (K := K) sc D R₀)
    (hprow : ∀ η > (0:ℝ), ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ K, ∀ s ∈ Icc 0 D.T,
        rowNorm (vlasovMeasure D.g s) (cut_sym_p D R₀ N ((sc z).r N) ((sc z).h N) s)
          ≤ ENNReal.ofReal (C*(N:ℝ)^η*(Real.sqrt ((sc z).h N)*((sc z).r N)^(sc z).d)))
    {η : ℝ} (hη : 0<η) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,
      let a := sc z
      let p := cut_sym_p D R₀ N (a.r N) (a.h N) s
      let A := n2A 2 D.g D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
      ∀ w : ℝ→ℝ, Measurable w → (∀ u∈Icc 0 (a.L N),|w u|≤1) →
      (w = (fun u => 1-u/a.L N) ∨ w = (fun _ => 1)) →
      let U (i k : Phase) := ∫ u in (0:ℝ)..(a.L N), w u • centredKernel 2 D.g D.χ
        (a.B N) (a.c N) (a.nu N) D.flow.Φ (s+u) s i k
      ∀ lam∈Icc (0:ℝ) 1,
      midRawL2 D.g s (fun X : Config N => ((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k =>
        midPrimitiveG p ((X i).1,(X i).2+(lam/(N:ℝ))•A (X i) (X k)) (X j) (U (X i) (X k)))) ≤
        C*(N:ℝ)^η*a.L N*midU a N := by
  let ε := min (η/8) (min (hsc.delta/4) (1/2))
  have hε : 0<ε := lt_min (by positivity) (lt_min (by positivity [hsc.delta_pos]) (by norm_num))
  have hεd : ε≤hsc.delta/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε<1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hdα' (z : ℝ) (hz : z ∈ K) : (sc z).d ≤ 2-(2:ℝ) := by simpa using hdα z hz
  obtain ⟨d,A₁,hd,hdhalf,hdₐ,hA₁,HA,Hpow⟩ := mid_uniform_all_exponent hsc le_rfl hdα' hε
  have hd0 : d = 0 := by linarith
  obtain ⟨Hs,Ca,K₀,E₀,C₀,C₂,hHs,hHs1,hCa,hK₀,hE₀,hC₀,hC₂,HT⟩ :=
    cut_sym_physical_common_majorant hα le_rfl hd hdhalf hdₐ hsy.profile hsy.frame D.hχ
  obtain ⟨Hn,Cn,E,hHn,hHn1,hCn,hE,HN⟩ := cut_sym_N4_fixed D R₀ hsy hfixed hd hdhalf (by linarith)
  obtain ⟨Cp,hCp,HP⟩ := hprow ε hε
  obtain ⟨Cg,hCg,HG⟩ := hbaseRows ε hε
  obtain ⟨Ca₀,hCa₀,HA₀⟩ := mid_impulse_uniform (by norm_num : (1:ℝ)<2) hsy.base hsy.frame D.hχ
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  let H := min Hs (min Hn (1/4))
  have hH : 0<H := lt_min hHs (lt_min hHn (by norm_num))
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL hH
  have Hthreshold := mid_uniform_shift_threshold hsc hε (by linarith [hsc.delta_pos]) Hpow
    (HA.mono fun N h z hz => (h z hz).2.2.1)
    (by positivity : 0 ≤ 1+Ca+K₀*Ca) (by norm_num : (0:ℝ)<1/4)
  have HLthreshold := eventually_mul_rpow_neg_le hsc.delta_pos (mul_nonneg hCa hCh) (by norm_num : (0:ℝ)<1/4)
  let F := Real.sqrt (Cn+C₂)+E+(1+E₀)*(Cn+C₂)
  let D₀ := 2+Cg+Cp+Cj
  have hD₀ : 1≤D₀ := by unfold D₀; linarith
  refine ⟨Real.sqrt 720*F*D₀^7,by positivity,?_⟩
  filter_upwards [HA,HG,HP,HJ,Hh,HL,Hhsmall,HLsmall,Hthreshold,HLthreshold,hsc.r_le_h,hsc.positive_lengths,
    shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (2:ℕ)] with
    N hpow hg hpRow hj hh hl hhsm hlsm hth hlth hrh hp hb hN z hz s hs a p A w hwm hwb hwcase U lam hlam
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hb z hz
  have hn : 1≤N := by omega
  have hn0 : 0<N := by omega
  have hn1 : (1:ℝ)≤N := by exact_mod_cast hn
  have hnR : 0<(N:ℝ) := by linarith
  have hNp : 1≤(N:ℝ)^ε := Real.one_le_rpow hn1 hε.le
  have hh1 : a.h N≤1 := (by simpa only [mul_one] using hh z hz : a.h N≤Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hhsm)
  have hLH : a.L N≤H :=
    (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsm))
  have hB4 : 4*a.B N≤1 := by
    have h := hBL.trans (hLH.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hLL : a.L N ≤ a.h N := by
    refine (hl z hz).trans (mul_le_of_le_one_left hhpos.le ?_)
    exact hlsm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))
  have hsmallL : Ca*a.L N/(N:ℝ) ≤ 1/4 := by
    calc
      _ ≤ Ca*a.h N := (div_le_self (by positivity) hn1).trans (mul_le_mul_of_nonneg_left hLL hCa)
      _ ≤ Ca*(Ch*(N:ℝ)^(-hsc.delta)) := mul_le_mul_of_nonneg_left
        (by simpa only [mul_one] using hh z hz) hCa
      _ = (Ca*Ch)*(N:ℝ)^(-hsc.delta) := by ring
      _ ≤ _ := hlth
  obtain ⟨hMm,hM0,hM2,Hshift⟩ := HT s hs _ hL (hLH.trans (min_le_left _ _))
    _ _ _ hc hcB hB4 hν hν1 N hn0 (hth z hz) hsmallL
  have hAm := mid_N2_A_measurable hsy.frame hs hL.le hL1 D.hχ hc hB hν
  let w₀ (u : ℝ) := 1-u/(a.L N)
  have hw₀ : Measurable w₀ := measurable_const.sub (measurable_id.div_const _)
  have hw₀b := cut_mix_complement_tri_weight hL
  let U₀ := 2*a.L N*a.c N^(-(2:ℝ))
  have hAb (i k : Phase) : ‖A i k‖ ≤ U₀ :=
    (HA₀ s hs _ hL hL1 _ _ _ hc hcB hν w₀ hw₀ hw₀b i k).1
  have hUb (i k : Phase) : ‖U i k‖ ≤ U₀ :=
    (HA₀ s hs _ hL hL1 _ _ _ hc hcB hν w hwm hwb i k).1
  have hgm := (hfixed N (a.r N) (a.h N) s hr hhpos hh1 hs).2.2.1
  obtain ⟨hgd,hDgm,⟨Q,hQ,hDb⟩,hG2,hD2,hD1,_,_⟩ := hg z hz s hs
  let G := Cg*(N:ℝ)^ε*midG a N
  let M₂ := Cg*(N:ℝ)^ε*midM2 a N
  let M₁ := Cg*(N:ℝ)^ε*midM1 a N
  let P := Cp*(N:ℝ)^ε*(Real.sqrt (a.h N)*a.r N^d)
  have hG : 0≤G := by unfold G midG; positivity
  have hM₂ : 0≤M₂ := by unfold M₂ midM2 midG; positivity
  have hM₁ : 0≤M₁ := by unfold M₁ midM1 midD; positivity
  have hP : 0≤P := by unfold P; positivity
  have ha0 : a.d = 0 := le_antisymm (hdα z hz) (hsc.d_nonneg z hz)
  have hp' : rowNorm (vlasovMeasure D.g s) p ≤ ENNReal.ofReal P := by
    unfold P
    rw [hd0,← ha0]
    exact hpRow z hz s hs
  have HM := HN hN hs hr (hrh z hz) hh1 hc hcB hBL hB4 hν hν1 hL
    (hLH.trans ((min_le_right _ _).trans (min_le_left _ _))) P G M₂ M₁ Q U₀ C₀ C₂ E₀
    hP hG hM₂ hM₁ hQ (by dsimp [U₀]; positivity) hC₂ hE₀.le hp'
    hgm hgd hDgm hDb hG2 hD2 hD1 hAm hAb hMm hM0 hM2
    (fun t ht => (Hshift t ht.1 ht.2).2) w hwm hwb hwcase U₀
    (by dsimp [U₀]; positivity) hUb lam hlam
  let q := D₀*(N:ℝ)^ε
  let J : ℝ := shellJ (a.B N) (a.c N)
  have hq : 1≤q := one_le_mul_of_one_le_of_one_le hD₀ hNp
  have hNq : (N:ℝ)^ε≤q := le_mul_of_one_le_left (by positivity) hD₀
  have hJ : J+1≤q := by
    have h := hj z hz
    unfold J q D₀
    nlinarith [mul_nonneg hCg (show 0≤(N:ℝ)^ε by positivity),
      mul_nonneg hCp (show 0≤(N:ℝ)^ε by positivity)]
  have hBpow : a.B N^d ≤ q*a.B N^a.d := by
    rw [show d=d-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hn z hz _ (hpow z hz).2.2.2.1 (by linarith)).trans hNq) (by positivity)
  have hrpow : a.r N^d ≤ q*a.r N^a.d := by
    rw [show d=d-a.d+a.d by ring,Real.rpow_add hr]
    exact mul_le_mul_of_nonneg_right ((Hpow N hn z hz _ (hpow z hz).1 ((hrh z hz).trans hh1)).trans hNq) (by positivity)
  have hgq : Cg*(N:ℝ)^ε≤q := mul_le_mul_of_nonneg_right (by unfold D₀; linarith) (by positivity)
  have hpq : Cp*(N:ℝ)^ε≤q := mul_le_mul_of_nonneg_right (by unfold D₀; linarith) (by positivity)
  have hsq : (1:ℝ) ≤ q := hq
  have Hscale := cut_sym_N4_scale a hn0 hq (show 0≤Cn+C₂ by positivity) hE hE₀.le
    zero_le_one (show 0≤Cp*(N:ℝ)^ε by positivity) hsq hpq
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
