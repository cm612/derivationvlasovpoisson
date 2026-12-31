module

public import RieszChaos.ProofsB.Cut.MixJetWFixed
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveRow
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows
public import RieszChaos.ProofsB.Cut.NineTrial
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology ENNReal

set_option maxHeartbeats 760000 in
theorem cut_mix_W_second (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hα2 : D.α ≤ 2)
    {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z ∈ K, (sc z).d ≤ 2-D.α) :
    UniformShellTimeStarBound K D.T
      (fun z N s=>midRawL2 (D.F N) s (fun X : Config N=>-midRetainedTerm (shlP D.T ((sc z).h N) D.α D.χ ((sc z).r N) (D.F N) D.flow.Φ s)
        (centredKernel D.α (D.F N) D.χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) D.flow.Φ s s) X))
      (fun z N=>midTNormScale (sc z) N) := by
  intro η hη
  let ε := η/4
  have hε : 0<ε := div_pos hη (by norm_num)
  obtain ⟨d₀,A,hd₀,hd₀half,hd₀α,hA,HA,Hexp⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨C,hC,C₂,hC₂,HT⟩ := cut_mix_W_fixed D hm ha hα2 hd₀ hd₀half hd₀α
  obtain ⟨h₀,hh₀,hh₀1,Cp,hCp,HP⟩ := cut_mix_primitive_row D hm ha hε
  obtain ⟨_,_,HGm⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).2.1 false ε hε
  obtain ⟨Cg,hCg,HG⟩ := (cut_mix_canonical_marked_rows D hsc hm ha hα2 hdα).1 ε hε
  obtain ⟨Cs,hCs,HS⟩ := cut_nine_trial D hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min hh₀ zero_lt_one)
  let Cmax := max (C*(Cs+1)*(Cj+1)*Cp) (Cg*C₂)
  have hCm : 0≤Cmax := (mul_nonneg hCg hC₂).trans (le_max_right _ _)
  refine ⟨Real.sqrt 240*Cmax,by positivity,?_⟩
  filter_upwards [HA,HG,HGm,HS,HJ,Hh,Hsmall,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (2:ℕ)] with N hpow hg hgm hscore hj hh hhsmall hrh hp hbasic hN z hz s hs
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hB1 : (sc z).B N≤1 := by linarith
  have hc1 := hcB.trans hB1
  have hhs : (sc z).h N≤h₀ := (by simpa only [mul_one] using hh z hz : (sc z).h N≤Ch*(N:ℝ)^(-hsc.delta)).trans ((by simpa using hhsmall : Ch*(N:ℝ)^(-hsc.delta)≤ min h₀ 1).trans (min_le_left _ _))
  have hh1 : (sc z).h N≤1 := (by simpa only [mul_one] using hh z hz : (sc z).h N≤Ch*(N:ℝ)^(-hsc.delta)).trans ((by simpa using hhsmall : Ch*(N:ℝ)^(-hsc.delta)≤ min h₀ 1).trans (min_le_right _ _))
  have hN₁ : 1 ≤ N := by omega
  have hn : (1:ℝ)≤N := by exact_mod_cast hN₁
  have hn0 : 0<(N:ℝ) := by linarith
  have hr1 : (sc z).r N≤1 := (hrh z hz).trans hh1
  have hcPow : (sc z).c N^(-(1:ℝ)/2+d₀)≤(N:ℝ)^ε*(sc z).c N^(-(1:ℝ)/2+(sc z).d) := by
    rw [show -(1:ℝ)/2+d₀=d₀-(sc z).d+(-(1:ℝ)/2+(sc z).d) by ring,Real.rpow_add hc]
    exact mul_le_mul_of_nonneg_right (Hexp N hN₁ z hz _ (hpow z hz).2.2.1 hc1) (by positivity)
  have hrPow : (sc z).r N^d₀≤(N:ℝ)^ε*(sc z).r N^(sc z).d := by
    rw [show d₀=d₀-(sc z).d+(sc z).d by ring,Real.rpow_add hr]
    exact mul_le_mul_of_nonneg_right (Hexp N hN₁ z hz _ (hpow z hz).1 hr1) (by positivity)
  let G := Cg*(N:ℝ)^ε*midG (sc z) N
  have hG₀ : 0≤G := by unfold G midG; positivity
  let P := Cp*(N:ℝ)^ε*(Real.sqrt ((sc z).h N)*((sc z).r N)^d₀)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hLscore := hscore s (profileTimeInterval_subset hs)
  let V := midRetainedTerm (N:=N) (shlP D.T ((sc z).h N) D.α D.χ ((sc z).r N) (D.F N) D.flow.Φ s)
    (centredKernel D.α (D.F N) D.χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) D.flow.Φ s s)
  have hM3 := hg z hz s hs
  have Hsqrt := HT hN hs hLscore hr (hrh z hz) hh1 hc hcB hB1 hν hν1 (hgm z hz s hs).1 P G hP hG₀
    (HP N hN d₀ hd₀ hd₀α _ _ s hr (hrh z hz) hhs hs) hM3.2.2.2.1
  let R := C*(Cs*(N:ℝ)^ε+1)*(shellJ ((sc z).B N) ((sc z).c N)+1:ℕ)*P+
    G*C₂*((sc z).c N)^(-(1:ℝ)/2+d₀)/Real.sqrt (N:ℝ)
  have hJ' : ((shellJ ((sc z).B N) ((sc z).c N)+1:ℕ):ℝ)≤(Cj+1)*(N:ℝ)^ε := by
    push_cast
    have hj' := hj z hz
    have hp1 : 1≤(N:ℝ)^ε := Real.one_le_rpow hn hε.le
    nlinarith
  have hRbound : R≤Cmax*(N:ℝ)^(4*ε)*midTNormScale (sc z) N := by
    unfold R midTNormScale midSourceT G P
    have hpow₄ : (N:ℝ)^(4*ε)=((N:ℝ)^ε)^4 := by
      rw [← Real.rpow_natCast ((N:ℝ)^ε) 4, ← Real.rpow_mul hn0.le]
      congr 1
      norm_num
      ring
    have hscore' : Cs*(N:ℝ)^ε+1 ≤ (Cs+1)*(N:ℝ)^ε := by
      have H1 := Real.one_le_rpow hn hε.le
      nlinarith
    have hpower₁ : (N:ℝ)^ε * (N:ℝ)^ε ≤ (N:ℝ)^(4*ε) := by
      rw [← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have h1 : C*(Cs*(N:ℝ)^ε+1)*(shellJ ((sc z).B N) ((sc z).c N)+1:ℕ)*
        (Cp*(N:ℝ)^ε*(Real.sqrt ((sc z).h N)*((sc z).r N)^d₀)) ≤
        Cmax*(N:ℝ)^(4*ε)*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
      calc
        _ ≤ C*((Cs+1)*(N:ℝ)^ε)*((Cj+1)*(N:ℝ)^ε)*
            (Cp*(N:ℝ)^ε*(Real.sqrt ((sc z).h N)*((N:ℝ)^ε*((sc z).r N)^(sc z).d))) := by gcongr
        _ = C*(Cs+1)*(Cj+1)*Cp*(N:ℝ)^(4*ε)*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
          rw [hpow₄]
          ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    have h2 : Cg*(N:ℝ)^ε*midG (sc z) N*C₂*((sc z).c N)^(-(1:ℝ)/2+d₀)/Real.sqrt (N:ℝ)≤
      Cmax*(N:ℝ)^(4*ε)*((N:ℝ)^(-(1:ℝ)/2)*midG (sc z) N*((sc z).c N)^(-(1:ℝ)/2+(sc z).d)) := by
      calc _ ≤ Cg*(N:ℝ)^ε*midG (sc z) N*C₂*((N:ℝ)^ε*(sc z).c N^(-(1:ℝ)/2+(sc z).d))/Real.sqrt (N:ℝ) := by gcongr
        _ = Cg*C₂*((N:ℝ)^ε*(N:ℝ)^ε)*((N:ℝ)^(-(1:ℝ)/2)*midG (sc z) N*((sc z).c N)^(-(1:ℝ)/2+(sc z).d)) := by
          rw [show -(1:ℝ)/2= -((1:ℝ)/2) by ring,Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hpower₁ (by positivity) hCm) (by unfold midG; positivity)
    exact (add_le_add h1 h2).trans_eq (by rw [mul_add]; ring)
  have hTpos : 0 ≤ midTNormScale (sc z) N := by unfold midTNormScale midSourceT midG; positivity
  change |midRawL2 (D.F N) s (fun X=>-V X)|≤Real.sqrt 240*Cmax*(N:ℝ)^η*|midTNormScale (sc z) N|
  have hpos : 0 ≤ midRawL2 (D.F N) s (fun X=>-V X) := Real.sqrt_nonneg _
  rw [abs_of_nonneg hpos,abs_of_nonneg hTpos]
  exact Hsqrt.trans ((mul_le_mul_of_nonneg_left hRbound (Real.sqrt_nonneg _)).trans
    (by have hpow := Real.rpow_le_rpow_of_exponent_le hn (show 4*ε≤η by unfold ε; linarith); calc _ ≤ Real.sqrt 240*(Cmax*((N:ℝ)^η)*midTNormScale (sc z) N) := by gcongr
        _ = _ := by ring))
end RieszChaos.ProofsB
