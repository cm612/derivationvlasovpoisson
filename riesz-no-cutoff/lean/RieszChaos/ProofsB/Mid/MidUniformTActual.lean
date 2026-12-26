module
public import RieszChaos.ProofsB.Mid.MidRetainedTActual
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent
public import RieszChaos.ProofsB.Mid.MidRawCertificate
public import RieszChaos.ProofsB.Mid.MidRawShiftedResidual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
/-- Uniform star second norm of the actual retained T, including the
arbitrary compact scale family. Only the exact M3 G-row is supplied
as an explicit input. -/
theorem mid_uniform_T_actual {K : Set ℝ} {sc : ℝ→MidScales}
    (hsc : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    {χ : ℝ→ℝ} (hα : IsRieszExponent α) (hα2 : α≤2) (hdα : ∀ z∈K,(sc z).d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hG : ∀ η : ℝ,0<η→∃ C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 T,∀ i : Phase,
      ∫ j,‖fderiv ℝ (fun v : Pos=>shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s (i.1,v) j) i.2‖^2 ∂(vlasovMeasure f s)≤
      (C*(N:ℝ)^η*midG (sc z) N)^2) :
    UniformShellTimeStarBound K T
      (fun z N s=>midRawL2 f s (fun X : Config N=>-midRetainedTerm (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s)
        (centredKernel α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) Φ s s) X))
      (fun z N=>midTNormScale (sc z) N) := by
  intro η hη
  let ε := η/4
  have hε : 0<ε := div_pos hη (by norm_num)
  obtain ⟨d₀,A,hd₀,hd₀half,hd₀α,hA,HA,Hexp⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨h₀,C,C₂,hh₀,hC,hC₂,HT⟩ := mid_retained_T_actual hα hα2 hd₀ hd₀half hd₀α hb hframe hχ
  obtain ⟨Cg,hCg,HG⟩ := hG ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min hh₀ zero_lt_one)
  let Cmax := max (C*(Cj+1)) (Cg*C₂)
  have hCm : 0≤Cmax := (mul_nonneg hC (by positivity)).trans (le_max_left _ _)
  refine ⟨Real.sqrt 240*Cmax,by positivity,?_⟩
  filter_upwards [HA,HG,HJ,Hh,Hsmall,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop 1] with N ha hg hj hh hhsmall hrh hp hbasic hN z hz s hs
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hB1 : (sc z).B N≤1 := by linarith
  have hc1 := hcB.trans hB1
  have hhs : (sc z).h N≤h₀ := (by simpa only [mul_one] using hh z hz : (sc z).h N≤Ch*(N:ℝ)^(-hsc.delta)).trans ((by simpa using hhsmall : Ch*(N:ℝ)^(-hsc.delta)≤ min h₀ 1).trans (min_le_left _ _))
  have hh1 : (sc z).h N≤1 := (by simpa only [mul_one] using hh z hz : (sc z).h N≤Ch*(N:ℝ)^(-hsc.delta)).trans ((by simpa using hhsmall : Ch*(N:ℝ)^(-hsc.delta)≤ min h₀ 1).trans (min_le_right _ _))
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hr1 : (sc z).r N≤1 := (hrh z hz).trans hh1
  have hcPow : (sc z).c N^(-(1:ℝ)/2+d₀)≤(N:ℝ)^ε*(sc z).c N^(-(1:ℝ)/2+(sc z).d) := by
    rw [show -(1:ℝ)/2+d₀=d₀-(sc z).d+(-(1:ℝ)/2+(sc z).d) by ring,Real.rpow_add hc]
    exact mul_le_mul_of_nonneg_right (Hexp N hN z hz _ (ha z hz).2.2.1 hc1) (by positivity)
  have hrPow : (sc z).r N^d₀≤(N:ℝ)^ε*(sc z).r N^(sc z).d := by
    rw [show d₀=d₀-(sc z).d+(sc z).d by ring,Real.rpow_add hr]
    exact mul_le_mul_of_nonneg_right (Hexp N hN z hz _ (ha z hz).1 hr1) (by positivity)
  let G := Cg*(N:ℝ)^ε*midG (sc z) N
  have hG₀ : 0≤G := by unfold G midG; positivity
  have H := HT _ _ hr (hrh z hz) hhs s hs _ _ _ hc hcB hB1 hν hν1 N hN G hG₀ (hg z hz s hs)
  let V := midRetainedTerm (N:=N) (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s)
    (centredKernel α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) Φ s s)
  have H' : (∫ X,V X^2 ∂(productLaw f s N))≤240*(C*(shellJ ((sc z).B N) ((sc z).c N)+1:ℕ)*Real.sqrt ((sc z).h N)*((sc z).r N)^d₀+
    G*C₂*((sc z).c N)^(-(1:ℝ)/2+d₀)/Real.sqrt (N:ℝ))^2 := H
  let R := C*(shellJ ((sc z).B N) ((sc z).c N)+1:ℕ)*Real.sqrt ((sc z).h N)*((sc z).r N)^d₀+
    G*C₂*((sc z).c N)^(-(1:ℝ)/2+d₀)/Real.sqrt (N:ℝ)
  have hR : 0≤R := by unfold R; positivity
  have Hsqrt : midRawL2 f s (fun X=>-V X)≤Real.sqrt 240*R := by
    unfold midRawL2
    simp only [neg_pow_two]
    refine (Real.sqrt_le_sqrt H').trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hR]
  have hJ' : ((shellJ ((sc z).B N) ((sc z).c N)+1:ℕ):ℝ)≤(Cj+1)*(N:ℝ)^ε := by
    push_cast
    have hj' := hj z hz
    have hp1 : 1≤(N:ℝ)^ε := Real.one_le_rpow hn hε.le
    nlinarith
  have hRbound : R≤Cmax*(N:ℝ)^(2*ε)*midTNormScale (sc z) N := by
    unfold R midTNormScale midSourceT G
    have hpow : (N:ℝ)^(2*ε)=(N:ℝ)^ε*(N:ℝ)^ε := by rw [show 2*ε=ε+ε by ring,Real.rpow_add hn0]
    rw [hpow, mul_add]
    have h1 : C*(shellJ ((sc z).B N) ((sc z).c N)+1:ℕ)*Real.sqrt ((sc z).h N)*((sc z).r N)^d₀≤
      Cmax*((N:ℝ)^ε*(N:ℝ)^ε)*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by
      calc _ ≤ C*((Cj+1)*(N:ℝ)^ε)*Real.sqrt ((sc z).h N)*((N:ℝ)^ε*(sc z).r N^(sc z).d) := by gcongr
        _ = C*(Cj+1)*((N:ℝ)^ε*(N:ℝ)^ε)*(Real.sqrt ((sc z).h N)*(sc z).r N^(sc z).d) := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    have h2 : Cg*(N:ℝ)^ε*midG (sc z) N*C₂*((sc z).c N)^(-(1:ℝ)/2+d₀)/Real.sqrt (N:ℝ)≤
      Cmax*((N:ℝ)^ε*(N:ℝ)^ε)*((N:ℝ)^(-(1:ℝ)/2)*midG (sc z) N*((sc z).c N)^(-(1:ℝ)/2+(sc z).d)) := by
      calc _ ≤ Cg*(N:ℝ)^ε*midG (sc z) N*C₂*((N:ℝ)^ε*(sc z).c N^(-(1:ℝ)/2+(sc z).d))/Real.sqrt (N:ℝ) := by gcongr
        _ = Cg*C₂*((N:ℝ)^ε*(N:ℝ)^ε)*((N:ℝ)^(-(1:ℝ)/2)*midG (sc z) N*((sc z).c N)^(-(1:ℝ)/2+(sc z).d)) := by
          rw [show -(1:ℝ)/2= -((1:ℝ)/2) by ring,Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by unfold midG; positivity)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hTpos : 0 ≤ midTNormScale (sc z) N := by unfold midTNormScale midSourceT midG; positivity
  change |midRawL2 f s (fun X=>-V X)|≤Real.sqrt 240*Cmax*(N:ℝ)^η*|midTNormScale (sc z) N|
  have hpos : 0 ≤ midRawL2 f s (fun X=>-V X) := Real.sqrt_nonneg _
  rw [abs_of_nonneg hpos,abs_of_nonneg hTpos]
  exact Hsqrt.trans ((mul_le_mul_of_nonneg_left hRbound (Real.sqrt_nonneg _)).trans
    (by have hpow := Real.rpow_le_rpow_of_exponent_le hn (show 2*ε≤η by unfold ε; linarith); calc _ ≤ Real.sqrt 240*(Cmax*((N:ℝ)^η)*midTNormScale (sc z) N) := by gcongr
        _ = _ := by ring))
end RieszChaos.ProofsB
