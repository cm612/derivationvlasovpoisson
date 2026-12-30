module
public import RieszChaos.ProofsB.Mid.MidN5DriftActual
public import RieszChaos.ProofsB.Mid.MidN5ScaleAlgebra
public import RieszChaos.ProofsB.Mid.MidZScaleAlgebra
public import RieszChaos.ProofsB.Mid.MidUniformShiftThreshold
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Uniform second norm of the physical N5 drift correction over the compact
scale family. The three quantitative M3 rows and finite-scale
second velocity regularity are the only explicit primitive inputs. -/
theorem mid_uniform_N5_drift_actual {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α  ≤  2) (hdα : ∀ z∈K,(sc z).d  ≤  2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 T,
      let p := micTriDrift T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))) :
    UniformShellTimeStarBound K T
      (fun z N s=>midRawL2 f s (fun X : Config N=>(N:ℝ)⁻¹*midTripleSum (fun i j k=>
        micTriDrift T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s ((X i).1,(X i).2+(N:ℝ)⁻¹•n2A α f χ ((sc z).B N) ((sc z).c N) ((sc z).nu N) ((sc z).L N) s Φ (X i) (X k)) (X j)-
        micTriDrift T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s (X i) (X j))))
      (fun z N=>midU (sc z) N+((sc z).L N/(sc z).h N)*midG (sc z) N*(sc z).B N^(1+(sc z).d)) := by
  intro η hη
  let ε := min (η/6) (hsc.delta/2)
  have hε : 0<ε := lt_min (by positivity) (by positivity [hsc.delta_pos])
  have hεd : ε<hsc.delta := (min_le_right _ _).trans_lt (by linarith [hsc.delta_pos])
  obtain ⟨d₀,A,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨L₀,C,D,CF,CI,CS,CD,hL₀,hL₀1,hC,hD,hCF,hCI,hCS,hCD,HZ⟩ :=
    mid_N5_drift_actual hα hα2 hd₀ hd₀half hd₀α hb hframe hχ
  let h₀ := (1:ℝ)
  have hh₀ : 0<h₀ := by norm_num
  have Hc := mid_uniform_shift_threshold hsc hε hεd Hpow (HA.mono fun N h z hz=>(h z hz).2.2.1)
    (show 0  ≤  1+C+D*C by positivity) (by norm_num : 0<(1:ℝ)/4)
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  have Hhsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min hh₀ zero_lt_one)
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL (lt_min hL₀ (by norm_num : (0:ℝ)<1/4))
  have HCL := eventually_mul_rpow_neg_le hsc.delta_pos (mul_nonneg hC hCh) (by norm_num : 0<(1:ℝ)/4)
  obtain ⟨Cg,hCg,HG⟩ := hrows ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  let E := 1+Cg+Cj
  let F := max (max CF CI) (max CS CD)
  have hE : 1  ≤  E := by unfold E; linarith
  have hF : 0  ≤  F := hCF.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨Real.sqrt 720*F*E^5,by positivity,?_⟩
  filter_upwards [HA,Hc,Hh,HL,Hhsmall,HLsmall,HCL,HG,HJ,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hc' hh hl hhsmall hlsmall hcl hg hj hrh hp hbasic hN z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,_,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hh' : a.h N  ≤  min h₀ 1 := (by simpa only [mul_one] using hh z hz : a.h N  ≤  Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hhsmall)
  have hL' : a.L N  ≤  min L₀ (1/4) := (hl z hz).trans ((mul_le_of_le_one_right (by positivity) (hh'.trans (min_le_right _ _))).trans (by simpa using hlsmall))
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ)  ≤  N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hLh : a.L N  ≤  a.h N := by
    have hstep : CL*(N:ℝ)^(-hsc.delta)  ≤  1 := ((by simpa using hlsmall : CL*(N:ℝ)^(-hsc.delta)  ≤  min L₀ (1/4)).trans (min_le_left _ _)).trans hL₀1
    exact (hl z hz).trans (mul_le_of_le_one_left hhpos.le hstep)
  have hsmallL : C*a.L N/(N:ℝ)  ≤  1/4 := by
    calc
      _  ≤  C*a.h N := (div_le_self (by positivity) hn).trans (mul_le_mul_of_nonneg_left hLh hC)
      _  ≤  C*(Ch*(N:ℝ)^(-hsc.delta)) := mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hh z hz) hC
      _ = (C*Ch)*(N:ℝ)^(-hsc.delta) := by ring
      _  ≤  1/4 := by simpa using hcl
  let Q := E*(N:ℝ)^ε
  let G := Cg*(N:ℝ)^ε*midG a N/a.h N
  let M₂ := Cg*(N:ℝ)^ε*midM2 a N/a.h N
  let M₁ := Cg*(N:ℝ)^ε*midM1 a N/a.h N
  have hqN : 1  ≤  (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  have hQ : 1  ≤  Q := by exact one_le_mul_of_one_le_of_one_le hE hqN
  have hQ' : (N:ℝ)^ε  ≤  Q := by exact le_mul_of_one_le_left (by positivity) hE
  have hG : 0  ≤  G := by unfold G midG; positivity
  have hM₂ : 0  ≤  M₂ := by unfold M₂ midM2 midG; positivity
  have hM₁ : 0  ≤  M₁ := by unfold M₁ midM1 midD; positivity
  have hgQ : Cg*(N:ℝ)^ε  ≤  Q := mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity)
  have hJQ : ((shellJ (a.B N) (a.c N):ℕ):ℝ)+1  ≤  Q := by
    have hj' := hj z hz
    unfold Q E
    nlinarith [mul_nonneg hCg (show 0  ≤  (N:ℝ)^ε by positivity)]
  have hBpow : a.B N^d₀  ≤  Q*a.B N^a.d := by
    rw [show d₀=d₀-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.1 (by linarith)).trans hQ') (by positivity)
  have hrpow : a.r N^d₀  ≤  Q*a.r N^a.d := by
    rw [show d₀=d₀-a.d+a.d by ring,Real.rpow_add hr]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).1 ((hrh z hz).trans (hh'.trans (min_le_right _ _)))).trans hQ') (by positivity)
  have hBplus : a.B N^(1+d₀)  ≤  Q*a.B N^(1+a.d) := by
    rw [show 1+d₀=(d₀-a.d)+(1+a.d) by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.1 (by linarith)).trans hQ') (by positivity)
  obtain ⟨hpd,hpm,hgm,hgd,hHm,⟨P,Q₀,B₀,hP,hQ₀,hB₀,hpb,hgb,hHb⟩,hg₀,hm₂,hm₁⟩ := hg z hz s hs
  have H := HZ _ _ hr (hrh z hz) s hs _ hL (hL'.trans (min_le_left _ _)) _ _ _ hc hcB hBL (by have hb := hBL.trans (hL'.trans (min_le_right _ _)); linarith) hν hν1 N hN0
    (hc' z hz) hsmallL hpd hpm hgm hgd hHm P Q₀ B₀ G M₂ M₁ hP hQ₀ hB₀ hG hM₂ hM₁ hpb hgb hHb hg₀ hm₂ hm₁
  let J := (shellJ (a.B N) (a.c N):ℝ)
  let R := CF*G*Real.sqrt (a.L N)*J*a.B N^d₀/Real.sqrt N+
    CI*G*a.L N*J*a.B N^(1+d₀)+CS*a.L N*J^2*a.B N^(2*d₀)*M₂/N+
    Real.sqrt N*(CD*a.L N*J^2*a.B N^(2*d₀)*M₁/N)
  have hR : 0 ≤ R := by unfold R J; positivity
  let R₀ := midU a N+(a.L N/a.h N)*midG a N*a.B N^(1+a.d)
  have hR' : R ≤ F*Q^5*R₀ := by
    have hG' : a.h N*G ≤ Q*midG a N := by
      unfold G
      rw [mul_comm (a.h N),div_mul_cancel₀ _ (show a.h N≠0 from hhpos.ne')]
      exact mul_le_mul_of_nonneg_right hgQ (by unfold midG; positivity)
    have hM₂' : a.h N*M₂ ≤ Q*midM2 a N := by
      unfold M₂
      rw [mul_comm (a.h N),div_mul_cancel₀ _ (show a.h N≠0 from hhpos.ne')]
      exact mul_le_mul_of_nonneg_right hgQ (by unfold midM2 midG; positivity)
    have hM₁' : a.h N*M₁ ≤ Q*midM1 a N := by
      unfold M₁
      rw [mul_comm (a.h N),div_mul_cancel₀ _ (show a.h N≠0 from hhpos.ne')]
      exact mul_le_mul_of_nonneg_right hgQ (by unfold midM1 midD; positivity)
    refine le_trans ?_ (mid_N5_scale_algebra a N hN0 hQ hF (by positivity) hJQ hG hM₂ hM₁ hG' hM₂' hM₁' hB hL hr hhpos hLh hBpow hrpow hBplus)
    unfold R
    gcongr
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hqpow : Q^5  ≤  E^5*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 5,←Real.rpow_mul hn0.le]
    gcongr
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num : (0:ℝ)  ≤  5)).trans (by linarith)
  have H' : Real.sqrt (∫ X : Config N,((N:ℝ)⁻¹*midTripleSum (fun i j k=>
        micTriDrift T (a.h N) (shellSymmetrisedKernel α χ (a.r N) f) Φ s ((X i).1,(X i).2+(N:ℝ)⁻¹•n2A α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ (X i) (X k)) (X j)-
        micTriDrift T (a.h N) (shellSymmetrisedKernel α χ (a.r N) f) Φ s (X i) (X j)))^2 ∂(productLaw f s N)) ≤ Real.sqrt 720*R := by
    refine (Real.sqrt_le_sqrt (show _ ≤ 720*R^2 from H)).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq hR]
  unfold midRawL2
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  refine H'.trans ((mul_le_mul_of_nonneg_left hR' (Real.sqrt_nonneg _)).trans ?_)
  have hR₀ : 0 ≤ R₀ := by unfold R₀; simp only [midU,midG,midC2,midM2,midM1,midD]; positivity
  rw [abs_of_nonneg hR₀]
  calc _ ≤ Real.sqrt 720*(F*(E^5*(N:ℝ)^η)*R₀) := by gcongr
    _ = _ := by ring
end RieszChaos.ProofsB
