module
public import RieszChaos.ProofsB.Mid.MidIndependentBoundActual
public import RieszChaos.ProofsB.Mid.MidIndependentScaleAlgebra
public import RieszChaos.ProofsB.Mid.MidUniformAllExponent
public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidDerivativeShellCover
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Uniform independent residual E1 at the exact physical scale,
including the soft spatial and velocity transitions. The sole
quantitative input is the three M3 rows of the true primitive. -/
theorem mid_uniform_independent_actual {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    {S : (N : ℕ)  →  ℝ  →  Config N  →  Config N} (hS : ∀ N,IsRieszParticleFlow α (S N))
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let g := midPrimitiveG (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s)
      let μ := vlasovMeasure f s
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N)^2) ∧
      (∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (position j-ζ)‖) ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).r N)^(sc z).d))) :
    UniformShellTimeStarBound K T
      (fun z N s=>configL1Norm f s (fun X=>particleTransportDerivative T (S N) (midPhysicalP α T f Φ χ (sc z)) s X+
        pairKernelAverage (shellSymmetrisedKernel α χ ((sc z).r N) f s) X+midPhysicalW α T f Φ χ (sc z) s X))
      (fun z N=>midRawResidualScale (sc z) N) := by
  intro η hη
  let ε := η/4
  have hε : 0<ε := by positivity
  obtain ⟨d₀,A,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨h₀,C,hh₀,hC,H⟩ := mid_independent_bound_actual hα hα2 hd₀ hd₀half hd₀α hb hframe hχ
  obtain ⟨Cg,hCg,HG⟩ := hrows ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min hh₀ zero_lt_one)
  let E := 1+Cg+Cj
  have hE : 1 ≤ E := by unfold E; linarith
  refine ⟨2*C*E^3,by positivity,?_⟩
  filter_upwards [HA,HG,HJ,Hh,Hsmall,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hg hj hh hsmall hrh hp hbsc hN z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbsc z hz
  have hB1 : a.B N ≤ 1 := by change (sc z).B N ≤ 1; linarith
  have hh' : a.h N ≤ min h₀ 1 := (by simpa only [mul_one] using hh z hz : a.h N ≤ Ch*(N:ℝ)^(-hsc.delta)).trans (by simpa using hsmall)
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  let Q := E*(N:ℝ)^ε
  let D := Cg*(N:ℝ)^ε*midD a N
  let G := Cg*(N:ℝ)^ε*midG a N
  let W := Cg*(N:ℝ)^ε*a.r N^a.d
  have hqN : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hE hqN
  have hQ' : (N:ℝ)^ε ≤ Q := le_mul_of_one_le_left (by positivity) hE
  have hD : 0 ≤ D := by unfold D midD; positivity
  have hG : 0 ≤ G := by unfold G midG; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  have hgQ : Cg*(N:ℝ)^ε ≤ Q := mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity)
  have hJQ : (shellJ (a.B N) (a.c N/2):ℝ) ≤ Q := by
    have HJ' : (shellJ (a.B N) (a.c N/2):ℝ) ≤ (shellJ (a.B N) (a.c N):ℝ)+1 := by exact_mod_cast mid_shell_count_half hB hc
    refine HJ'.trans ?_
    have hj' := hj z hz
    unfold Q E
    nlinarith [mul_nonneg hCg (show 0 ≤ (N:ℝ)^ε by positivity)]
  have hpow (x b : ℝ) (hx : 0<x) (hlo : (N:ℝ)^(-A) ≤ x) (hhi : x ≤ 1) :
      x^(b+d₀) ≤ Q*x^(b+a.d) := by
    rw [show b+d₀=d₀-a.d+(b+a.d) by ring,Real.rpow_add hx]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz x hlo hhi).trans hQ') (by positivity)
  have hrd : a.r N^d₀ ≤ Q*a.r N^a.d := by
    simpa only [zero_add] using hpow _ 0 hr (ha z hz).1 ((hrh z hz).trans (hh'.trans (min_le_right _ _)))
  have hcd := hpow _ 1 hc (ha z hz).2.2.1 (hcB.trans hB1)
  have hBd := hpow _ 1 hB (ha z hz).2.2.2.1 hB1
  have hBneg := hpow _ (-(1:ℝ)/2) hB (ha z hz).2.2.2.1 hB1
  obtain ⟨hDr,hGr,hWr⟩ := hg z hz s hs
  have H1 := H _ _ hr (hrh z hz) (hh'.trans (min_le_left _ _)) s hs _ _ _ hc hcB hB1 hν N hN0 (S N) (hS N) D G W hD hG hW hDr hGr hWr
  have H2 := mid_independent_scale_algebra a N hN0 hQ (by positivity : 0 ≤ (shellJ (a.B N) (a.c N/2):ℝ)) hJQ hD hG hW
    (mul_le_mul_of_nonneg_right hgQ (by unfold midD; positivity))
    (mul_le_mul_of_nonneg_right hgQ (by unfold midG; positivity))
    (mul_le_mul_of_nonneg_right hgQ (by positivity)) hr hhpos (hh'.trans (min_le_right _ _)) hc hB hL he hν hrd hcd hBd hBneg
  have hqp : Q^3 ≤ E^3*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 3,←Real.rpow_mul hn0.le]
    gcongr
    unfold ε
    norm_num
    linarith
  have hR : 0 ≤ midRawResidualScale a N := by
    simp only [midRawResidualScale,mid1First,mid1Second,mid2First,mid2Second,mid3,midU,midD,midG,midM1,midM2,midC1,midC2,midKappa,midX]
    positivity
  change |configL1Norm f s _|≤2*C*E^3*(N:ℝ)^η*|midRawResidualScale a N|
  rw [abs_of_nonneg (show 0≤configL1Norm f s _ from integral_nonneg fun _=>abs_nonneg _),abs_of_nonneg hR]
  simp only [midPhysicalP,midPhysicalW,←sub_eq_add_neg]
  exact H1.trans ((mul_le_mul_of_nonneg_left H2 hC).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp (by norm_num)) hR) hC).trans_eq (by ring)))
end RieszChaos.ProofsB
