module
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section5.Proofs.LightFarTruncation

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- The fast terminal tail is superpolynomial: the chosen exponent
ten suffices both for the shell centring and the near clipping
bias. This is a deterministic bound under the reference law. -/
theorem light_fast_mass (T pad Cf cf : ℝ) (hCf : 0<Cf) (hcf : 0<cf) :
    ∃ K : ℝ,0≤K ∧ ∃ N₀ : ℕ,∀ f : ℝ→Phase→ℝ,ChaosData T pad Cf cf f→
      ∀ N≥N₀,2≤N→∀ b∈Icc 0 T,
        (RepulsiveChaos.markLaw f b).real {z : Phase|logScale N^2<‖z.2‖}≤K*(N:ℝ)^(-10:ℝ) := by
  let K := Cf*((∫ x : Pos,Real.exp (-cf*‖x‖))*∫ v : Pos,Real.exp (-(cf/2)*‖v‖))
  have hK : 0≤K := by unfold K; exact mul_nonneg hCf.le (mul_nonneg
    (integral_nonneg fun _=>Real.exp_nonneg _) (integral_nonneg fun _=>Real.exp_nonneg _))
  obtain ⟨N₀,hN₀⟩ := exists_nat_ge (Real.exp (max 1 (40/cf)))
  refine ⟨K,hK,N₀,?_⟩
  intro f hf N hN h2 b hb
  let μ := RepulsiveChaos.markLaw f b
  haveI : IsProbabilityMeasure μ := (RepulsiveChaos.markLaw_facts hf.toRepulsive b (RepulsiveChaos.stop_padded hf.toRepulsive hb)).1
  have hNR : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let L := logScale N
  have hL : max 1 (40/cf)≤L := by
    have hn : (N₀:ℝ)≤N := by exact_mod_cast hN
    unfold L logScale RepulsiveChaos.logScale
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (hN₀.trans (hn.trans (by linarith)))
  have hL1 := (le_max_left _ _).trans hL
  have hcL : 40≤cf*L := by
    have he := (div_le_iff₀ hcf).mp ((le_max_right _ _).trans hL)
    linarith
  have hcL2 : 10*L≤cf/4*L^2 := by nlinarith [mul_nonneg (show 0≤cf*L-40 by linarith) (show 0≤L by linarith)]
  let S := {z : Phase|L^2<‖z.2‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_snd.norm.measurable
  let w := fun z : Phase=>Real.exp (cf/4*(if L^2<‖z.2‖ then ‖z.2‖ else 0))
  have hm := RepulsiveChaos.StepRest.speed_tail_moment hf.toRepulsive b hb (L^2)
  have hwi : Integrable w μ := hm.1
  have hw : (∫ z,w z ∂μ)≤1+K*Real.exp (-(cf/4)*L^2) := hm.2
  have hpoint (z : Phase) : 1+S.indicator (fun _=> (1:ℝ)) z≤w z := by
    by_cases hz : z∈S
    · have hz' : L^2<‖z.2‖ := hz
      rw [indicator_of_mem hz]
      unfold w
      rw [if_pos hz']
      have h := Real.add_one_le_exp (cf/4*‖z.2‖)
      have he := mul_le_mul_of_nonneg_left hz'.le (show 0≤cf/4 by positivity)
      linarith only [h,he,hcL2,hL1]
    · simp [w,indicator_of_notMem hz,show ¬L^2<‖z.2‖ from hz]
  have hI : Integrable (S.indicator (fun _=> (1:ℝ))) μ := (integrable_const _).indicator hS
  have hbound := integral_mono ((integrable_const (1:ℝ)).add hI) hwi hpoint
  change (∫ z,1+S.indicator (fun _=> (1:ℝ)) z ∂μ)≤∫ z,w z ∂μ at hbound
  rw [integral_add (integrable_const _) hI,integral_const,integral_indicator hS,setIntegral_const] at hbound
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,mul_one] at hbound
  have hmass : μ.real S≤K*Real.exp (-(cf/4)*L^2) := by unfold Measure.real; linarith
  have hExp : Real.exp (-(cf/4)*L^2)≤(N:ℝ)^(-10:ℝ) := by
    calc
      _ ≤ Real.exp (-(10*L)) := Real.exp_le_exp.mpr (by linarith)
      _ = ((2*(N:ℝ))^10)⁻¹ := by
        unfold L logScale RepulsiveChaos.logScale
        rw [Real.exp_neg,show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,Real.exp_log (by positivity)]
      _ ≤ ((N:ℝ)^10)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hNR.le (by linarith) 10)
      _ = _ := by rw [Real.rpow_neg hNR.le]; norm_num
  exact hmass.trans (mul_le_mul_of_nonneg_left hExp hK)

/-- Every bounded kernel's fast-source integral is charged by the
mass of the fast tail, independently of the receiving mark. -/
theorem light_fast_integral_cap {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) (hS : MeasurableSet S)
    (A : Ω→V) (b : ℝ) (hb : 0≤b) (hcap : ∀ z,‖A z‖≤b) :
    (∫ z,S.indicator (fun z=>‖A z‖) z ∂μ)≤μ.real S*b ∧
      ‖∫ z,S.indicator A z ∂μ‖≤μ.real S*b := by
  have hpt (z : Ω) : S.indicator (fun z=>‖A z‖) z≤S.indicator (fun _=>b) z := by
    by_cases hz : z∈S <;> simp [hz,hcap]
  have hnon (z : Ω) : 0≤S.indicator (fun z=>‖A z‖) z := by
    by_cases hz : z∈S <;> simp [hz]
  have h := integral_mono_of_nonneg (ae_of_all _ hnon) ((integrable_const (μ:=μ) b).indicator hS) (ae_of_all _ hpt)
  have hR : (∫ z,S.indicator (fun _=>b) z ∂μ)=μ.real S*b := by
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul]
  rw [hR] at h
  refine ⟨h,(norm_integral_le_integral_norm (S.indicator A)).trans ?_⟩
  have heq : (fun z=>‖S.indicator A z‖)=S.indicator (fun z=>‖A z‖) := by
    funext z
    by_cases hz : z∈S <;> simp [hz]
  rw [heq]
  exact h

end ChaosF.Proofs
