module
public import RepulsiveChaos.Step.Rest.ComponentEnumeration
public import RepulsiveChaos.Step.Rest.ShapeEvent
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- A crude polynomial velocity *increment*, not a bound on absolute initial
velocities. Sufficient to handle the exceptional times of the shape test. -/
theorem speed_increment_cap {N : ℕ} (hN : 1 ≤ N) (δ σ : ℝ) (hδ : 0<δ) (hσ : 0<σ) (hσ' : σ<1)
    (Z : Config N) (hZ : Z ∈ goodInitial δ σ) (a t : ℝ) (hat : a≤t) (i : Fin N) :
    ‖(particleFlow δ σ t Z i).2‖ ≤ ‖(particleFlow δ σ a Z i).2‖ + (N:ℝ)^2*(t-a) := by
  let V := fun t => (particleFlow δ σ t Z i).2
  have hder (v : ℝ) : HasDerivAt V (force δ σ (particleFlow δ σ v Z) i) v :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (flow_hasDerivAt hZ v i)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f:=V) (C:=(N:ℝ)^2)
      (fun v _ => (hder v).differentiableAt)
      (fun v _ => by rw [(hder v).deriv]; exact stop_force_cap hN hδ hσ hσ' _ _)
      (convex_Icc a t) (left_mem_Icc.mpr hat) (right_mem_Icc.mpr hat)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hat)] at hmv
  have htri : ‖V t‖ ≤ ‖V a‖ + ‖V t-V a‖ := by
    calc ‖V t‖ = ‖V a+(V t-V a)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  exact htri.trans (add_le_add_right hmv _)

theorem exceptional_integral_bound (a b : ℝ) (hab : a≤b) (J : ℝ → ℝ) (hJ : Continuous J)
    (A : Set ℝ) (hA : MeasurableSet A) (M P e : ℝ) (hP : 0≤P) (he : 0≤e)
    (hvol : volume (Icc a b ∩ A) ≤ ENNReal.ofReal e)
    (hgood : ∀ t ∈ Icc a b, t ∉ A → J t≤M)
    (hall : ∀ t ∈ Icc a b, J t≤M+P) :
    (∫ t in a..b,J t) ≤ M*(b-a)+P*e := by
  have hI : IntegrableOn J (Icc a b) volume := hJ.continuousOn.integrableOn_compact isCompact_Icc
  have hE : IntegrableOn (A.indicator (fun _ : ℝ => P)) (Icc a b) volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by simp)).indicator hA
  have hM : IntegrableOn (fun _ : ℝ => M) (Icc a b) volume :=
    integrableOn_const (by rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top) (by simp)
  have hpoint (t : ℝ) (ht : t∈Icc a b) : J t≤M+A.indicator (fun _ => P) t := by
    by_cases h : t∈A
    · simpa [h] using hall t ht
    · simpa [h] using hgood t ht h
  have hi : (∫ t in Icc a b,J t) ≤ ∫ t in Icc a b,M+A.indicator (fun _ => P) t :=
    setIntegral_mono_on hI (hM.add hE) isClosed_Icc.measurableSet hpoint
  rw [integral_add hM hE, setIntegral_const,Measure.real_def,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul] at hi
  rw [integral_indicator hA,Measure.restrict_restrict hA,inter_comm A (Icc a b),
      setIntegral_const,Measure.real_def,smul_eq_mul] at hi
  have hm : (volume (Icc a b ∩ A)).toReal≤e := by
    simpa [ENNReal.toReal_ofReal he] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  calc
    _ ≤ (b-a)*M + (volume (Icc a b ∩ A)).toReal*P := hi
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hm hP]

/-- The simple absorbing algebra, with the tuning chosen before the
confidence parameter. Constants are intentionally generous. -/
theorem large_component_absorb (C n k mL M : ℝ) (hC : 0<C)
    (hn : 0≤n) (hk : 0≤k) (hm : 0≤mL) (hM : 1≤M)
    (hcard : k ≤ n/1000+C*(mL+M))
    (hcover : n ≤ 125*(k + (C*(n+mL+M)+1)/(2000*(C+1))))
    (hlarge : 2000*(C+1)*mL≤n+k) :
    k≤2000*(C+1)*M := by
  have hdiv : (C*(n+mL+M)+1)/(2000*(C+1)) ≤ (n+mL+M)/2000 := by
    apply (div_le_iff₀ (by positivity : 0<2000*(C+1))).mpr
    nlinarith
  have hcov := hcover.trans (by linarith : 125*(k+(C*(n+mL+M)+1)/(2000*(C+1))) ≤ 125*(k+(n+mL+M)/2000))
  have hn' : n ≤ 160*(C+1)*(mL+M) := by nlinarith
  have hnk : n+k ≤ 200*(C+1)*(mL+M) := by nlinarith [mul_nonneg hC.le (add_nonneg hm (show 0≤M by linarith))]
  have hkk : n+k ≤ 400*(C+1)*M := by nlinarith
  nlinarith

end RepulsiveChaos.StepRest
