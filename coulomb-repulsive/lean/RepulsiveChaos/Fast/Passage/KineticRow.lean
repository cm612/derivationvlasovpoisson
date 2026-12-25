module
public import RepulsiveChaos.Fast.Passage.Kinetic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- General active row budget against nonnegative measurable one-label densities. -/
theorem active_pair_density_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ g : Fin n → ℝ → ℝ, (∀ i,Measurable (g i)) → (∀ i t,0 ≤ g i t) →
        ENNReal.ofReal (ell p H) * (∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ τ in Icc 0 (H*s),
          activeFastDurationENN p a H s rho c τ i j *
            ENNReal.ofReal (g i τ+g j τ)) ≤
        ENNReal.ofReal (C*Real.sqrt (ell p H*p.k))*(∫⁻ τ in Icc 0 (H*s),∑ i,ENNReal.ofReal (g i τ)) := by
  obtain ⟨C,hC,hrow⟩ := fastExterior_row_estimate
  refine ⟨2*C,by positivity,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1 g hg hgn
  classical
  let V (i : Fin n) (τ : ℝ) := ENNReal.ofReal (g i τ)
  let D (i j : Fin n) (τ : ℝ) := activeFastDurationENN p a H s rho c τ i j
  have hV (i : Fin n) : Measurable (V i) := ENNReal.measurable_ofReal.comp (hg i)
  have hD (i j : Fin n) : Measurable (D i j) := activeFastDuration_measurable p a H s rho c i j
  have hge (i j : Fin n) (t : ℝ) : ENNReal.ofReal (g i t+g j t) = V i t+V j t :=
    ENNReal.ofReal_add (hgn i t) (hgn j t)
  simp_rw [hge]
  change ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ τ in Icc 0 (H*s),D i j τ*(V i τ+V j τ)) ≤ _
  have hinner (i : Fin n) : (∑ j ∈ Finset.Ioi i,∫⁻ τ in Icc 0 (H*s),D i j τ*(V i τ+V j τ)) =
      ∫⁻ τ in Icc 0 (H*s),∑ j ∈ Finset.Ioi i,D i j τ*(V i τ+V j τ) :=
    (lintegral_finsetSum _ (fun j _ => (hD i j).mul ((hV i).add (hV j)))).symm
  simp_rw [hinner]
  have hmeas (i : Fin n) : Measurable (fun t => ∑ j ∈ Finset.Ioi i,D i j t*(V i t+V j t)) :=
    Finset.measurable_sum _ (fun j _ => (hD i j).mul ((hV i).add (hV j)))
  rw [← lintegral_finsetSum Finset.univ (fun i _ => hmeas i),
    ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ (fun i _ => hmeas i))]
  let B := ENNReal.ofReal (C*Real.sqrt (ell p H*p.k))
  have hpoint (τ : ℝ) (ht : τ ∈ Icc 0 (H*s)) :
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,D i j τ*(V i τ+V j τ)) ≤ 2*B*(∑ i,V i τ) := by
    calc
      _ ≤ ENNReal.ofReal (ell p H)*(∑ i,∑ j,D i j τ*(V i τ+V j τ)) := by
        apply mul_le_mul_right
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)
      _ = 2* (∑ i, (ENNReal.ofReal (ell p H)*(∑ j,D i j τ))*V i τ) := by
        simp_rw [mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
        have hsym : (∑ i, ∑ j,D i j τ*V j τ) = ∑ i, (∑ j,D i j τ)*V i τ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          rw [show D j i τ=D i j τ from active_duration_symm p a H s rho c τ j i]
        rw [hsym,← two_mul, mul_left_comm (a:=ENNReal.ofReal (ell p H)),Finset.mul_sum]
        simp_rw [mul_assoc]
      _ ≤ 2*(∑ i,B*V i τ) := mul_le_mul_right (Finset.sum_le_sum fun i _ => mul_le_mul_left (hrow p a ha H s rho c hH hs hrho hc hc1 τ ht i) _) _
      _ = _ := by rw [← Finset.mul_sum,mul_assoc]
  refine (lintegral_mono_ae (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ ht using hpoint τ ht)).trans_eq ?_
  have hVsum : Measurable (fun τ => ∑ i,V i τ) := Finset.measurable_sum _ (fun i _ => hV i)
  rw [lintegral_const_mul _ hVsum]
  unfold B
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring


theorem kinetic_pair_tsum_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s rho c : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (tests : FrameTests d) (htests : ∀ b ∈ tests.frames, ConvexLip (tests.test b)) (i j : Fin n) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
      ENNReal.ofReal ((e.2-e.1)*∫ τ in Icc e.1 e.2, kineticRow p a P H τ tests i+kineticRow p a P H τ tests j) else 0) ≤
    ∫⁻ τ in Icc 0 (H*s), activeFastDurationENN p a H s rho c τ i j*
      ENNReal.ofReal (kineticRow p a P H (pressureClamp H s τ) tests i+kineticRow p a P H (pressureClamp H s τ) tests j) := by
  have hHs : 0 ≤ H*s := mul_nonneg (StressChord.speedScale_pos hH).le hs.1
  let g (t : ℝ) := kineticRow p a P H (pressureClamp H s t) tests i+kineticRow p a P H (pressureClamp H s t) tests j
  have hgc (l : Fin n) := (kineticRow_cont p a ha P H s hH hs tests htests l).comp_continuous
    (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hg : Measurable g := ((hgc i).add (hgc j)).measurable
  have hgn (t : ℝ) : 0 ≤ g t := add_nonneg (kineticRow_nn p a P H _ tests htests i) (kineticRow_nn p a P H _ tests htests j)
  have hswap := retained_tsum_swap a H s rho i j (fastPassage p a H c i j) (fun e => e.2-e.1) g hg
  simp_rw [activeFastDuration_as_integral]
  rw [← hswap]
  apply ENNReal.tsum_le_tsum
  intro e
  by_cases he : retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e
  · rw [if_pos he,if_pos he]
    have hEq : (∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j) = ∫ τ in Icc e.1 e.2,g τ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro τ hτ
      unfold g
      rw [pressureClamp_eq (retained_time_mem he.1 hτ)]
    rw [hEq,ENNReal.ofReal_mul (sub_nonneg.mpr he.1.1.2.1.le)]
    exact mul_le_mul_right (fastExterior_lintegral_ge_integral g _ hgn) _
  · simp [he]

/-- P7.10: kinetic budget over all retained fast excursions; no horizon bound. -/
theorem affine_kinetic_budget (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma)
    (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) (H s rho c : ℝ),
    (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
    stressJ p a s < ⊤ → ∀ tests : FrameTests d, (∀ b ∈ tests.frames, ConvexLip (tests.test b)) →
    (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      ENNReal.ofReal (ell p H)*∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        (if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
          ENNReal.ofReal ((e.2-e.1)*∫ τ in Icc e.1 e.2, ∑ b ∈ tests.frames,
            (frameChi a H τ b i*metricKinetic p a P H τ b (tests.test b) i+
              frameChi a H τ b j*metricKinetic p a P H τ b (tests.test b) j)) else 0) ≤
        ENNReal.ofReal (C*(logScale p.N)^A*(Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+p.lam*(stressJReal p a s)^2)) := by
  obtain ⟨C₁,hC₁,hrow⟩ := active_pair_density_bound
  obtain ⟨C₂,hC₂,N₀,hint⟩ := kineticRow_integral_bound D hD
  refine ⟨C₁*C₂,1,by positivity,by norm_num,N₀,?_⟩
  intro n d p a hp hN ha P H s rho c hd hH hs hrho hc hc1 hJ tests htests hb
  have hHs : 0 ≤ H*s := mul_nonneg (StressChord.speedScale_pos hH).le hs.1
  let g (i : Fin n) (τ : ℝ) := kineticRow p a P H (pressureClamp H s τ) tests i
  have hgc (i : Fin n) : Continuous (g i) := (kineticRow_cont p a ha P H s hH hs tests htests i).comp_continuous
    (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hgn (i : Fin n) (τ : ℝ) : 0 ≤ g i τ := kineticRow_nn p a P H _ tests htests i
  have he (τ : ℝ) (i j : Fin n) : (∑ b ∈ tests.frames,
        (frameChi a H τ b i*metricKinetic p a P H τ b (tests.test b) i+
         frameChi a H τ b j*metricKinetic p a P H τ b (tests.test b) j)) =
        kineticRow p a P H τ tests i+kineticRow p a P H τ tests j := by
    unfold kineticRow
    rw [Finset.sum_add_distrib]
  simp_rw [he]
  refine le_trans (b := ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i, ∫⁻ τ in Icc 0 (H*s),activeFastDurationENN p a H s rho c τ i j*ENNReal.ofReal (g i τ+g j τ))) ?_ ?_
  · apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact kinetic_pair_tsum_le p a ha P H s rho c hH hs tests htests i j
  · refine (hrow p a ha H s rho c hH hs hrho hc hc1 g (fun i => (hgc i).measurable) hgn).trans ?_
    have hI : IntegrableOn (fun τ => ∑ i,g i τ) (Icc 0 (H*s)) := integrable_finsetSum _ (fun i _ => (hgc i).integrableOn_Icc)
    have hEq : (∫ τ in Icc 0 (H*s),∑ i,g i τ) = ∫ τ in Icc 0 (H*s),∑ i,kineticRow p a P H τ tests i := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro τ ht
      simp [g,pressureClamp_eq ht]
    simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hgn i _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall (fun τ => Finset.sum_nonneg fun i _ => hgn i τ)),hEq,
      ← ENNReal.ofReal_mul (by positivity),Real.rpow_one]
    apply ENNReal.ofReal_le_ofReal
    have hJ' : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
    have hL : 0 ≤ logScale p.N := (pressure_logScale_one_le p ha.valid).trans' zero_le_one
    have hlam := ha.valid.2.2.2.2.2.2.2.1.le
    have hsq : Real.sqrt (ell p H*p.k) ≤ Real.sqrt p.lam*Real.sqrt (stressJReal p a s) := by
      rw [← Real.sqrt_mul hlam]
      exact Real.sqrt_le_sqrt (mul_le_mul (ell_le_lam p ha.valid H hH.choose_spec.2.1) (stressJReal_ge_k p a s hJ) (by positivity) hlam)
    calc
      _ ≤ C₁*(Real.sqrt p.lam*Real.sqrt (stressJReal p a s))*(C₂*logScale p.N*stressJReal p a s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hC₁.le) (hint p a hp.1 hN ha P H s hd hH hs hJ tests htests)
          (setIntegral_nonneg measurableSet_Icc fun τ _ => Finset.sum_nonneg fun i _ => kineticRow_nn p a P H τ tests htests i) (by positivity)
      _ = C₁*C₂*logScale p.N*(Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)) := by
        simp_rw [Real.sqrt_eq_rpow]
        rw [show (3/2:ℝ)=1/2+1 by norm_num,Real.rpow_add' hJ' (by norm_num : (1/2:ℝ)+1 ≠ 0),Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end RepulsiveChaos
