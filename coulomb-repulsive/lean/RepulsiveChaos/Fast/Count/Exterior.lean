module
public import RepulsiveChaos.Fast.Count.Swap
public import RepulsiveChaos.Fast.Count.Ranks
public import RepulsiveChaos.Fast.Count.Basic
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Fast.Impact.SpeedIntegral

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem retained_ne {n : ℕ} {a : StressPaths n} {H s rho : ℝ} {i j : Fin n}
    {e : ℝ × ℝ} (he : retainedExcursion a H s rho i j e) : i ≠ j := by
  intro hij
  subst j
  have h1 := he.1.2.2.2.1
  obtain ⟨t,ht,h2⟩ := he.1.2.2.2.2.2.2
  simp [scaledR,relR,relX] at h1 h2
  linarith

theorem activeFastDuration_diag {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i : Fin n) : activeFastDurationENN p a H s rho c τ i i=0 := by
  classical
  unfold activeFastDurationENN
  simp

theorem activeFastDuration_measurable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c : ℝ) (i j : Fin n) :
    Measurable (fun τ => activeFastDurationENN p a H s rho c τ i j) := by
  classical
  let S : Set (ℝ × ℝ) := {e | i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e}
  have hS : S.PairwiseDisjoint (fun e => Ioo e.1 e.2) := by
    intro e he e' he' hne
    exact deep_excursion_disjoint he.2.1.1 he'.2.1.1 hne
  have hcount := hS.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun _ he => nonempty_Ioo.mpr he.2.1.1.2.1)
  letI : Countable S := hcount.to_subtype
  let F (e : ℝ × ℝ) (τ : ℝ) : ℝ≥0∞ := (Ioo e.1 e.2).indicator (fun _ => ENNReal.ofReal (e.2-e.1)) τ
  have hF (e : S) : Measurable (F e) := measurable_const.indicator measurableSet_Ioo
  have heq : (fun τ => activeFastDurationENN p a H s rho c τ i j) = fun τ => ∑' e : S,F e τ := by
    funext t
    unfold activeFastDurationENN
    rw [tsum_subtype S (fun e : ℝ × ℝ => F e t)]
    apply tsum_congr
    intro e
    by_cases he : e ∈ S
    · have hh : i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e := he
      rw [indicator_of_mem he]
      simp [F,hh.1,hh.2.1,hh.2.2,Set.indicator]
    · rw [indicator_of_notMem he]
      exact if_neg (fun hh => he ⟨hh.1,hh.2.1,hh.2.2.1⟩)
  rw [heq]
  exact Measurable.tsum hF

noncomputable def fastExteriorDensity {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) : ℝ :=
  ‖a.f (τ/H) i‖/H^2

theorem fastExteriorDensity_nonneg {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    0 ≤ fastExteriorDensity a H τ i := by unfold fastExteriorDensity; positivity

theorem fastExteriorDensity_measurable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H : ℝ) (i : Fin n) : Measurable (fun τ => fastExteriorDensity a H τ i) := by
  unfold fastExteriorDensity
  exact ((ha.ext_meas i).comp (measurable_id.div_const H)).norm.div_const _

theorem activeFastDuration_as_integral {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (i j : Fin n) :
    activeFastDurationENN p a H s rho c τ i j =
      ∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ τ ∈ Ioo e.1 e.2 then
        ENNReal.ofReal (e.2-e.1) else 0 := by
  classical
  unfold activeFastDurationENN
  apply tsum_congr
  intro e
  by_cases h : retainedExcursion a H s rho i j e
  · simp [h,retained_ne h]
  · simp [h]

theorem fastExterior_lintegral_ge_integral (g : ℝ → ℝ) (μ : Measure ℝ) (hn : ∀ t, 0 ≤ g t) :
    ENNReal.ofReal (∫ t,g t ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (g t) ∂μ := by
  by_cases hi : Integrable g μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)).le
  · rw [integral_undef hi,ENNReal.ofReal_zero]
    exact zero_le

/-- P2.3: count exterior-heavy fast passages by the active-duration integral. -/
theorem bad_excursion_count_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c : ℝ) (hc : 0 < c) (i j : Fin n) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
        ¬ fastExteriorGood a H c i j e then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ τ in Icc 0 (H * s),
        activeFastDurationENN p a H s rho c τ i j *
          ENNReal.ofReal ((‖a.f (τ / H) i‖ + ‖a.f (τ / H) j‖) / H ^ 2) := by
  classical
  let g (τ : ℝ) := fastExteriorDensity a H τ i + fastExteriorDensity a H τ j
  have hgn (τ : ℝ) : 0 ≤ g τ := add_nonneg (fastExteriorDensity_nonneg a H τ i) (fastExteriorDensity_nonneg a H τ j)
  have hg : Measurable g := (fastExteriorDensity_measurable p a ha H i).add (fastExteriorDensity_measurable p a ha H j)
  have hgdef (t : ℝ) : g t = (‖a.f (t/H) i‖+‖a.f (t/H) j‖)/H^2 := by unfold g fastExteriorDensity; ring
  let sel (e : ℝ × ℝ) := fastPassage p a H c i j e ∧ ¬ fastExteriorGood a H c i j e
  let w (e : ℝ × ℝ) := e.2-e.1
  have hpoint (e : ℝ × ℝ) : (if retainedExcursion a H s rho i j e ∧ sel e then (1:ℝ≥0∞) else 0) ≤
      ENNReal.ofReal c⁻¹ * (if retainedExcursion a H s rho i j e ∧ sel e then
        ENNReal.ofReal (w e)*(∫⁻ t in Icc e.1 e.2, ENNReal.ofReal (g t)) else 0) := by
    by_cases he : retainedExcursion a H s rho i j e ∧ sel e
    · rw [if_pos he,if_pos he]
      have hw : 0 ≤ w e := sub_nonneg.mpr he.1.1.2.1.le
      have hbad := lt_of_not_ge he.2.2
      change c < w e*(∫ t in Icc e.1 e.2,(‖a.f (t/H) i‖+‖a.f (t/H) j‖)/H^2) at hbad
      simp_rw [← hgdef] at hbad
      have hi := fastExterior_lintegral_ge_integral g (volume.restrict (Icc e.1 e.2)) hgn
      calc
        1 = ENNReal.ofReal (c⁻¹*c) := by rw [inv_mul_cancel₀ hc.ne',ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (c⁻¹*(w e*(∫ t in Icc e.1 e.2,g t))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbad.le (inv_nonneg.mpr hc.le))
        _ ≤ _ := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),ENNReal.ofReal_mul hw]
          gcongr
    · simp [he]
  simp_rw [← hgdef]
  change (∑' e,if retainedExcursion a H s rho i j e ∧ sel e then (1:ℝ≥0∞) else 0) ≤
      ENNReal.ofReal c⁻¹*∫⁻ τ in Icc 0 (H*s),activeFastDurationENN p a H s rho c τ i j*ENNReal.ofReal (g τ)
  refine (ENNReal.tsum_le_tsum hpoint).trans ?_
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  have hswap := retained_tsum_swap a H s rho i j sel w g hg
  have hmono : (∫⁻ t in Icc 0 (H*s), (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ sel e ∧ t ∈ Ioo e.1 e.2 then ENNReal.ofReal (w e) else 0)*ENNReal.ofReal (g t)) ≤
    ∫⁻ t in Icc 0 (H*s),activeFastDurationENN p a H s rho c t i j*ENNReal.ofReal (g t) := by
    apply lintegral_mono
    intro t
    change (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ sel e ∧ t ∈ Ioo e.1 e.2 then ENNReal.ofReal (w e) else 0)*ENNReal.ofReal (g t) ≤ activeFastDurationENN p a H s rho c t i j * ENNReal.ofReal (g t)
    apply mul_le_mul_left
    rw [activeFastDuration_as_integral]
    apply ENNReal.tsum_le_tsum
    intro e
    split
    · rename_i he
      rw [if_pos ⟨he.1,he.2.1.1,he.2.2⟩]
    · exact zero_le
  refine le_trans ?_ (hswap.le.trans ?_)
  · apply le_of_eq
    apply tsum_congr
    intro e
    by_cases h : retainedExcursion a H s rho i j e ∧ sel e <;> simp [h]
  · refine le_trans ?_ hmono
    apply le_of_eq
    apply lintegral_congr
    intro t
    congr 1
    apply tsum_congr
    intro e
    by_cases hh : retainedExcursion a H s rho i j e ∧ sel e ∧ t ∈ Ioo e.1 e.2 <;> simp [hh]

theorem fastExterior_row_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
      ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n,
        ENNReal.ofReal (ell p H)*(∑ j,activeFastDurationENN p a H s rho c τ i j) ≤
          ENNReal.ofReal (C*Real.sqrt (ell p H*p.k)) := by
  obtain ⟨C,hC,h⟩ := fast_ranks_core
  refine ⟨C,hC,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1 τ ht i
  have hell : 0 ≤ ell p H := by unfold ell; have hlam := ha.valid.2.2.2.2.2.2.2.1; positivity
  have hsum : (∑ j,activeFastDurationENN p a H s rho c τ i j) =
      ENNReal.ofReal (∑ j,activeFastDuration p a H s rho c τ i j) := by
    unfold activeFastDuration
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    apply Finset.sum_congr rfl
    intro j _
    exact (ENNReal.ofReal_toReal (active_duration_finite_checked p a H s rho c τ i j).ne).symm
  rw [hsum,← ENNReal.ofReal_mul hell]
  exact ENNReal.ofReal_le_ofReal (h p a ha H s rho c hH hs hrho hc hc1 τ ht i).2

theorem active_exterior_pair_integral_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho c, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → 0 < c → c ≤ 1 →
        ENNReal.ofReal (ell p H) * (∑ i, ∑ j ∈ Finset.Ioi i, ∫⁻ τ in Icc 0 (H*s),
          activeFastDurationENN p a H s rho c τ i j *
            ENNReal.ofReal ((‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2)) ≤
        ENNReal.ofReal (C*Real.sqrt (ell p H*p.k)*budgetE a s/H) := by
  obtain ⟨C,hC,hrow⟩ := fastExterior_row_estimate
  refine ⟨2*C,by positivity,?_⟩
  intro n p a ha H s rho c hH hs hrho hc hc1
  classical
  have hHp := StressChord.speedScale_pos hH
  let V (i : Fin n) (τ : ℝ) := ENNReal.ofReal (fastExteriorDensity a H τ i)
  let D (i j : Fin n) (τ : ℝ) := activeFastDurationENN p a H s rho c τ i j
  have hV (i : Fin n) : Measurable (V i) := ENNReal.measurable_ofReal.comp (fastExteriorDensity_measurable p a ha H i)
  have hD (i j : Fin n) : Measurable (D i j) := activeFastDuration_measurable p a H s rho c i j
  have hg (i j : Fin n) (t : ℝ) : ENNReal.ofReal ((‖a.f (t/H) i‖+‖a.f (t/H) j‖)/H^2) = V i t+V j t := by
    have he : (‖a.f (t/H) i‖+‖a.f (t/H) j‖)/H^2 = fastExteriorDensity a H t i + fastExteriorDensity a H t j := by unfold fastExteriorDensity; ring
    rw [he,ENNReal.ofReal_add (fastExteriorDensity_nonneg a H t i) (fastExteriorDensity_nonneg a H t j)]
  simp_rw [hg]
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
  have hVi (i : Fin n) : IntegrableOn (fun τ => fastExteriorDensity a H τ i) (Icc 0 (H*s)) :=
    (fast_exterior_norm_integrable p a ha hHp hs i).div_const _
  have hVI : IntegrableOn (fun τ => ∑ i,fastExteriorDensity a H τ i) (Icc 0 (H*s)) :=
    integrable_finsetSum _ (fun i _ => hVi i)
  have hsum : (fun τ => ∑ i,V i τ) = fun τ => ENNReal.ofReal (∑ i,fastExteriorDensity a H τ i) := by
    funext t
    exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => fastExteriorDensity_nonneg a H t i)).symm
  rw [hsum,← ofReal_integral_eq_lintegral_ofReal hVI (Filter.Eventually.of_forall fun t => Finset.sum_nonneg fun i _ => fastExteriorDensity_nonneg a H t i)]
  have he : (∫ τ in Icc 0 (H*s),∑ i,fastExteriorDensity a H τ i) = budgetE a s/H := by
    unfold fastExteriorDensity budgetE
    simp_rw [div_eq_mul_inv,← Finset.sum_mul,integral_mul_const]
    rw [show (fun τ => ∑ i, ‖a.f (τ * H⁻¹) i‖) = (fun τ => ∑ i, ‖a.f (τ/H) i‖) by simp [div_eq_mul_inv],
      integral_scale_div (fun t => ∑ i,‖a.f t i‖) hHp hs.1]
    field_simp
  rw [he]
  have hE0 : 0 ≤ budgetE a s/H := div_nonneg (integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)) hHp.le
  unfold B
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- P2: frozen exterior discard statement, ready for attachment. -/
theorem fast_exterior_discard_checked (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests
      (fun i j e => fastPassage p a H c i j e ∧ ¬fastExteriorGood a H c i j e) ≤
      ENNReal.ofReal (C*Real.sqrt (ell p H*p.k)*budgetE a s/H) := by
  obtain ⟨C₀,hC₀,hcost⟩ := FastProofs.excursion_cost_le
  obtain ⟨C₁,hC₁,hbudget⟩ := active_exterior_pair_integral_bound
  refine ⟨C₀*c⁻¹*C₁,by positivity,?_⟩
  intro n d p a ha P H s rho hH hs hrho tests htests
  have hC₀' : 0 ≤ C₀ := by linarith
  have hHp := StressChord.speedScale_pos hH
  let U (i j : Fin n) (e : ℝ × ℝ) := retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ ¬fastExteriorGood a H c i j e
  let G (i j : Fin n) := ∫⁻ τ in Icc 0 (H*s),activeFastDurationENN p a H s rho c τ i j*
    ENNReal.ofReal ((‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2)
  have hp (i j : Fin n) (hij : i ≠ j) :
    (∑' e : ℝ × ℝ, if U i j e then ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H tests i j e) else 0) ≤
      (ENNReal.ofReal C₀*ENNReal.ofReal c⁻¹)*G i j := by
    calc
      _ ≤ ∑' e : ℝ × ℝ,if U i j e then ENNReal.ofReal C₀ else 0 := by
        apply ENNReal.tsum_le_tsum
        intro e
        split
        · exact ENNReal.ofReal_le_ofReal (hcost p a ha P H s rho hH tests htests i j e hij)
        · exact zero_le
      _ = ENNReal.ofReal C₀*(∑' e : ℝ × ℝ,if U i j e then 1 else 0) := by
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro e
        split <;> simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_right (bad_excursion_count_le p a ha H s rho c hc i j) _
  unfold levelBudget
  calc
    _ ≤ ENNReal.ofReal (ell p H)*∑ i,∑ j ∈ Finset.Ioi i,(ENNReal.ofReal C₀*ENNReal.ofReal c⁻¹)*G i j := by
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j hj
      refine le_trans ?_ (hp i j (ne_of_lt (Finset.mem_Ioi.mp hj)))
      apply le_of_eq
      apply tsum_congr
      intro e
      by_cases hh : U i j e <;> simp [U] at hh ⊢ <;> simp [hh]
    _ = (ENNReal.ofReal C₀*ENNReal.ofReal c⁻¹)*(ENNReal.ofReal (ell p H)* ∑ i,∑ j ∈ Finset.Ioi i,G i j) := by
      simp_rw [← Finset.mul_sum]
      ac_rfl
    _ ≤ (ENNReal.ofReal C₀*ENNReal.ofReal c⁻¹)*ENNReal.ofReal (C₁*Real.sqrt (ell p H*p.k)*budgetE a s/H) :=
      mul_le_mul_right (hbudget p a ha H s rho c hH hs hrho hc hc' ) _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hC₀',← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end RepulsiveChaos
