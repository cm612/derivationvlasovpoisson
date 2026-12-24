module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import RepulsiveChaos.Final.Proofs.Marginals

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory InformationTheory Set Filter Topology Classical
open scoped ENNReal

/-- Exactly the output of the two-test stop removal theorem. -/
def LikelihoodStopInput (δ σ T pad Cdata cdata : ℝ) : Prop :=
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        MeasurableSet (likelihoodBad (N := N) δ σ T C f) ∧
        productLaw f 0 N (likelihoodBad δ σ T C f) ≤
          ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N))

theorem core_inv_sq_le (δ : ℝ) (hδ : 0 ≤ δ) {N : ℕ} (hN : 1 ≤ N) :
    (coreRadius δ N)⁻¹^2 ≤ (N:ℝ)^2 := by
  have hN0 : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have he : ((coreRadius δ N)^2)⁻¹ = (N:ℝ)^(-((-2/3+δ)*2):ℝ) := by
    unfold coreRadius
    rw [Real.rpow_neg hN0 ((-2/3+δ)*2),Real.rpow_mul hN0 (-2/3+δ) 2,
      Real.rpow_two]
  rw [inv_pow,he,← Real.rpow_natCast (N:ℝ) 2]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

theorem likelihood_poly_tail_absorbs (δ : ℝ) (hδ' : δ ≤ 1/100) (K : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N:ℝ)^K*Real.exp (-c*likelihoodScale δ N) ≤ 1 := by
  let e : ℝ := 1/6-δ/8
  have he : 0 < e := by unfold e; linarith
  have h1 : Tendsto (fun N : ℕ => (N:ℝ)^e) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun x : ℝ => x^((K:ℝ)/e)*Real.exp (-c*x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((K:ℝ)/e) c hc
  have hl : Tendsto (fun N : ℕ => (N:ℝ)^K*Real.exp (-c*likelihoodScale δ N)) atTop (𝓝 0) := by
    refine (h2.comp h1).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hN' : 0 ≤ (N:ℝ) := by positivity
    simp only [Function.comp_def,likelihoodScale]
    change ((N:ℝ)^e)^((K:ℝ)/e)*_ = _
    rw [← Real.rpow_mul hN',show e*((K:ℝ)/e)=(K:ℝ) by field_simp,Real.rpow_natCast]
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (hl.eventually_lt_const (show (0:ℝ)<1 by norm_num))
  exact ⟨N₀,fun N hN => (hN₀ N hN).le⟩

theorem expected_likelihood_bound_of_stop (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hStopInput : LikelihoodStopInput δ σ T pad Cdata cdata) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N ≤ C*likelihoodScale δ N := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨C1,c1,hC1,hc1,N1,hstop⟩ := hStopInput
  obtain ⟨B,hB,hcap⟩ := likelihood_identity δ σ T pad Cdata cdata hδ hδ' hσ hσ1
  obtain ⟨N2,hN2⟩ := likelihood_poly_tail_absorbs δ hδ' 3 c1 hc1
  let C := C1+B*max 0 T*C1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,max N1 N2,?_⟩
  intro f hf N hN hN2' t ht
  have hN1' : 1 ≤ N := by omega
  let p := likelihoodScale δ N
  have hp1 : 1 ≤ p := Real.one_le_rpow (by exact_mod_cast hN1') (by linarith)
  have hp0 : 0 ≤ p := by linarith
  let μ := productLaw f 0 N
  let D := likelihoodBad (N:=N) δ σ T C1 f
  let M := B*max 0 T*(N:ℝ)^3
  have hM : 0 ≤ M := by unfold M; positivity
  haveI : IsProbabilityMeasure μ := productLaw_probability hf ⟨le_rfl,hf.T_pos.le⟩ N
  obtain ⟨hDm,hDb⟩ := hstop f hf N (by omega) hN2'
  have hLcap (Z : Config N) : |likelihood δ σ f t Z| ≤ M := by
    have hh := (hcap f hf N hN1').2.2.2 Z t ht
    have hpow := core_inv_sq_le δ hδ.le hN1'
    calc
      _ ≤ B*(N:ℝ)*(N:ℝ)^2*t :=
        hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) ht.1)
      _ ≤ M := by
        unfold M
        have h := mul_le_mul_of_nonneg_left (ht.2.trans (le_max_right 0 T))
          (show 0 ≤ B*(N:ℝ)*(N:ℝ)^2 by positivity)
        nlinarith only [h]
  have hpoint (Z : Config N) : likelihood δ σ f t Z ≤ C1*p+D.indicator (fun _ => M) Z := by
    by_cases hz : Z ∈ D
    · rw [Set.indicator_of_mem hz]
      exact (le_abs_self _).trans ((hLcap Z).trans (le_add_of_nonneg_left (by positivity)))
    · rw [Set.indicator_of_notMem hz,add_zero]
      exact (le_abs_self _).trans (le_of_not_gt (fun hh => hz ⟨t,ht,hh⟩))
  have hI := likelihood_integrable δ σ T pad Cdata cdata hδ hδ' hσ hσ1 hf hN1' t ht
  have hI' : Integrable (fun Z => C1*p+D.indicator (fun _ => M) Z) μ :=
    (integrable_const _).add ((integrable_const _).indicator hDm)
  have hdb : μ.real D ≤ C1*Real.exp (-c1*p) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDb
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  have hTail : (N:ℝ)^3*Real.exp (-c1*p) ≤ 1 := hN2 N (by omega)
  have hMass : M*μ.real D ≤ B*max 0 T*C1 := by
    have hh := mul_le_mul_of_nonneg_left hdb hM
    have h := mul_le_mul_of_nonneg_left hTail (show 0 ≤ B*max 0 T*C1 by positivity)
    unfold M at hh ⊢
    nlinarith only [hh,h]
  calc
    _ ≤ ∫ Z, C1*p+D.indicator (fun _ => M) Z ∂μ := integral_mono hI hI' hpoint
    _ = C1*p+M*μ.real D := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hDm),
        integral_const,integral_indicator_const _ hDm,smul_eq_mul,smul_eq_mul]
      simp [measureReal_def,mul_comm,D]
    _ ≤ C*p := by
      unfold C
      nlinarith only [hMass,mul_le_mul_of_nonneg_left hp1 (show 0 ≤ B*max 0 T*C1 by positivity)]

theorem repulsive_main_from_plan_of_stop (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < Cdata) (hc : 0 < cdata)
    (hStopInput : LikelihoodStopInput δ σ T pad Cdata cdata) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N := by
  have hσ1 : σ < 1 := by linarith
  obtain ⟨CE,hCE,N2,hexp⟩ := expected_likelihood_bound_of_stop δ σ T pad Cdata cdata hδ hδ' hσ hσ' hStopInput
  obtain ⟨C1,c1,hC1,hc1,N1,hstop⟩ := hStopInput
  obtain ⟨B,hB,hcap⟩ := likelihood_identity δ σ T pad Cdata cdata hδ hδ' hσ hσ1
  let N₀ := max 2 (max N1 N2)
  obtain ⟨CS,hCS,hsmall⟩ := small_N_constants δ hδ hδ' N₀ c1 hc1
  let C0 := 1+C1+CE+CS+B*T*CS
  have hC0 : 0 < C0 := by unfold C0; positivity
  let C := 2*C0+1
  have hCC : C0 ≤ C := by unfold C; linarith
  have hC1' : C1 ≤ C0 := by unfold C0; nlinarith [mul_nonneg (mul_nonneg hB.le hT.le) (show 0≤CS by linarith)]
  have hCE' : CE ≤ C0 := by unfold C0; nlinarith [mul_nonneg (mul_nonneg hB.le hT.le) (show 0≤CS by linarith)]
  have hCS' : CS ≤ C0 := by unfold C0; nlinarith [mul_nonneg (mul_nonneg hB.le hT.le) (show 0≤CS by linarith)]
  have hB' : B*T*CS ≤ C0 := by unfold C0; linarith
  have hCsqrt : Real.sqrt (2*C0) ≤ C := by
    apply (Real.sqrt_le_left (by unfold C; positivity)).2
    unfold C
    nlinarith [sq_nonneg C0]
  refine ⟨C,c1,by unfold C; positivity,hc1,?_⟩
  intro f hf N hN
  let p := likelihoodScale δ N
  have hp1 : 1 ≤ p := Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  have hp0 : 0 ≤ p := by linarith
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  haveI : IsProbabilityMeasure (productLaw f 0 N) := productLaw_probability hf ⟨le_rfl,hT.le⟩ N
  have hExp (t : ℝ) (ht : t ∈ Icc 0 T) : ∫ Z, likelihood δ σ f t Z ∂productLaw f 0 N ≤ C0*p := by
    by_cases hNN : N₀ ≤ N
    · exact (hexp f hf N (by unfold N₀ at hNN; omega) (by unfold N₀ at hNN; omega) t ht).trans
        (mul_le_mul_of_nonneg_right hCE' hp0)
    · have hpow := core_inv_sq_le δ hδ.le hN
      have hNs : (N:ℝ)^3 ≤ (N₀:ℝ)^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (lt_of_not_ge hNN).le) _
      have hSmall := (hsmall N hN (lt_of_not_ge hNN)).2
      have hPoint (Z : Config N) : likelihood δ σ f t Z ≤ B*T*(N₀:ℝ)^3 := by
        have hh := (hcap f hf N hN).2.2.2 Z t ht
        calc
          _ ≤ B*(N:ℝ)*(coreRadius δ N)⁻¹^2*t := (le_abs_self _).trans hh
          _ ≤ B*(N:ℝ)*(N:ℝ)^2*T := mul_le_mul
            (mul_le_mul_of_nonneg_left hpow (by positivity)) ht.2 ht.1 (by positivity)
          _ = B*T*(N:ℝ)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hNs (by positivity)
      have hi := likelihood_integrable δ σ T pad Cdata cdata hδ hδ' hσ hσ1 hf hN t ht
      have hh := integral_mono hi (integrable_const (B*T*(N₀:ℝ)^3)) hPoint
      simp [integral_const,measureReal_def] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left hSmall (by positivity : 0 ≤ B*T)).trans
        ((by ring : B*T*(CS*p)=B*T*CS*p).le.trans (mul_le_mul_of_nonneg_right hB' hp0)))
  refine ⟨particleLaw_density (δ:=δ) hN hσ hσ1 hf,?_,?_,?_⟩
  · by_cases hNN : N₀ ≤ N
    · have hh := (hstop f hf N (by unfold N₀ at hNN; omega) (by unfold N₀ at hNN; omega)).2
      have hsub : likelihoodBad (N:=N) δ σ T C f ⊆ likelihoodBad δ σ T C1 f := by
        rintro Z ⟨t,ht,hbad⟩
        exact ⟨t,ht,(mul_le_mul_of_nonneg_right (hC1'.trans hCC) hp0).trans_lt hbad⟩
      exact (measure_mono hsub).trans (hh.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hC1'.trans hCC) (Real.exp_nonneg _))))
    · have hh := (hsmall N hN (lt_of_not_ge hNN)).1.trans
        (mul_le_mul_of_nonneg_right (hCS'.trans hCC) (Real.exp_nonneg _))
      exact (measure_mono (Set.subset_univ (likelihoodBad (N:=N) δ σ T C f))).trans (by rw [measure_univ,← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hh)
  · intro t ht
    have he := (entropy_likelihood_identity_assembly hδ hδ' hσ hσ' hf hN t ht).2
    rw [he]
    exact kl_per_particle_arith δ C (∫ Z,likelihood δ σ f t Z ∂productLaw f 0 N) N hN
      (by unfold C; positivity) ((hExp t ht).trans (mul_le_mul_of_nonneg_right hCC hp0))
  · intro m hm₁ hm t ht
    obtain ⟨hfin,hfinM,hsup,hpin⟩ := entropy_to_marginals_assembly hδ hδ' hσ hσ' hf hN t ht m hm₁ hm
    let KLN := (klDiv (particleLaw (N:=N) δ σ f t) (productLaw f t N)).toReal
    let KLm := (klDiv (marginal (particleLaw (N:=N) δ σ f t) m hm) (productLaw f t m)).toReal
    let TV := tvDist (marginal (particleLaw (N:=N) δ σ f t) m hm) (productLaw f t m)
    have hKN : KLN ≤ C0*p := by
      have he := (entropy_likelihood_identity_assembly hδ hδ' hσ hσ' hf hN t ht).2
      unfold KLN
      rw [he,ENNReal.toReal_ofReal']
      exact max_le (hExp t ht) (by positivity)
    have hmul := ENNReal.toReal_mono hfin.ne hsup
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at hmul
    let n := N/m
    have hn1 : 1 ≤ n := Nat.div_pos hm hm₁
    have hNlt : N < 2*n*m := by
      have h1 := Nat.div_add_mod N m
      change m*n+N%m=N at h1
      have h2 := Nat.mod_lt N hm₁
      have h3 : m ≤ n*m := Nat.le_mul_of_pos_left m hn1
      calc
        N = m*n+N%m := h1.symm
        _ < m*n+m := Nat.add_lt_add_left h2 _
        _ ≤ 2*n*m := by nlinarith only [h3]
    have hnr : (N:ℝ)/(2*(m:ℝ)) ≤ (n:ℝ) := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr
      have hh : (N:ℝ) ≤ 2*(n:ℝ)*m := by exact_mod_cast hNlt.le
      nlinarith only [hh]
    have h := marginal_arith C0 p (N:ℝ) (m:ℝ) KLm KLN TV hC0.le hp0
      (by exact_mod_cast hm₁) (by exact_mod_cast hm) n hnr hKN hmul ENNReal.toReal_nonneg hpin tvDist_nonneg
    exact h.trans (mul_le_mul_of_nonneg_right hCsqrt (Real.sqrt_nonneg _))

end RepulsiveChaos.FinalProofs
