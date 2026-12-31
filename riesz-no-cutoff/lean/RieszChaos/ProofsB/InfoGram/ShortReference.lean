module

public import RieszChaos.ProofsB.InfoGram.ShortCorollaryClosure
public import RieszChaos.ProofsB.Zero.ZerTVMain
public import RieszChaos.ProofsB.SoftReverse.Sdsa0Pi

/-! # The two reference laws of `theo:fixed` are asymptotically equal

For a positive continuous profile, `‖f_t^{⊗N} − ((1-1/N) f_t + W/N)^{⊗N}‖_TV → 0`, uniformly for `t` in `[0,T]`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem srf_integral_pi_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (N : ℕ) :
    ∫ Z : Fin N → X, ∏ i, f (Z i) ∂(Measure.pi fun _ : Fin N => μ) = (∫ x, f x ∂μ) ^ N := by
  have h := integral_fintype_prod_eq_prod (ι := Fin N) (E := fun _ => X) (fun _ x => f x)
    (μ := fun _ => μ)
  simpa using h

theorem srf_withDensity_real {X : Type*} [MeasurableSpace X] (P : Measure X) (G : X → ℝ)
    (hG : Integrable G P) (hnn : ∀ x, 0 ≤ G x) {A : Set X} (hA : MeasurableSet A) :
    (P.withDensity fun x => ENNReal.ofReal (G x)).real A = ∫ x in A, G x ∂P := by
  rw [measureReal_def, withDensity_apply _ hA]
  exact (integral_eq_lintegral_of_nonneg_ae (μ := P.restrict A) (Filter.Eventually.of_forall hnn)
    hG.aestronglyMeasurable.restrict).symm

theorem srf_cs_abs {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    (h : X → ℝ) (hm : Measurable h) {c : ℝ} (hb : ∀ x, |h x| ≤ c) :
    (∫ x, |h x| ∂P) ^ 2 ≤ ∫ x, h x ^ 2 ∂P := by
  have hX : MemLp (fun x => |h x|) 2 P :=
    MemLp.of_bound hm.abs.aestronglyMeasurable c
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hb x)
  have hv := ProbabilityTheory.variance_nonneg (fun x => |h x|) P
  rw [ProbabilityTheory.variance_eq_sub hX] at hv
  simp only [Pi.pow_apply, sq_abs] at hv
  linarith

theorem srf_pi_withDensity_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x) (hgi : Integrable g μ) (N : ℕ) :
    Measure.pi (fun _ : Fin N => μ.withDensity fun x => ENNReal.ofReal (g x)) =
      (Measure.pi fun _ : Fin N => μ).withDensity fun Z => ENNReal.ofReal (∏ i, g (Z i)) := by
  haveI : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) :=
    isFiniteMeasure_withDensity_ofReal hgi.2
  rw [sdsa_pi_withDensity μ (fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hgm) N]
  congr 1
  funext Z
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hg (Z i))]

/-- Second-moment bound for the distance between two product laws. -/
theorem srf_product_tv {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ) (hgm : Measurable g) (hg : ∀ x, 0 ≤ g x) {b : ℝ} (hb : ∀ x, |g x - 1| ≤ b)
    (hg1 : ∫ x, g x ∂μ = 1) (N : ℕ) :
    tvDistPaper (Measure.pi fun _ : Fin N => μ)
      (Measure.pi fun _ : Fin N => μ.withDensity fun x => ENNReal.ofReal (g x)) ≤
        Real.sqrt ((1 + b ^ 2) ^ N - 1) := by
  have hgb : ∀ x, |g x| ≤ b + 1 := fun x => by
    have h2 : |g x| ≤ |g x - 1| + 1 := by
      calc |g x| = |(g x - 1) + 1| := by rw [sub_add_cancel]
        _ ≤ |g x - 1| + |(1:ℝ)| := abs_add_le _ _
        _ = |g x - 1| + 1 := by norm_num
    linarith [hb x]
  have hint : Integrable g μ :=
    Integrable.of_bound hgm.aestronglyMeasurable (b + 1)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hgb x)
  have hsqb : ∀ x, (g x - 1) ^ 2 ≤ b ^ 2 := fun x => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
  have hsqi : Integrable (fun x => g x ^ 2) μ :=
    Integrable.of_bound (hgm.pow_const 2).aestronglyMeasurable ((b + 1) ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb x) 2)
  have hI2 : Integrable (fun x => (g x - 1) ^ 2) μ :=
    Integrable.of_bound ((hgm.sub_const 1).pow_const 2).aestronglyMeasurable (b ^ 2)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsqb x)
  -- second moment of `g`
  have hg2 : ∫ x, g x ^ 2 ∂μ ≤ 1 + b ^ 2 := by
    have hpt : ∀ x, g x ^ 2 = (g x - 1) ^ 2 + (2 * g x - 1) := fun x => by ring
    have hbd : ∫ x, (g x - 1) ^ 2 ∂μ ≤ b ^ 2 := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => (g x - 1) ^ 2) (C := b ^ 2)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsqb x)
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at this
      exact (le_abs_self _).trans this
    calc ∫ x, g x ^ 2 ∂μ = ∫ x, ((g x - 1) ^ 2 + (2 * g x - 1)) ∂μ := by
          congr 1; funext x; exact hpt x
      _ = ∫ x, (g x - 1) ^ 2 ∂μ + (2 * ∫ x, g x ∂μ - 1) := by
          rw [integral_add hI2 (show Integrable (fun x => 2 * g x - 1) μ from
              (hint.const_mul 2).sub (integrable_const 1)),
            integral_sub (hint.const_mul 2) (integrable_const 1), integral_const_mul, integral_const]
          simp
      _ ≤ b ^ 2 + 1 := by rw [hg1]; linarith
      _ = 1 + b ^ 2 := by ring
  have hg2nn : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  -- product measure facts
  have hGm : Measurable (fun Z : Fin N → X => ∏ i, g (Z i)) :=
    Finset.measurable_prod _ fun i _ => hgm.comp (measurable_pi_apply i)
  have hGnn : ∀ Z : Fin N → X, 0 ≤ ∏ i, g (Z i) := fun Z => Finset.prod_nonneg fun i _ => hg (Z i)
  have hGb : ∀ Z : Fin N → X, |∏ i, g (Z i)| ≤ (b + 1) ^ N := fun Z => by
    rw [Finset.abs_prod]
    calc ∏ i, |g (Z i)| ≤ ∏ _i : Fin N, (b + 1) :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hgb (Z i))
      _ = (b + 1) ^ N := by simp
  have hGi : Integrable (fun Z : Fin N → X => ∏ i, g (Z i))
      (Measure.pi fun _ : Fin N => μ) :=
    Integrable.fintype_prod (f := fun _ => g) (μ := fun _ => μ) (fun _ => hint)
  have hG2 : Integrable (fun Z : Fin N → X => ∏ i, g (Z i) ^ 2)
      (Measure.pi fun _ : Fin N => μ) :=
    Integrable.fintype_prod (f := fun _ => fun x => g x ^ 2) (μ := fun _ => μ) (fun _ => hsqi)
  have hI1 : ∫ Z : Fin N → X, ∏ i, g (Z i) ∂(Measure.pi fun _ : Fin N => μ) = 1 := by
    rw [srf_integral_pi_prod μ g N, hg1, one_pow]
  -- the density measure is a probability measure
  haveI hQ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin N => μ).withDensity fun Z => ENNReal.ofReal (∏ i, g (Z i))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall hGnn), hI1,
      ENNReal.ofReal_one]
  rw [srf_pi_withDensity_eq μ g hgm hg hint N, tvDistPaper_eq_iSup_measurableSet]
  haveI : Nonempty {s : Set (Fin N → X) // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  set P := (Measure.pi fun _ : Fin N => μ) with hP
  set h : (Fin N → X) → ℝ := fun Z => ∏ i, g (Z i) - 1 with hh
  have hhm : Measurable h := (hGm).sub_const 1
  have hhi : Integrable h P := hGi.sub (integrable_const 1)
  have hhb : ∀ Z, |h Z| ≤ (b + 1) ^ N + 1 := fun Z => by
    have := abs_le.mp (hGb Z)
    rw [hh]; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  -- Cauchy-Schwarz on the density
  have hsqeq : ∫ Z, h Z ^ 2 ∂P = (∫ x, g x ^ 2 ∂μ) ^ N - 1 := by
    have hpt : ∀ Z : Fin N → X, h Z ^ 2 = (∏ i, g (Z i) ^ 2) - 2 * (∏ i, g (Z i)) + 1 := by
      intro Z
      have e : ∏ i, g (Z i) ^ 2 = (∏ i, g (Z i)) ^ 2 := Finset.prod_pow _ _ _
      show (∏ i, g (Z i) - 1) ^ 2 = _
      rw [e]; ring
    have hA : Integrable (fun Z : Fin N → X => 2 * ∏ i, g (Z i)) P := hGi.const_mul 2
    have hB : Integrable (fun Z : Fin N → X => ∏ i, g (Z i) ^ 2 - 2 * ∏ i, g (Z i)) P := hG2.sub hA
    have hq : ∫ Z : Fin N → X, ∏ i, g (Z i) ^ 2 ∂P = (∫ x, g x ^ 2 ∂μ) ^ N :=
      srf_integral_pi_prod μ (fun x => g x ^ 2) N
    simp_rw [hpt]
    rw [integral_add hB (integrable_const 1), integral_sub hG2 hA, integral_const_mul, hI1,
      integral_const, hq]
    simp
    ring
  have hCS := srf_cs_abs P h hhm hhb
  have hsq_le : ∫ Z, h Z ^ 2 ∂P ≤ (1 + b ^ 2) ^ N - 1 := by
    rw [hsqeq]
    have := pow_le_pow_left₀ hg2nn hg2 N
    linarith
  have hL1 : ∫ Z, |h Z| ∂P ≤ Real.sqrt ((1 + b ^ 2) ^ N - 1) := by
    have h1 := Real.abs_le_sqrt (hCS.trans hsq_le)
    rw [abs_of_nonneg (integral_nonneg fun Z => abs_nonneg _)] at h1
    exact h1
  have hs := s.2
  have e1 : (P.withDensity fun Z => ENNReal.ofReal (∏ i, g (Z i))).real s.1
      = ∫ x in s.1, ∏ i, g (x i) ∂P := by
    exact srf_withDensity_real P _ hGi (fun Z => hGnn Z) hs
  have e2 : P.real s.1 = ∫ x in s.1, (1:ℝ) ∂P := by
    rw [setIntegral_const]; simp
  have e3 : ∫ x in s.1, h x ∂P = (P.withDensity fun Z => ENNReal.ofReal (∏ i, g (Z i))).real s.1
      - P.real s.1 := by
    rw [e1, e2, hh]
    simp only
    rw [integral_sub (hGi.integrableOn) (integrable_const 1).integrableOn]
  have hfin : Integrable (fun Z => |h Z|) P := hhi.abs
  calc |P.real s.1 - (P.withDensity fun Z => ENNReal.ofReal (∏ i, g (Z i))).real s.1|
      = |∫ x in s.1, h x ∂P| := by rw [e3, abs_sub_comm]
    _ ≤ ∫ x in s.1, |h x| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ x, |h x| ∂P := setIntegral_le_integral hfin (Filter.Eventually.of_forall fun x => abs_nonneg _)
    _ ≤ Real.sqrt ((1 + b ^ 2) ^ N - 1) := hL1

/-- One profile: `W` is cut to a set where `f ≥ κ`; the remaining mass `θ` costs `θ` for the whole product. -/
theorem srf_mixture_tv (f : Phase → ℝ) (hfm : Measurable f) (hf : ∀ z, 0 < f z) (hfi : Integrable f)
    (hf1 : ∫ z, f z = 1) (B : Set Phase) (hB : MeasurableSet B) {κ M : ℝ} (hκ : 0 < κ)
    (hfB : ∀ z ∈ B, κ ≤ f z) (hM : ∀ z, fixedW z ≤ M) {N : ℕ} (hN : 1 ≤ N) :
    tvDistPaper (initialProductLaw f N)
      (initialProductLaw (fun z => (1 - (N : ℝ)⁻¹) * f z + (N : ℝ)⁻¹ * fixedW z) N) ≤
        (∫ z in Bᶜ, fixedW z) + Real.sqrt ((1 + ((N : ℝ)⁻¹ * (M / κ + 1)) ^ 2) ^ N - 1) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ∫ z in Bᶜ, fixedW z := ⟨_, rfl⟩
  rw [← hη, ← hθ]
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hNr)
  have hη0 : 0 ≤ η := by rw [hη]; exact inv_nonneg.mpr (Nat.cast_nonneg N)
  have hη1 : η ≤ 1 := by rw [hη]; exact inv_le_one_of_one_le₀ hNr
  have hNη : (N : ℝ) * η = 1 := by rw [hη]; exact mul_inv_cancel₀ hNne
  have hM0 : 0 ≤ M := (fixedW_pos 0).le.trans (hM 0)
  have hMκ : 0 ≤ M / κ := div_nonneg hM0 hκ.le
  have hWnn : ∀ z, 0 ≤ fixedW z := fun z => (fixedW_pos z).le
  have hBc : ∫ z, Bᶜ.indicator fixedW z = θ := by
    rw [integral_indicator hB.compl, hθ]
  have hθ0 : 0 ≤ θ := by
    rw [hθ]; exact setIntegral_nonneg hB.compl fun z _ => hWnn z
  have hθ1 : θ ≤ 1 := by
    have h := setIntegral_le_integral (s := Bᶜ) fixedW_integrable
      (Filter.Eventually.of_forall hWnn)
    rw [fixedW_integral_one, ← hθ] at h
    exact h
  have hf0 : ZerProbDens f := ⟨fun z => (hf z).le, hfi, hf1⟩
  have hW0 : ZerProbDens fixedW := ⟨hWnn, fixedW_integrable, fixedW_integral_one⟩
  have hq0 : ZerProbDens (fun z => (1 - η) * f z + η * fixedW z) :=
    zer_mix_isDens f fixedW hf0 hW0 hη0 hη1
  have hq0i : Integrable (fun z => (1 - η) * f z + η * fixedW z) := hq0.2.1
  have hq0' : ∫ z, ((1 - η) * f z + η * fixedW z) = 1 := hq0.2.2
  -- the density `g` and the tilted profile `qp`
  obtain ⟨g, hg_def⟩ : ∃ g : Phase → ℝ, ∀ z, g z =
      (1 - η + η * θ) + η * B.indicator (fun z => fixedW z / f z) z :=
    ⟨fun z => (1 - η + η * θ) + η * B.indicator (fun z => fixedW z / f z) z, fun z => rfl⟩
  obtain ⟨qp, hqp_def⟩ : ∃ qp : Phase → ℝ, ∀ z, qp z =
      (1 - η) * f z + η * (B.indicator fixedW z + θ * f z) :=
    ⟨fun z => (1 - η) * f z + η * (B.indicator fixedW z + θ * f z), fun z => rfl⟩
  have hgm : Measurable g := by
    have hgf : g = fun z => (1 - η + η * θ) + η * B.indicator (fun z => fixedW z / f z) z :=
      funext hg_def
    rw [hgf]
    exact measurable_const.add (measurable_const.mul ((fixedW_measurable.div hfm).indicator hB))
  have hg : ∀ z, 0 ≤ g z := by
    intro z
    rw [hg_def]
    have hind : 0 ≤ B.indicator (fun z => fixedW z / f z) z :=
      Set.indicator_nonneg (fun z _ => div_nonneg (hWnn z) (hf z).le) z
    nlinarith [mul_nonneg hη0 hθ0, mul_nonneg hη0 hind]
  have hfg : ∀ z, f z * g z = (1 - η) * f z + η * (B.indicator fixedW z + θ * f z) := by
    intro z
    by_cases hz : z ∈ B
    · simp only [hg_def, Set.indicator_of_mem hz]
      have hfz : f z ≠ 0 := (hf z).ne'
      have key : f z * (fixedW z / f z) = fixedW z := by field_simp
      linear_combination η * key
    · simp only [hg_def, Set.indicator_of_notMem hz]
      ring
  have hqp_pt : ∀ z, qp z - ((1 - η) * f z + η * fixedW z)
      = η * (θ * f z - Bᶜ.indicator fixedW z) := by
    intro z
    rw [hqp_def]
    by_cases hz : z ∈ B
    · have hz' : z ∉ Bᶜ := fun h => h hz
      simp only [Set.indicator_of_mem hz, Set.indicator_of_notMem hz']
      ring
    · have hz' : z ∈ Bᶜ := hz
      simp only [Set.indicator_of_notMem hz, Set.indicator_of_mem hz']
      ring
  have hqpi : Integrable qp := by
    have hqpf : qp = fun z => (1 - η) * f z + η * (B.indicator fixedW z + θ * f z) :=
      funext hqp_def
    rw [hqpf]
    exact (hfi.const_mul _).add
      (((fixedW_integrable.indicator hB).add (hfi.const_mul θ)).const_mul η)
  have hdiff : ∀ s : Set Phase, MeasurableSet s →
      (∫ z in s, qp z) - (∫ z in s, ((1 - η) * f z + η * fixedW z))
        = η * (θ * (∫ z in s, f z) - (∫ z in s, Bᶜ.indicator fixedW z)) := by
    intro s _
    have e : (∫ z in s, qp z) - (∫ z in s, ((1 - η) * f z + η * fixedW z))
        = ∫ z in s, (qp z - ((1 - η) * f z + η * fixedW z)) :=
      (integral_sub hqpi.integrableOn hq0i.integrableOn).symm
    rw [e]
    simp_rw [hqp_pt]
    rw [integral_const_mul, integral_sub (hfi.const_mul θ).integrableOn
      (fixedW_integrable.indicator hB.compl).integrableOn, integral_const_mul]
  have hqp0 : ZerProbDens qp := by
    refine ⟨fun z => ?_, hqpi, ?_⟩
    · rw [hqp_def]
      have hind : 0 ≤ B.indicator fixedW z := Set.indicator_nonneg (fun z _ => hWnn z) z
      nlinarith [mul_nonneg hη0 (add_nonneg hind (mul_nonneg hθ0 (hf z).le)),
        mul_nonneg (sub_nonneg.mpr hη1) (hf z).le]
    · have h := hdiff Set.univ MeasurableSet.univ
      simp only [Measure.restrict_univ] at h
      rw [hf1, hBc, hq0'] at h
      have h0 : η * (θ * 1 - θ) = 0 := by ring
      linarith
  haveI : IsProbabilityMeasure (oneParticleMeasure f) := zer_oneParticle_isProb f hf0
  haveI : IsProbabilityMeasure (oneParticleMeasure qp) := zer_oneParticle_isProb qp hqp0
  haveI : IsProbabilityMeasure (oneParticleMeasure (fun z => (1 - η) * f z + η * fixedW z)) :=
    zer_oneParticle_isProb _ hq0
  have hb : ∀ z, |g z - 1| ≤ η * (M / κ + 1) := by
    intro z
    rw [hg_def]
    have hη' : η * (M / κ + 1) = η * (M / κ) + η := by ring
    rw [hη']
    by_cases hz : z ∈ B
    · have hind : B.indicator (fun z => fixedW z / f z) z = fixedW z / f z :=
        Set.indicator_of_mem hz _
      rw [hind]
      have hr0 : 0 ≤ fixedW z / f z := div_nonneg (hWnn z) (hf z).le
      have hr1 : fixedW z / f z ≤ M / κ := by
        rw [div_le_div_iff₀ (hf z) hκ]
        nlinarith [mul_le_mul_of_nonneg_left (hfB z hz) (hWnn z),
          mul_le_mul_of_nonneg_right (hM z) (hf z).le]
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hη0 hr0, mul_le_mul_of_nonneg_left hr1 hη0,
        mul_nonneg hη0 hθ0, mul_le_mul_of_nonneg_left hθ1 hη0]
    · have hind : B.indicator (fun z => fixedW z / f z) z = 0 := Set.indicator_of_notMem hz _
      rw [hind]
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg hη0 hθ0, mul_le_mul_of_nonneg_left hθ1 hη0,
        mul_nonneg hη0 hMκ]
  have hg1 : ∫ z, g z ∂(oneParticleMeasure f) = 1 := by
    unfold oneParticleMeasure
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun z => ENNReal.ofReal (f z)) from ENNReal.measurable_ofReal.comp hfm)
      (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
    have hpt : ∀ z, (ENNReal.ofReal (f z)).toReal • g z = qp z := fun z => by
      rw [ENNReal.toReal_ofReal (hf z).le, smul_eq_mul, hfg z, hqp_def]
    simp_rw [hpt]
    exact hqp0.2.2
  have hμ : (oneParticleMeasure f).withDensity (fun x => ENNReal.ofReal (g x))
      = oneParticleMeasure qp := by
    unfold oneParticleMeasure
    rw [← withDensity_mul _
      (show Measurable (fun z => ENNReal.ofReal (f z)) from ENNReal.measurable_ofReal.comp hfm)
      (show Measurable (fun z => ENNReal.ofReal (g z)) from ENNReal.measurable_ofReal.comp hgm)]
    congr 1
    funext z
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hf z).le, hfg z, hqp_def]
  have hprod := srf_product_tv (oneParticleMeasure f) g hgm hg hb hg1 N
  rw [hμ] at hprod
  have htv_one : tvDistPaper (oneParticleMeasure qp)
      (oneParticleMeasure (fun z => (1 - η) * f z + η * fixedW z)) ≤ η * θ := by
    rw [tvDistPaper_eq_iSup_measurableSet]
    haveI : Nonempty {s : Set Phase // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    refine ciSup_le fun s => ?_
    have hs := s.2
    rw [zer_oneParticle_real qp hqp0.2.1 hqp0.1 s.1 hs,
      zer_oneParticle_real _ hq0.2.1 hq0.1 s.1 hs, hdiff s.1 hs]
    have ha0 : 0 ≤ ∫ z in s.1, f z := setIntegral_nonneg hs fun z _ => (hf z).le
    have ha1 : ∫ z in s.1, f z ≤ 1 := by
      rw [← hf1]
      exact setIntegral_le_integral hfi (Filter.Eventually.of_forall fun z => (hf z).le)
    have hc0 : 0 ≤ ∫ z in s.1, Bᶜ.indicator fixedW z :=
      setIntegral_nonneg hs fun z _ => Set.indicator_nonneg (fun z _ => hWnn z) z
    have hc1 : ∫ z in s.1, Bᶜ.indicator fixedW z ≤ θ := by
      rw [← hBc]
      exact setIntegral_le_integral (fixedW_integrable.indicator hB.compl)
        (Filter.Eventually.of_forall fun z => Set.indicator_nonneg (fun z _ => hWnn z) z)
    have key1 : θ * (∫ z in s.1, f z) ≤ θ := mul_le_of_le_one_right hθ0 ha1
    have key0 : 0 ≤ θ * (∫ z in s.1, f z) := mul_nonneg hθ0 ha0
    rw [abs_le]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left
        (show -θ ≤ θ * (∫ z in s.1, f z) - (∫ z in s.1, Bᶜ.indicator fixedW z) by linarith) hη0]
    · nlinarith [mul_le_mul_of_nonneg_left
        (show θ * (∫ z in s.1, f z) - (∫ z in s.1, Bᶜ.indicator fixedW z) ≤ θ by linarith) hη0]
  have h2 : tvDistPaper (Measure.pi fun _ : Fin N => oneParticleMeasure qp)
      (Measure.pi fun _ : Fin N => oneParticleMeasure (fun z => (1 - η) * f z + η * fixedW z))
        ≤ θ := by
    refine (zer_tv_pi _ _ N).trans ?_
    calc (N : ℝ) * tvDistPaper _ _ ≤ (N : ℝ) * (η * θ) :=
          mul_le_mul_of_nonneg_left htv_one (Nat.cast_nonneg N)
      _ = θ := by rw [← mul_assoc, hNη, one_mul]
  unfold initialProductLaw productMeasure
  have htri := tvDistPaper_triangle (Measure.pi fun _ : Fin N => oneParticleMeasure f)
    (Measure.pi fun _ : Fin N => oneParticleMeasure qp)
    (Measure.pi fun _ : Fin N => oneParticleMeasure (fun z => (1 - η) * f z + η * fixedW z))
  have hfin := htri.trans (add_le_add hprod h2)
  linarith

theorem srf_profile_lower {T : ℝ} {x : FixedDatumRaw} (hx : FixedDatumCore T x) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ fixedTimeInterval T, ∀ z ∈ Metric.closedBall (0 : Phase) K,
      κ ≤ fixedDatumProfile x t z := by
  have hcont : ContinuousOn (fun p : ℝ × Phase => fixedDatumProfile x p.1 p.2)
      (fixedTimeInterval T ×ˢ Set.univ) := hx.classical.contDiffOn.continuousOn
  have hS : IsCompact (fixedTimeInterval T ×ˢ Metric.closedBall (0 : Phase) K) :=
    (show IsCompact (fixedTimeInterval T) from isCompact_Icc).prod (isCompact_closedBall _ _)
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T :=
    Set.mem_Icc.mpr ⟨le_refl _, hx.hT.le⟩
  have hne : (fixedTimeInterval T ×ˢ Metric.closedBall (0 : Phase) K).Nonempty :=
    ⟨(0, 0), h0, Metric.mem_closedBall_self hK⟩
  obtain ⟨p0, hp0, hmin⟩ := hS.exists_isMinOn hne
    (hcont.mono (Set.prod_mono subset_rfl (Set.subset_univ _)))
  refine ⟨fixedDatumProfile x p0.1 p0.2, hx.positive p0.1 hp0.1 p0.2, fun t ht z hz => ?_⟩
  exact isMinOn_iff.mp hmin (t, z) ⟨ht, hz⟩

theorem srf_tail_small {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∫ z in (Metric.closedBall (0 : Phase) K)ᶜ, fixedW z < ε := by
  have hmono : Monotone (fun n : ℕ => Metric.closedBall (0 : Phase) (n : ℝ)) := fun a b hab =>
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hab)
  have hU : (⋃ n : ℕ, Metric.closedBall (0 : Phase) (n : ℝ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨⌈‖z‖⌉₊, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Nat.le_ceil _
  have hlim := tendsto_setIntegral_of_monotone (μ := (volume : Measure Phase)) (f := fixedW)
    (fun n => measurableSet_closedBall) hmono
    (by rw [hU]; exact fixedW_integrable.integrableOn)
  rw [hU, setIntegral_univ, fixedW_integral_one] at hlim
  have hev : ∀ᶠ n : ℕ in atTop, 1 - ε < ∫ z in Metric.closedBall (0 : Phase) (n : ℝ), fixedW z :=
    hlim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨n, Nat.cast_nonneg n, ?_⟩
  have hsplit := integral_add_compl (μ := (volume : Measure Phase))
    (measurableSet_closedBall : MeasurableSet (Metric.closedBall (0 : Phase) (n : ℝ)))
    fixedW_integrable
  rw [fixedW_integral_one] at hsplit
  linarith

theorem srf_nat_mul_sq (c : ℝ) (N : ℕ) : (N : ℝ) * ((N : ℝ)⁻¹ * c) ^ 2 = c ^ 2 * (N : ℝ)⁻¹ := by
  rcases eq_or_ne (N : ℝ) 0 with h | h
  · simp [h]
  · field_simp

theorem srf_sqrt_tendsto (c : ℝ) :
    Tendsto (fun N : ℕ => Real.sqrt ((1 + ((N : ℝ)⁻¹ * c) ^ 2) ^ N - 1)) atTop (𝓝 0) := by
  have hbound : ∀ N : ℕ, Real.sqrt ((1 + ((N : ℝ)⁻¹ * c) ^ 2) ^ N - 1)
      ≤ Real.sqrt (Real.exp (c ^ 2 * (N : ℝ)⁻¹) - 1) := by
    intro N
    apply Real.sqrt_le_sqrt
    have hx : 0 ≤ 1 + ((N : ℝ)⁻¹ * c) ^ 2 := by positivity
    have h1 : (1 + ((N : ℝ)⁻¹ * c) ^ 2) ^ N ≤ Real.exp (c ^ 2 * (N : ℝ)⁻¹) := by
      calc (1 + ((N : ℝ)⁻¹ * c) ^ 2) ^ N ≤ (Real.exp (((N : ℝ)⁻¹ * c) ^ 2)) ^ N :=
            pow_le_pow_left₀ hx (by linarith [Real.add_one_le_exp (((N : ℝ)⁻¹ * c) ^ 2)]) N
        _ = Real.exp ((N : ℝ) * ((N : ℝ)⁻¹ * c) ^ 2) := by rw [← Real.exp_natCast_mul]
        _ = Real.exp (c ^ 2 * (N : ℝ)⁻¹) := by rw [srf_nat_mul_sq]
    linarith
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h1 : Tendsto (fun N : ℕ => c ^ 2 * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    have := hinv.const_mul (c ^ 2)
    rwa [mul_zero] at this
  have h2 := ((Real.continuous_exp.tendsto 0).comp h1).sub_const 1
  have h3 := (Real.continuous_sqrt.tendsto (Real.exp 0 - 1)).comp h2
  have hlim : Tendsto (fun N : ℕ => Real.sqrt (Real.exp (c ^ 2 * (N : ℝ)⁻¹) - 1)) atTop
      (𝓝 0) := by
    simp only [Function.comp_def, Real.exp_zero, sub_self, Real.sqrt_zero] at h3
    exact h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun N => Real.sqrt_nonneg _) hbound

theorem srf_fixedW_le : ∀ z : Phase, fixedW z ≤ 6 / Real.pi ^ 3 := fun z => by
  unfold fixedW
  exact div_le_self (by positivity) (one_le_pow₀ (one_le_japaneseBracket z))

/-- The two reference laws are asymptotically equal, uniformly in time. -/
theorem srf_reference_tv {T : ℝ} {x : FixedDatumRaw} (hx : FixedDatumCore T x) (τ : ℕ → ℝ)
    (hτ : ∀ᶠ N in atTop, τ N ∈ fixedTimeInterval T) :
    Tendsto (fun N : ℕ => tvDistPaper (fixedReferenceLaw .pure (fixedDatumProfile x) N (τ N))
      (fixedReferenceLaw .mixture (fixedDatumProfile x) N (τ N))) atTop (𝓝 0) := by
  have hfm : ∀ t ∈ fixedTimeInterval T, Measurable (fixedDatumProfile x t) := by
    intro t ht
    have hcont : ContinuousOn (fun p : ℝ × Phase => fixedDatumProfile x p.1 p.2)
        (fixedTimeInterval T ×ˢ Set.univ) := hx.classical.contDiffOn.continuousOn
    have hc : Continuous (fun z : Phase => fixedDatumProfile x t z) :=
      hcont.comp_continuous (f := fun z : Phase => (t, z))
        (continuous_const.prodMk continuous_id) (fun z => ⟨ht, Set.mem_univ z⟩)
    exact hc.measurable
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK0, hKε⟩ := srf_tail_small (half_pos hε)
  obtain ⟨κ, hκ, hκB⟩ := srf_profile_lower hx hK0
  have hsq := (tendsto_order.1 (srf_sqrt_tendsto (6 / Real.pi ^ 3 / κ + 1))).2 (ε / 2)
    (half_pos hε)
  filter_upwards [hτ, eventually_ge_atTop 1, hsq] with N hτN hN1 hsqN
  have hb := srf_mixture_tv (fixedDatumProfile x (τ N)) (hfm _ hτN)
    (fun z => hx.positive _ hτN z) (hx.classical.integrable _ hτN) (hx.mass_one _ hτN)
    (Metric.closedBall (0 : Phase) K) measurableSet_closedBall hκ (hκB _ hτN) srf_fixedW_le hN1
  have hb' : tvDistPaper (fixedReferenceLaw .pure (fixedDatumProfile x) N (τ N))
      (fixedReferenceLaw .mixture (fixedDatumProfile x) N (τ N))
      ≤ (∫ z in (Metric.closedBall (0 : Phase) K)ᶜ, fixedW z)
        + Real.sqrt ((1 + ((N : ℝ)⁻¹ * (6 / Real.pi ^ 3 / κ + 1)) ^ 2) ^ N - 1) := hb
  have hnn := tvDistPaper_nonneg (fixedReferenceLaw .pure (fixedDatumProfile x) N (τ N))
    (fixedReferenceLaw .mixture (fixedDatumProfile x) N (τ N))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end RieszChaos.ProofsB
