module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Infra.VP.Bounds
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Infra.Probability.Superadditivity
public import CoulombCutoff.Infra.Probability.Pinsker

/-!
# Auxiliary facts for the return from `g` to `f` (rev3 §2.3, step 6; node B.1.8)

* `vp_mass_eq_one_of_isLongDatum`: mass conservation `∫ f_t = 1` for a datum of `eq:data`
  (same proof as `vp_mass_eq_one`, which does not use the short-datum hypotheses beyond `∫ f_in = 1`);
* `tv_of_conditioned`: the abstract conditioning argument behind `tv_of_likelihood` (rev3
  L746-754): an exchangeable probability law `P` on `Fin N → Phase` with
  `P|_A ≤ e^M π` on a symmetric event `A` of mass `≥ 1 - δ`, `π = ν^{⊗N}`, has `k`-marginals within
  `C₁ (δ + √(k (M + 2δ)/N))` of `ν^{⊗k}` in `tvDist`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory ProbabilityTheory

/-- Mass conservation for a datum of `eq:data` (B.1.8). -/
theorem vp_mass_eq_one_of_isLongDatum {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (t : ℝ) : ∫ z, f t z = 1 := by
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf hφ).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf hφ b a b z, hφ.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ 0 t, invFun := φ t 0, left_inv := hinv 0 t, right_inv := hinv t 0,
      continuous_toFun := hcont 0 t, continuous_invFun := hcont t 0 }
  calc ∫ z, f t z = ∫ z, fin (φ 0 t z) := by
        congr 1; funext z; rw [← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
    _ = ∫ z, fin z :=
        (IsVlasovCharacteristic.measurePreserving_of_classical hω hf hφ 0 t).integral_comp
          e.measurableEmbedding fin
    _ = 1 := hfin.integral_eq_one

/-- The initial law of a datum of `eq:data` is a probability measure (B.1.8). -/
theorem initialLaw_isProb_of_isLongDatum {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) (N : ℕ) : IsProbabilityMeasure (initialLaw fin N) := by
  have h1 : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable
        (Filter.Eventually.of_forall fun z => h.nonneg z), h.integral_eq_one]
    simp
  unfold initialLaw
  infer_instance

/-- `f_t dz` is a probability measure when `f_t ≥ 0` is integrable of mass one (B.1.8). -/
theorem isProbabilityMeasure_vlasovMeasure_of_nonneg {g : ℝ → Phase → ℝ} {t : ℝ}
    (hnn : ∀ z, 0 ≤ g t z) (hI : Integrable (g t)) (hint : ∫ z, g t z = 1) :
    IsProbabilityMeasure (vlasovMeasure g t) := by
  refine ⟨?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn), hint]
  simp

/-- A probability `Q ≤ c π` with `π` a probability has finite relative entropy `≤ log c`. -/
theorem klDiv_ne_top_and_toReal_le_log {α : Type*} [MeasurableSpace α] (Q π : Measure α)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure π] {c : ℝ} (hc : 0 < c)
    (hle : Q ≤ ENNReal.ofReal c • π) :
    klDiv Q π ≠ ⊤ ∧ (klDiv Q π).toReal ≤ Real.log c := by
  have hac : Q ≪ π := Measure.absolutelyContinuous_of_le_smul hle
  set f : α → ℝ := fun x => (Q.rnDeriv π x).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv Q π).ennreal_toReal
  have hfc : ∀ᵐ x ∂π, f x ≤ c := by
    have h1 : Q.rnDeriv π ≤ᵐ[π] fun _ => ENNReal.ofReal c := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv Q π) ?_
      intro s hs _
      calc ∫⁻ x in s, Q.rnDeriv π x ∂π ≤ Q s := Measure.setLIntegral_rnDeriv_le s
        _ ≤ (ENNReal.ofReal c • π) s := hle s
        _ = ∫⁻ x in s, ENNReal.ofReal c ∂π := by
          simp [lintegral_const, Measure.restrict_apply]
    filter_upwards [h1, Measure.rnDeriv_lt_top Q π] with x hx hx2
    exact (ENNReal.toReal_le_toReal hx2.ne ENNReal.ofReal_ne_top).2 hx |>.trans_eq
      (ENNReal.toReal_ofReal hc.le)
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hpt : ∀ᵐ x ∂π, klFun (f x) ≤ f x * Real.log c + 1 - f x := by
    filter_upwards [hfc] with x hx
    rw [klFun_apply]
    have : f x * Real.log (f x) ≤ f x * Real.log c := by
      rcases (hf0 x).eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log h hx) (hf0 x)
    linarith
  have hfi : Integrable f π := Measure.integrable_toReal_rnDeriv
  have hgi : Integrable (fun x => f x * Real.log c + 1 - f x) π :=
    ((hfi.mul_const _).add (integrable_const 1)).sub hfi
  have hki : Integrable (fun x => klFun (f x)) π := by
    refine hgi.mono' (continuous_klFun.measurable.comp hfm).aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg (klFun_nonneg (hf0 x))]; exact hx
  have hint : Integrable (llr Q π) Q := (integrable_klFun_rnDeriv_iff hac).1 hki
  refine ⟨klDiv_ne_top hac hint, ?_⟩
  rw [toReal_klDiv_eq_integral_klFun hac]
  refine (integral_mono_ae hki hgi hpt).trans_eq ?_
  have hint1 : ∫ x, f x ∂π = 1 := by
    rw [hf, Measure.integral_toReal_rnDeriv hac]; simp
  have e1 : ∫ x, (f x * Real.log c + 1 - f x) ∂π =
      ∫ x, (f x * Real.log c + 1) ∂π - ∫ x, f x ∂π :=
    integral_sub ((hfi.mul_const _).add (integrable_const 1)) hfi
  have e2 : ∫ x, (f x * Real.log c + 1) ∂π = ∫ x, f x * Real.log c ∂π + ∫ x, (1:ℝ) ∂π :=
    integral_add (hfi.mul_const _) (integrable_const 1)
  rw [e1, e2, integral_mul_const, hint1]
  simp

/-- Two probability measures are at `tvDist ≤ 2`. -/
theorem tvDist_le_two {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tvDist μ ν ≤ 2 := by
  have := tvDist_triangle μ (0 : Measure α) ν
  simp at this
  linarith

/-- Conditioning on a symmetric event preserves exchangeability. -/
theorem cond_exchangeable {N : ℕ} {α : Type*} [MeasurableSpace α] (P : Measure (Fin N → α))
    (hP : ∀ σ : Equiv.Perm (Fin N), P.map (fun Z i => Z (σ i)) = P)
    (A : Set (Fin N → α)) (hA : MeasurableSet A)
    (hAs : ∀ σ : Equiv.Perm (Fin N), (fun (Z : Fin N → α) i => Z (σ i)) ⁻¹' A = A)
    (σ : Equiv.Perm (Fin N)) : (P[|A]).map (fun Z i => Z (σ i)) = P[|A] := by
  have hm : Measurable (fun (Z : Fin N → α) i => Z (σ i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  unfold ProbabilityTheory.cond
  have key := Measure.restrict_map (μ := P) hm hA
  rw [hP σ, hAs σ] at key
  rw [Measure.map_smul, ← key]
  exact hm.aemeasurable


/-- **Conditioning, superadditivity, Pinsker** (rev3 L746-754; B.1.8, G39; risk M). Informal proof:
`P_A = P(A)^{-1} P|_A` is exchangeable (`A` symmetric), `P_A ≪ π` with `dP_A/dπ ≤ e^M/P(A)`, so
`KL(P_A ‖ π) ≤ M - log P(A) ≤ M + 2δ` for `δ ≤ 1/2`; `klDiv_marginal_mul_le` on `⌊N/k⌋ ≥ N/(2k)`
blocks and `tvDist_le_sqrt_klDiv` give `tvDist(P_A^{(k)}, ν^{⊗k}) ≤ 2 √(k (M+2δ)/N)`; finally
`tvDist(P^{(k)}, P_A^{(k)}) ≤ 2δ/(1-δ) ≤ 4δ`; for `δ > 1/2` use `tvDist ≤ 2 ≤ 4δ`. -/
theorem tv_of_conditioned :
    ∃ C₁ : ℝ, ∀ (ν : Measure Phase) [IsProbabilityMeasure ν] (N : ℕ)
      (P : Measure (Config N)) [IsProbabilityMeasure P]
      (_ : ∀ σ : Equiv.Perm (Fin N), P.map (fun Z i => Z (σ i)) = P)
      (A : Set (Config N)), MeasurableSet A →
      (∀ σ : Equiv.Perm (Fin N), (fun (Z : Config N) i => Z (σ i)) ⁻¹' A = A) →
      ∀ M δ : ℝ, 0 ≤ M → 0 ≤ δ →
      P.restrict A ≤ ENNReal.ofReal (Real.exp M) • Measure.pi (fun _ : Fin N => ν) →
      P Aᶜ ≤ ENNReal.ofReal δ →
      ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k →
        tvDist (P.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
            (Measure.pi (fun _ : Fin k => ν)) ≤
          C₁ * (δ + Real.sqrt (k * (M + 2 * δ) / N)) := by
  refine ⟨8, ?_⟩
  intro ν _ N P _ hP A hA hAs M δ hM hδ hle hAc k hk hk1
  have hmeasproj : Measurable (fun (Z : Config N) (i : Fin k) => Z (Fin.castLE hk i)) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have hsq : 0 ≤ Real.sqrt (k * (M + 2 * δ) / N) := Real.sqrt_nonneg _
  have : IsProbabilityMeasure (Measure.pi (fun _ : Fin k => ν)) := inferInstance
  have : IsProbabilityMeasure (P.map (fun Z (i : Fin k) => Z (Fin.castLE hk i))) :=
    (Measure.isProbabilityMeasure_map_iff hmeasproj.aemeasurable).2 inferInstance
  by_cases hδ4 : 1 / 4 ≤ δ
  · have := tvDist_le_two (P.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
      (Measure.pi (fun _ : Fin k => ν))
    nlinarith
  have hδ4 := not_le.1 hδ4
  -- mass of A
  set a : ℝ := (P A).toReal with ha
  have hPA : P A = ENNReal.ofReal a := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have ha1 : a ≤ 1 := by
    have := prob_le_one (μ := P) (s := A)
    rw [ha]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hAc' : (P Aᶜ).toReal ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ hAc
  have haδ : 1 - δ ≤ a := by
    have h1 := prob_compl_eq_one_sub (μ := P) hA
    have h2 : (P Aᶜ).toReal = 1 - a := by
      rw [h1, ha, ENNReal.toReal_sub_of_le prob_le_one (by simp)]; simp
    linarith
  have ha0 : 0 < a := by linarith
  have hPA0 : P A ≠ 0 := by rw [hPA]; simpa using ha0
  set Q := P[|A] with hQ
  have : IsProbabilityMeasure Q := cond_isProbabilityMeasure hPA0
  have hQex := cond_exchangeable P hP A hA hAs
  set π : Measure (Config N) := Measure.pi (fun _ : Fin N => ν) with hπ
  -- density bound
  have hc : 0 < Real.exp M / a := by positivity
  have hQle : Q ≤ ENNReal.ofReal (Real.exp M / a) • π := by
    have h1 : ENNReal.ofReal (Real.exp M / a) = (P A)⁻¹ * ENNReal.ofReal (Real.exp M) := by
      rw [hPA, ← ENNReal.ofReal_inv_of_pos ha0, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    intro s
    have h2 := hle s
    show ((P A)⁻¹ • P.restrict A) s ≤ _
    simp only [smul_apply, smul_eq_mul] at h2 ⊢
    rw [h1, mul_assoc]
    gcongr
  obtain ⟨hKLtop, hKLle⟩ := klDiv_ne_top_and_toReal_le_log Q π hc hQle
  have hlog : Real.log (Real.exp M / a) ≤ M + 2 * δ := by
    rw [Real.log_div (Real.exp_pos M).ne' ha0.ne', Real.log_exp]
    have h1 := Real.one_sub_inv_le_log_of_pos ha0
    have h2 : a⁻¹ ≤ 1 + 2 * δ := by
      rw [← one_div, div_le_iff₀ ha0]
      nlinarith
    linarith
  -- marginals
  set n : ℕ := N / k with hn
  have hkpos : 0 < k := hk1
  have hnk : n * k ≤ N := Nat.div_mul_le_self N k
  have hn1 : 1 ≤ n := Nat.div_pos hk hkpos
  have hNlt : N < 2 * n * k := by
    have h1 := Nat.div_add_mod N k
    have h2 := Nat.mod_lt N hkpos
    have h3 : k ≤ n * k := Nat.le_mul_of_pos_left k hn1
    nlinarith
  have hsup := klDiv_marginal_mul_le ν hnk Q hQex hk
  have hQk : IsProbabilityMeasure (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i))) :=
    (Measure.isProbabilityMeasure_map_iff hmeasproj.aemeasurable).2 inferInstance
  have hfin_ne : klDiv (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
      (Measure.pi (fun _ : Fin k => ν)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (by exact_mod_cast (by omega : n ≠ 0))] at hsup
    exact hKLtop (top_le_iff.1 hsup)
  have hpin := tvDist_le_sqrt_klDiv (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
    (Measure.pi (fun _ : Fin k => ν)) hfin_ne
  set b := (klDiv (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
      (Measure.pi (fun _ : Fin k => ν))).toReal with hb
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hreal : (n : ℝ) * b ≤ M + 2 * δ := by
    have := ENNReal.toReal_mono hKLtop hsup
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNlt' : (N : ℝ) ≤ 2 * n * k := by exact_mod_cast hNlt.le
  have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hS : 0 ≤ M + 2 * δ := by linarith
  have h2b : 2 * b ≤ 4 * (k * (M + 2 * δ) / N) := by
    have e : 4 * ((k:ℝ) * (M + 2 * δ) / N) = 4 * (k * (M + 2 * δ)) / N := by ring
    rw [e, le_div_iff₀ hNpos]
    have h1 : b * N ≤ b * (2 * n * k) := by gcongr
    have h2 : (n * b) * k ≤ (M + 2 * δ) * k := by gcongr
    nlinarith
  have hQtv : tvDist (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
      (Measure.pi (fun _ : Fin k => ν)) ≤ 2 * Real.sqrt (k * (M + 2 * δ) / N) := by
    refine hpin.trans ?_
    calc Real.sqrt (2 * b) ≤ Real.sqrt (4 * (k * (M + 2 * δ) / N)) := Real.sqrt_le_sqrt h2b
      _ = 2 * Real.sqrt (k * (M + 2 * δ) / N) := by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  -- closeness of P^k and Q^k
  have hclose : tvDist (P.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
      (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i))) ≤ 2 * δ := by
    set pr := (fun (Z : Config N) (i : Fin k) => Z (Fin.castLE hk i)) with hpr
    set R := (P.restrict A).map pr with hR
    have hRle : R ≤ P.map pr := by
      refine Measure.le_iff.2 fun s hs => ?_
      rw [hR, Measure.map_apply hmeasproj hs, Measure.map_apply hmeasproj hs]
      exact Measure.restrict_le_self _
    have hRuniv : R.real Set.univ = a := by
      rw [Measure.real, hR, Measure.map_apply hmeasproj MeasurableSet.univ]
      simp [ha]
    have hQR : Q.map pr = (P A)⁻¹ • R := by
      rw [hR]
      show Measure.map pr ((P A)⁻¹ • P.restrict A) = _
      rw [Measure.map_smul]
      exact hmeasproj.aemeasurable
    have hPuniv : (P.map pr).real Set.univ = 1 := by
      simp [Measure.real]
    have h1 : tvDist (P.map pr) R = 1 - a := by
      rw [tvDist_of_ge hRle, hPuniv, hRuniv]
    have hRle2 : R ≤ (P A)⁻¹ • R := by
      intro s
      simp only [smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 prob_le_one)
    have hfinQ : IsFiniteMeasure ((P A)⁻¹ • R) :=
      Measure.smul_finite R (ENNReal.inv_ne_top.2 hPA0)
    have h2 : tvDist R ((P A)⁻¹ • R) = 1 - a := by
      rw [tvDist_of_le hRle2, hRuniv]
      have : ((P A)⁻¹ • R).real Set.univ = a⁻¹ * a := by
        simp [Measure.real, hRuniv.symm, hPA, ENNReal.toReal_inv]
      rw [this, inv_mul_cancel₀ ha0.ne']
    have := tvDist_triangle (P.map pr) R (Q.map pr)
    rw [hQR] at this ⊢
    linarith
  have := tvDist_triangle (P.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
    (Q.map (fun Z (i : Fin k) => Z (Fin.castLE hk i))) (Measure.pi (fun _ : Fin k => ν))
  nlinarith

end CoulombCutoff
