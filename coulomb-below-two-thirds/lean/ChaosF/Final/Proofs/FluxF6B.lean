module

public import ChaosF.Final.Proofs.FluxF6
public import ChaosF.Final.Proofs.FinKL
public import ChaosF.Final.Proofs.TagCore
public import ChaosF.Barrier.ProbBase

/-! # Part F, flux correction (F6, marginal entropy and clause 1).

`flx_marg_kl`: the one-particle marginal of `F_N(t)` has relative entropy `<= C p / N` with respect to `f_t dz`
(from the entropy clause of `MainConclusion`, the marginal inequality `N klDiv(marginal_1, nu) <= klDiv(P, nu^N)`
and data processing for the identification `Fin 1 -> Phase = Phase`). Then clause 1 of `flx_F6Stmt`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

lemma flx_hr (β : ℝ) {N : ℕ} (hN : 0 < N) : 0 < coreRadius β N := by
  unfold coreRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma flx_h0 {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) :
    (0 : ℝ) ∈ paddedWindow T pad :=
  ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩

lemma flx_htp {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : t ∈ paddedWindow T pad := by
  obtain ⟨h0, h1⟩ := ht
  have hT := hf.T_pos
  have hp := hf.pad_pos
  unfold paddedWindow
  constructor <;> linarith

lemma flx_prob_base (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (particleLaw (N := N) ζ β f t) :=
  (fin_density (tag_flowKernel ζ hζ (flx_hr β (by omega))) (fin_dens_chaos hf (flx_h0 hf)) hN).2.1 t

lemma flx_exch (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (σ : Equiv.Perm (Fin N)) :
    (particleLaw (N := N) ζ β f t).map (fun Z i => Z (σ i)) = particleLaw (N := N) ζ β f t :=
  fin_exch (tag_flowKernel ζ hζ (flx_hr β (by omega))) hN t σ

/-- The one-particle marginal entropy: `klDiv (firstMarginal) (f_t dz) <= C p / N`. -/
theorem flx_marg_kl_base (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : MainConclusion ζ β T C c f N) :
    klDiv (firstMarginal (N := N) ζ β f t (by omega))
      (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≤
      ENNReal.ofReal (C * likelihoodScale N / N) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hkN : 1 ≤ N := hN1
  haveI := flx_prob_base ζ hζ β hf hN1 ht
  haveI : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (f t z))) :=
    fin_base_prob (fin_dens_chaos hf (flx_htp hf ht))
  have hs := CoulombCutoff.klDiv_marginal_mul_le (volume.withDensity (fun z => ENNReal.ofReal (f t z)))
    (n := N) (k := 1) (by omega) (particleLaw (N := N) ζ β f t) (flx_exch ζ hζ β hf hN1 t) hkN
  have hPN : klDiv (particleLaw (N := N) ζ β f t) (productLaw f t N) ≤
      ENNReal.ofReal (C * likelihoodScale N) := hM.2.2.1 t ht
  set ν := volume.withDensity (fun z => ENNReal.ofReal (f t z)) with hν
  set Q := (particleLaw (N := N) ζ β f t).map (fun Z (i : Fin 1) => Z (Fin.castLE hkN i)) with hQ
  set e := MeasurableEquiv.funUnique (Fin 1) Phase with he
  have hcomp : firstMarginal (N := N) ζ β f t hN0 = Q.map e := by
    rw [hQ, Measure.map_map e.measurable (Measurable.of_eval (fun i => measurable_pi_apply _))]
    rfl
  have hpi : (Measure.pi fun _ : Fin 1 => ν).map e = ν := (measurePreserving_funUnique ν (Fin 1)).map_eq
  have hX : klDiv (firstMarginal (N := N) ζ β f t hN0) ν ≤ klDiv Q (Measure.pi fun _ : Fin 1 => ν) := by
    have h := InformationTheory.klDiv_map_le Q (Measure.pi fun _ : Fin 1 => ν) e.measurable
    rw [hpi, ← hcomp] at h
    exact h
  have hmul : (N : ℝ≥0∞) * klDiv (firstMarginal (N := N) ζ β f t hN0) ν ≤
      ENNReal.ofReal (C * likelihoodScale N) := by
    have h2 : (N : ℝ≥0∞) * klDiv (firstMarginal (N := N) ζ β f t hN0) ν ≤
        (N : ℝ≥0∞) * klDiv Q (Measure.pi fun _ : Fin 1 => ν) := by gcongr
    exact h2.trans (hs.trans hPN)
  calc klDiv (firstMarginal (N := N) ζ β f t hN0) ν
      = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * klDiv (firstMarginal (N := N) ζ β f t hN0) ν) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hN0.ne') (ENNReal.natCast_ne_top N), one_mul]
    _ ≤ (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (C * likelihoodScale N) := by gcongr
    _ = ENNReal.ofReal (C * likelihoodScale N / N) := by
        rw [ENNReal.ofReal_div_of_pos hNr, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

/-- Clause 1 of `flx_F6Stmt`: the excess mass `int_{2 rho_t < rho_N} rho_N <= C p / N`. -/
theorem flx_F6_clause1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : MainConclusion ζ β T C c f N) :
    ∫⁻ x in {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x}, flx_rhoN ζ β f N hN t x ≤
      ENNReal.ofReal (6 * C * likelihoodScale N / N) := by
  haveI := flx_prob_base ζ hζ β hf (by omega : 1 ≤ N) ht
  haveI : IsFiniteMeasure (firstMarginal (N := N) ζ β f t (by omega)) := by
    unfold firstMarginal; infer_instance
  have h1 := flx_F6_excess ζ β T pad C₀ c₀ f hf N hN t ht (ENNReal.ofReal (C * likelihoodScale N / N))
    (hMarg := flx_marg_kl_base ζ hζ β hf hN ht hM)
  refine h1.trans (le_of_eq ?_)
  rw [show 6 * C * likelihoodScale N / N = 6 * (C * likelihoodScale N / N) by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

lemma flx_cont {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) {t : ℝ}
    (htp : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => f t z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hmap : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨htp, mem_univ _⟩
  exact continuousOn_univ.1 (hc.comp (continuousOn_const.prodMk continuousOn_id) hmap)

lemma flx_meas_rhot {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Measurable (flx_rhot f t) := by
  have hcont := flx_cont hf (flx_htp hf ht)
  unfold flx_rhot
  exact ENNReal.measurable_ofReal.comp
    (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos)) hcont.measurable.stronglyMeasurable).measurable

/-- The uniform bound of the datum's density: `rho_t(x) <= C_0 int exp(-c_0 |v|) dv`. -/
lemma flx_rhot_le {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Pos) :
    flx_rhot f t x ≤ ENNReal.ofReal (C₀ * ∫ v : Pos, Real.exp (-c₀ * ‖v‖)) := by
  have htp := flx_htp hf ht
  unfold flx_rhot
  apply ENNReal.ofReal_le_ofReal
  have hI : Integrable (fun v : Pos => C₀ * Real.exp (-c₀ * ‖v‖)) volume :=
    (ChaosF.BarrierProofs.pb_exp_integrable hf.c_pos).const_mul C₀
  have hb : ∀ v : Pos, f t (x, v) ≤ C₀ * Real.exp (-c₀ * ‖v‖) := by
    intro v
    have h := hf.density_derivatives t htp (x, v) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t htp _).le] at h
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ hf.C_pos.le
    apply Real.exp_le_exp.2
    have := norm_nonneg x
    simp only
    nlinarith [hf.c_pos]
  calc ∫ v, f t (x, v) ≤ ∫ v, C₀ * Real.exp (-c₀ * ‖v‖) :=
        integral_mono_of_nonneg (ae_of_all _ (fun v => (hf.positive t htp _).le)) hI (ae_of_all _ hb)
    _ = C₀ * ∫ v : Pos, Real.exp (-c₀ * ‖v‖) := integral_const_mul _ _

/-- Volume of a closed ball in `Pos` (dimension 3). -/
lemma flx_ball_vol (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ 3 * (volume (Metric.closedBall (0 : Pos) 1)).toReal) := by
  rw [Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr 3), ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- Splitting a ball integral: off the set `S` the integrand is at most `a`. -/
lemma flx_split_ball {g : Pos → ℝ≥0∞} {S B : Set Pos} (hS : MeasurableSet S) (hB : MeasurableSet B)
    {a : ℝ≥0∞} (ha : ∀ z, z ∉ S → g z ≤ a) :
    ∫⁻ z in B, g z ≤ a * volume B + ∫⁻ z in S, g z := by
  have hpt : ∀ z, g z ≤ a + S.indicator g z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact le_add_left le_rfl
    · rw [Set.indicator_of_notMem hz]; simpa using ha z hz
  calc ∫⁻ z in B, g z ≤ ∫⁻ z in B, (a + S.indicator g z) := lintegral_mono hpt
    _ = a * volume B + ∫⁻ z in B, S.indicator g z := by
        rw [lintegral_add_left measurable_const, setLIntegral_const]
    _ ≤ a * volume B + ∫⁻ z in S, g z := by
        refine add_le_add le_rfl ?_
        rw [← lintegral_indicator hB, ← lintegral_indicator hS]
        exact lintegral_mono (fun z => Set.indicator_le_self B _ z)

lemma flx_S_meas (ζ : ℝ → ℝ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C₀ c₀ f)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasurableSet {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x} :=
  measurableSet_lt (measurable_const.mul (flx_meas_rhot hf ht)) (Measure.measurable_rnDeriv _ _)

/-- Real algebra of clause 2: `C5 N^(3/2) (2 Cr r^3 K + D p / N) <= (2 Cr C5 K + C5 D)(1 + N^(1/2) p)`. -/
lemma flx_alg {N : ℕ} (hN : 2 ≤ N) {Cr C5 D K p : ℝ} (hCr : 0 ≤ Cr) (hC5 : 0 ≤ C5) (hD : 0 ≤ D)
    (hK : 0 ≤ K) (hp : 0 ≤ p) :
    C5 * (N : ℝ) ^ (3 / 2 : ℝ) * (2 * Cr * (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 * K) + D * p / N) ≤
      (2 * Cr * C5 * K + C5 * D) * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * p) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hs : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt N := (Real.sqrt_eq_rpow _).symm
  have h32 : (N : ℝ) ^ (3 / 2 : ℝ) = N * Real.sqrt N := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hN0, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hr : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt N)⁻¹ := by
    rw [Real.rpow_neg hN0.le, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hspos : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  rw [hs, h32, hr]
  generalize Real.sqrt (N : ℝ) = s at hsq hspos ⊢
  rw [← hsq]
  have hid : C5 * (s * s * s) * (2 * Cr * ((s⁻¹) ^ 3 * K) + D * p / (s * s))
      = C5 * (2 * Cr * K + D * p * s) := by
    field_simp
  rw [hid]
  have hX : 0 ≤ s * p := mul_nonneg hspos.le hp
  nlinarith [mul_nonneg (mul_nonneg hCr hC5) hK, mul_nonneg (mul_nonneg hC5 hD) hX,
    mul_nonneg (mul_nonneg (mul_nonneg hCr hC5) hK) hX, mul_nonneg hC5 hD]

/-- Clause 2 of `flx_F6Stmt`, from the local bound (F5) and the excess bound (clause 1). -/
theorem flx_F6_clause2 (ζ : ℝ → ℝ) (β : ℝ) {T pad C₀ c₀ C5 D Cr : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hCr : 0 ≤ Cr) (hρ : ∀ x, flx_rhot f t x ≤ ENNReal.ofReal Cr) (hD : 0 ≤ D) (hC5 : 0 ≤ C5)
    (hF5 : ∀ᵐ x ∂(volume : Measure Pos), flx_rhoN ζ β f N hN t x ≤
        ENNReal.ofReal (C5 * (N : ℝ) ^ (3 / 2 : ℝ)) *
          ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), flx_rhoN ζ β f N hN t z)
    (hS : ∫⁻ x in {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x}, flx_rhoN ζ β f N hN t x ≤
      ENNReal.ofReal (D * likelihoodScale N / N)) :
    ∀ᵐ x ∂(volume : Measure Pos), flx_rhoN ζ β f N hN t x ≤
      ENNReal.ofReal ((2 * Cr * C5 * (volume (Metric.closedBall (0 : Pos) 1)).toReal + C5 * D) *
        (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hK : 0 ≤ (volume (Metric.closedBall (0 : Pos) 1)).toReal := ENNReal.toReal_nonneg
  have hSm := flx_S_meas ζ β hf hN ht
  have hr0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  filter_upwards [hF5] with x hx
  refine hx.trans ?_
  have hpt : ∀ z, z ∉ {x : Pos | 2 * flx_rhot f t x < flx_rhoN ζ β f N hN t x} →
      flx_rhoN ζ β f N hN t z ≤ 2 * ENNReal.ofReal Cr := by
    intro z hz
    simp only [Set.mem_setOf_eq, not_lt] at hz
    exact hz.trans (by gcongr; exact hρ z)
  have hball := flx_split_ball (B := Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ)))) hSm
    measurableSet_closedBall hpt
  rw [flx_ball_vol x hr0] at hball
  have hsplit : ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), flx_rhoN ζ β f N hN t z ≤
      2 * ENNReal.ofReal Cr * ENNReal.ofReal (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 *
        (volume (Metric.closedBall (0 : Pos) 1)).toReal) + ENNReal.ofReal (D * likelihoodScale N / N) :=
    hball.trans (add_le_add le_rfl hS)
  -- express everything as `ofReal` of a real number
  have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal Cr = ENNReal.ofReal (2 * Cr) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hQ : ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), flx_rhoN ζ β f N hN t z ≤
      ENNReal.ofReal (2 * Cr * (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 *
        (volume (Metric.closedBall (0 : Pos) 1)).toReal) + D * likelihoodScale N / N) := by
    refine hsplit.trans ?_
    have h2Cr : (0 : ℝ) ≤ 2 * Cr := by linarith
    rw [e2, ← ENNReal.ofReal_mul h2Cr, ← ENNReal.ofReal_add (mul_nonneg h2Cr (mul_nonneg (pow_nonneg hr0 3) hK))
        (div_nonneg (mul_nonneg hD hp) hN0.le)]
  have hA : (0 : ℝ) ≤ C5 * (N : ℝ) ^ (3 / 2 : ℝ) := mul_nonneg hC5 (Real.rpow_nonneg hN0.le _)
  calc ENNReal.ofReal (C5 * (N : ℝ) ^ (3 / 2 : ℝ)) *
        ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), flx_rhoN ζ β f N hN t z
      ≤ ENNReal.ofReal (C5 * (N : ℝ) ^ (3 / 2 : ℝ)) * ENNReal.ofReal (2 * Cr *
          (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 * (volume (Metric.closedBall (0 : Pos) 1)).toReal) +
            D * likelihoodScale N / N) := by gcongr
    _ = ENNReal.ofReal ((C5 * (N : ℝ) ^ (3 / 2 : ℝ)) * (2 * Cr *
          (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 * (volume (Metric.closedBall (0 : Pos) 1)).toReal) +
            D * likelihoodScale N / N)) := (ENNReal.ofReal_mul hA).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (flx_alg hN hCr hC5 hD hK hp)

/-- F6 (`flx_F6Stmt`): the excess mass bound and the sup bound of the first marginal density. -/
theorem flx_F6_proofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hM : flx_MainG ζ β T Cls) (hF5 : flx_F5StmtG ζ β T Cls) : flx_F6StmtG ζ β T Cls := by
  obtain ⟨C, c, hC, -, hMf⟩ := hM
  obtain ⟨C5, hC5, hF5f⟩ := hF5
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-c₀ * ‖v‖) := integral_nonneg fun v => (Real.exp_pos _).le
  set K : ℝ := (volume (Metric.closedBall (0 : Pos) 1)).toReal with hKdef
  set Cr : ℝ := max C₀ 0 * ∫ v : Pos, Real.exp (-c₀ * ‖v‖) with hCrdef
  have hCr0 : 0 ≤ Cr := mul_nonneg (le_max_right _ _) hI0
  refine ⟨max (6 * C) (2 * Cr * C5 * K + C5 * (6 * C)), lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro f hfC N hN t ht
  have hf := hCls f hfC
  have hMN := hMf f hfC N hN
  have hρ : ∀ x, flx_rhot f t x ≤ ENNReal.ofReal Cr := fun x =>
    (flx_rhot_le hf ht x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hI0))
  have h1 := flx_F6_clause1 ζ hζ β hf hN ht hMN
  have h2 := flx_F6_clause2 ζ β hf hN ht hCr0 hρ (by linarith : (0 : ℝ) ≤ 6 * C) hC5.le
    (hF5f f hfC N hN t ht) h1
  have hp : 0 ≤ likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsp : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hp
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.mono fun x hx => hx.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hM6 : 6 * C ≤ max (6 * C) (2 * Cr * C5 * K + C5 * (6 * C)) := le_max_left _ _
    gcongr
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- **F6** (`flx_F6Stmt`) from `flx_MainG` and `flx_F5StmtG` for a class `Cls`: corollary-form for `ChaosData` below. -/
theorem flx_F6_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hM : flx_Main ζ β T pad C₀ c₀) (hF5 : flx_F5Stmt ζ β T pad C₀ c₀) : flx_F6Stmt ζ β T pad C₀ c₀ :=
  (flx_F6Stmt_iff ζ β T pad C₀ c₀).2
    (flx_F6_proofG ζ hζ β hβ T pad C₀ c₀ (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
      ((flx_Main_iff ζ β T pad C₀ c₀).1 hM) ((flx_F5Stmt_iff ζ β T pad C₀ c₀).1 hF5))

/-- Corollary of `flx_prob_base` for `ChaosData` (used by modules outside the flux chain). -/
lemma flx_prob (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (particleLaw (N := N) ζ β f t) :=
  flx_prob_base (ζ := ζ) (hζ := hζ) (β := β) (T := T) (pad := pad) (C₀ := C₀) (c₀ := c₀) (f := f) (hf := hf.toBaseData) (N := N) (hN := hN) (t := t) (ht := ht)

/-- Corollary of `flx_marg_kl_base` for `ChaosData` (used by modules outside the flux chain). -/
theorem flx_marg_kl (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : MainConclusion ζ β T C c f N) :
    klDiv (firstMarginal (N := N) ζ β f t (by omega))
      (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≤
      ENNReal.ofReal (C * likelihoodScale N / N) :=
  flx_marg_kl_base (ζ := ζ) (hζ := hζ) (β := β) (T := T) (pad := pad) (C₀ := C₀) (c₀ := c₀) (C := C) (c := c) (f := f) (hf := hf.toBaseData) (N := N) (hN := hN) (t := t) (ht := ht) (hM := hM)

end ChaosF.Proofs
