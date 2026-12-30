module

public import ChaosF.Final.Proofs.SmcXF6
public import ChaosF.Final.Proofs.FinKL
public import ChaosF.Final.Proofs.TagCore
public import ChaosF.Barrier.ProbBase

/-! # Part F, flux correction (F6, marginal entropy and clause 1).

`smx_marg_kl`: the one-particle marginal of `F_N(t)` has relative entropy `<= C p / N` with respect to `f_t dz`
(from the entropy clause of `MainConclusion`, the marginal inequality `N klDiv(marginal_1, nu) <= klDiv(P, nu^N)`
and data processing for the identification `Fin 1 -> Phase = Phase`). Then clause 1 of `smx_F6Stmt`. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

lemma smx_hr (β : ℝ) {N : ℕ} (hN : 0 < N) : 0 < coreRadius β N := by
  unfold coreRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma smx_h0 {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) :
    (0 : ℝ) ∈ paddedWindow T pad :=
  ⟨by linarith [hf.pad_pos], by linarith [hf.pad_pos, hf.T_pos]⟩

lemma smx_htp {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : t ∈ paddedWindow T pad := by
  obtain ⟨h0, h1⟩ := ht
  have hT := hf.T_pos
  have hp := hf.pad_pos
  unfold paddedWindow
  constructor <;> linarith

lemma smx_prob (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (General.particleLaw (N := N) K f t) :=
  (smx_dens_of hK hf hN).2.1 t

lemma smx_exch (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (σ : Equiv.Perm (Fin N)) :
    (General.particleLaw (N := N) K f t).map (fun Z i => Z (σ i)) = General.particleLaw (N := N) K f t :=
  fin_exch hK.flow hN t σ

/-- The one-particle marginal entropy: `klDiv (firstMarginal) (f_t dz) <= C p / N`. -/
theorem smx_marg_kl (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : General.MainConclusion K T C c f N) :
    klDiv (General.firstMarginal (N := N) K f t (by omega))
      (volume.withDensity (fun z => ENNReal.ofReal (f t z))) ≤
      ENNReal.ofReal (C * likelihoodScale N / N) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hkN : 1 ≤ N := hN1
  haveI := smx_prob β hK hf hN1 ht
  haveI : IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (f t z))) :=
    fin_base_prob (fin_dens_chaos hf.toBaseData (smx_htp hf ht))
  have hs := CoulombCutoff.klDiv_marginal_mul_le (volume.withDensity (fun z => ENNReal.ofReal (f t z)))
    (n := N) (k := 1) (by omega) (General.particleLaw (N := N) K f t) (smx_exch β hK hf hN1 t) hkN
  have hPN : klDiv (General.particleLaw (N := N) K f t) (productLaw f t N) ≤
      ENNReal.ofReal (C * likelihoodScale N) := hM.2.2.1 t ht
  set ν := volume.withDensity (fun z => ENNReal.ofReal (f t z)) with hν
  set Q := (General.particleLaw (N := N) K f t).map (fun Z (i : Fin 1) => Z (Fin.castLE hkN i)) with hQ
  set e := MeasurableEquiv.funUnique (Fin 1) Phase with he
  have hcomp : General.firstMarginal (N := N) K f t hN0 = Q.map e := by
    rw [hQ, Measure.map_map e.measurable (Measurable.of_eval (fun i => measurable_pi_apply _))]
    rfl
  have hpi : (Measure.pi fun _ : Fin 1 => ν).map e = ν := (measurePreserving_funUnique ν (Fin 1)).map_eq
  have hX : klDiv (General.firstMarginal (N := N) K f t hN0) ν ≤ klDiv Q (Measure.pi fun _ : Fin 1 => ν) := by
    have h := InformationTheory.klDiv_map_le Q (Measure.pi fun _ : Fin 1 => ν) e.measurable
    rw [hpi, ← hcomp] at h
    exact h
  have hmul : (N : ℝ≥0∞) * klDiv (General.firstMarginal (N := N) K f t hN0) ν ≤
      ENNReal.ofReal (C * likelihoodScale N) := by
    have h2 : (N : ℝ≥0∞) * klDiv (General.firstMarginal (N := N) K f t hN0) ν ≤
        (N : ℝ≥0∞) * klDiv Q (Measure.pi fun _ : Fin 1 => ν) := by gcongr
    exact h2.trans (hs.trans hPN)
  calc klDiv (General.firstMarginal (N := N) K f t hN0) ν
      = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * klDiv (General.firstMarginal (N := N) K f t hN0) ν) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hN0.ne') (ENNReal.natCast_ne_top N), one_mul]
    _ ≤ (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal (C * likelihoodScale N) := by gcongr
    _ = ENNReal.ofReal (C * likelihoodScale N / N) := by
        rw [ENNReal.ofReal_div_of_pos hNr, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

/-- Clause 1 of `smx_F6Stmt`: the excess mass `int_{2 rho_t < rho_N} rho_N <= C p / N`. -/
theorem smx_F6_clause1 (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : General.MainConclusion K T C c f N) :
    ∫⁻ x in {x : Pos | 2 * smx_rhot f t x < smx_rhoN K f N hN t x}, smx_rhoN K f N hN t x ≤
      ENNReal.ofReal (6 * C * likelihoodScale N / N) := by
  haveI := smx_prob β hK hf (by omega : 1 ≤ N) ht
  haveI : IsFiniteMeasure (General.firstMarginal (N := N) K f t (by omega)) := by
    unfold General.firstMarginal; infer_instance
  have h1 := smx_F6_excess K T pad C₀ c₀ f hf N hN t ht (ENNReal.ofReal (C * likelihoodScale N / N))
    (hMarg := smx_marg_kl β hK hf hN ht hM)
  refine h1.trans (le_of_eq ?_)
  rw [show 6 * C * likelihoodScale N / N = 6 * (C * likelihoodScale N / N) by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

lemma smx_cont {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (htp : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => f t z) := by
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hmap : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨htp, mem_univ _⟩
  exact continuousOn_univ.1 (hc.comp (continuousOn_const.prodMk continuousOn_id) hmap)

lemma smx_meas_rhot {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) : Measurable (smx_rhot f t) := by
  have hcont := smx_cont hf (smx_htp hf ht)
  unfold smx_rhot
  exact ENNReal.measurable_ofReal.comp
    (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos)) hcont.measurable.stronglyMeasurable).measurable

/-- The uniform bound of the datum's density: `rho_t(x) <= C_0 int exp(-c_0 |v|) dv`. -/
lemma smx_rhot_le {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Pos) :
    smx_rhot f t x ≤ ENNReal.ofReal (C₀ * ∫ v : Pos, Real.exp (-c₀ * ‖v‖)) := by
  have htp := smx_htp hf ht
  unfold smx_rhot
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
lemma smx_ball_vol (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ 3 * (volume (Metric.closedBall (0 : Pos) 1)).toReal) := by
  rw [Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr 3), ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

/-- Splitting a ball integral: off the set `S` the integrand is at most `a`. -/
lemma smx_split_ball {g : Pos → ℝ≥0∞} {S B : Set Pos} (hS : MeasurableSet S) (hB : MeasurableSet B)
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

lemma smx_S_meas (K : Pos → Pos) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MeasurableSet {x : Pos | 2 * smx_rhot f t x < smx_rhoN K f N hN t x} :=
  measurableSet_lt (measurable_const.mul (smx_meas_rhot hf ht)) (Measure.measurable_rnDeriv _ _)

/-- Real algebra of clause 2: `C5 N^(3/2) (2 Cr r^3 K + D p / N) <= (2 Cr C5 K + C5 D)(1 + N^(1/2) p)`. -/
lemma smx_alg {N : ℕ} (hN : 2 ≤ N) {Cr C5 D K p : ℝ} (hCr : 0 ≤ Cr) (hC5 : 0 ≤ C5) (hD : 0 ≤ D)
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

/-- Clause 2 of `smx_F6Stmt`, from the local bound (F5) and the excess bound (clause 1). -/
theorem smx_F6_clause2 (K : Pos → Pos) {T pad C₀ c₀ C5 D Cr : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hCr : 0 ≤ Cr) (hρ : ∀ x, smx_rhot f t x ≤ ENNReal.ofReal Cr) (hD : 0 ≤ D) (hC5 : 0 ≤ C5)
    (hF5 : ∀ᵐ x ∂(volume : Measure Pos), smx_rhoN K f N hN t x ≤
        ENNReal.ofReal (C5 * (N : ℝ) ^ (3 / 2 : ℝ)) *
          ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), smx_rhoN K f N hN t z)
    (hS : ∫⁻ x in {x : Pos | 2 * smx_rhot f t x < smx_rhoN K f N hN t x}, smx_rhoN K f N hN t x ≤
      ENNReal.ofReal (D * likelihoodScale N / N)) :
    ∀ᵐ x ∂(volume : Measure Pos), smx_rhoN K f N hN t x ≤
      ENNReal.ofReal ((2 * Cr * C5 * (volume (Metric.closedBall (0 : Pos) 1)).toReal + C5 * D) *
        (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hK : 0 ≤ (volume (Metric.closedBall (0 : Pos) 1)).toReal := ENNReal.toReal_nonneg
  have hSm := smx_S_meas K hf hN ht
  have hr0 : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hN0.le _
  filter_upwards [hF5] with x hx
  refine hx.trans ?_
  have hpt : ∀ z, z ∉ {x : Pos | 2 * smx_rhot f t x < smx_rhoN K f N hN t x} →
      smx_rhoN K f N hN t z ≤ 2 * ENNReal.ofReal Cr := by
    intro z hz
    simp only [Set.mem_setOf_eq, not_lt] at hz
    exact hz.trans (by gcongr; exact hρ z)
  have hball := smx_split_ball (B := Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ)))) hSm
    measurableSet_closedBall hpt
  rw [smx_ball_vol x hr0] at hball
  have hsplit : ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), smx_rhoN K f N hN t z ≤
      2 * ENNReal.ofReal Cr * ENNReal.ofReal (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 *
        (volume (Metric.closedBall (0 : Pos) 1)).toReal) + ENNReal.ofReal (D * likelihoodScale N / N) :=
    hball.trans (add_le_add le_rfl hS)
  -- express everything as `ofReal` of a real number
  have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal Cr = ENNReal.ofReal (2 * Cr) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hQ : ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), smx_rhoN K f N hN t z ≤
      ENNReal.ofReal (2 * Cr * (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 *
        (volume (Metric.closedBall (0 : Pos) 1)).toReal) + D * likelihoodScale N / N) := by
    refine hsplit.trans ?_
    have h2Cr : (0 : ℝ) ≤ 2 * Cr := by linarith
    rw [e2, ← ENNReal.ofReal_mul h2Cr, ← ENNReal.ofReal_add (mul_nonneg h2Cr (mul_nonneg (pow_nonneg hr0 3) hK))
        (div_nonneg (mul_nonneg hD hp) hN0.le)]
  have hA : (0 : ℝ) ≤ C5 * (N : ℝ) ^ (3 / 2 : ℝ) := mul_nonneg hC5 (Real.rpow_nonneg hN0.le _)
  calc ENNReal.ofReal (C5 * (N : ℝ) ^ (3 / 2 : ℝ)) *
        ∫⁻ z in Metric.closedBall x ((N : ℝ) ^ (-(1 / 2 : ℝ))), smx_rhoN K f N hN t z
      ≤ ENNReal.ofReal (C5 * (N : ℝ) ^ (3 / 2 : ℝ)) * ENNReal.ofReal (2 * Cr *
          (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 * (volume (Metric.closedBall (0 : Pos) 1)).toReal) +
            D * likelihoodScale N / N) := by gcongr
    _ = ENNReal.ofReal ((C5 * (N : ℝ) ^ (3 / 2 : ℝ)) * (2 * Cr *
          (((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 * (volume (Metric.closedBall (0 : Pos) 1)).toReal) +
            D * likelihoodScale N / N)) := (ENNReal.ofReal_mul hA).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (smx_alg hN hCr hC5 hD hK hp)

/-- The conclusion of `smc_main` for the cores `K` with `smc_Core`: `MainConclusion` with some constants. -/
def smx_MainStmt (ζ : ℝ → ℝ) (β T pad C₀ c₀ C₁ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), smc_Core ζ β C₁ N K → General.MainConclusion K T C c f N

/-- F6 (`smx_F6Stmt`): the excess mass bound and the sup bound of the first marginal density. -/
theorem smx_F6_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad C₀ c₀ C₁ : ℝ) (hM : smx_MainStmt ζ β T pad C₀ c₀ C₁)
    (hF5 : smx_F5Stmt β T pad C₀ c₀ C₁) : smx_F6Stmt ζ β T pad C₀ c₀ C₁ := by
  obtain ⟨C, c, hC, -, hMf⟩ := hM
  obtain ⟨C5, hC5, hF5f⟩ := hF5
  have hI0 : 0 ≤ ∫ v : Pos, Real.exp (-c₀ * ‖v‖) := integral_nonneg fun v => (Real.exp_pos _).le
  set Kc : ℝ := (volume (Metric.closedBall (0 : Pos) 1)).toReal with hKdef
  set Cr : ℝ := max C₀ 0 * ∫ v : Pos, Real.exp (-c₀ * ‖v‖) with hCrdef
  have hCr0 : 0 ≤ Cr := mul_nonneg (le_max_right _ _) hI0
  refine ⟨max (6 * C) (2 * Cr * C5 * Kc + C5 * (6 * C)), lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro f hf N hN K hKc t ht
  have hK := smx_force_of_core ζ hζ β C₁ N (by omega) K hKc
  have hMN := hMf f hf N hN K hKc
  have hρ : ∀ x, smx_rhot f t x ≤ ENNReal.ofReal Cr := fun x =>
    (smx_rhot_le hf ht x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hI0))
  have h1 := smx_F6_clause1 β hK hf hN ht hMN
  have h2 := smx_F6_clause2 K hf hN ht hCr0 hρ (by linarith : (0 : ℝ) ≤ 6 * C) hC5.le
    (hF5f f hf N hN K hK t ht) h1
  have hp : 0 ≤ likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsp : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) hp
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.mono fun x hx => hx.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · have hM6 : 6 * C ≤ max (6 * C) (2 * Cr * C5 * Kc + C5 * (6 * C)) := le_max_left _ _
    gcongr
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

end ChaosF.Proofs.SmcX
