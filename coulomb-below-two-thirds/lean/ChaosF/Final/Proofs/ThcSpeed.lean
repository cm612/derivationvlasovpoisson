module

public import ChaosF.Final.Proofs.ThcM
public import ChaosF.Final.Proofs.ThbC

/-! # Thermal part, item (6): the exceptional average speed.

For `ThermalData gamma T pad C c` the one-mark law `markLaw f t` has the exponential moment
`int exp((c/2)|v|) dmu_t <= K0` (`thc_expmom_bound`, from the density bound), uniformly in `t` and `f`.  Chernoff's bound for the
product law `productLaw f t N = pi (markLaw f t)` gives `P(meanspeed > V) <= exp(-N)` with `V` depending on `C, c` only
(`thc_chernoff`).  Since `p = N^(100315 eta) <= N^(1/2)`, `exp(-N) <= exp(-a p)` for `N >= a^2 + 1`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos
open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- The one-mark law of a thermal datum: exponential moment bound in lintegral form. -/
lemma thc_expmom_lint {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (hc : 0 < c) :
    ∫⁻ z, ENNReal.ofReal (Real.exp ((c / 2) * ‖z.2‖)) ∂(markLaw f t) ≤
      ENNReal.ofReal C * (∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-(c * ‖x‖)))) *
        (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-((c / 2) * ‖v‖)))) := by
  have hcont : Continuous (f t) :=
    hf.smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun z => ⟨ht, mem_univ _⟩)
  unfold markLaw CoulombCutoff.initialMeasure
  have hm1 : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) := hcont.measurable.ennreal_ofReal
  have hm2 : Measurable (fun z : Phase => ENNReal.ofReal (Real.exp ((c / 2) * ‖z.2‖))) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp continuous_snd))).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ (f := fun z : Phase => ENNReal.ofReal (f t z))
    (g := fun z : Phase => ENNReal.ofReal (Real.exp ((c / 2) * ‖z.2‖))) hm1.aemeasurable hm2.aemeasurable]
  have hpt : ∀ z : Phase, (ENNReal.ofReal (f t z) * ENNReal.ofReal (Real.exp ((c / 2) * ‖z.2‖))) ≤
      ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-(c * ‖z.1‖))) * ENNReal.ofReal (Real.exp (-((c / 2) * ‖z.2‖)))) := by
    intro z
    have hd := hf.density_derivatives t ht z 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hf.positive t ht z).le] at hd
    have he : Real.exp (-(c * ‖z.1‖)) * Real.exp (-((c / 2) * ‖z.2‖)) =
        Real.exp (-c * (‖z.1‖ + ‖z.2‖)) * Real.exp ((c / 2) * ‖z.2‖) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hreal : f t z * Real.exp ((c / 2) * ‖z.2‖) ≤
        C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-((c / 2) * ‖z.2‖))) := by
      rw [he]
      have hm := mul_le_mul_of_nonneg_right hd (Real.exp_pos ((c / 2) * ‖z.2‖)).le
      linarith [hm]
    calc ENNReal.ofReal (f t z) * ENNReal.ofReal (Real.exp ((c / 2) * ‖z.2‖))
        = ENNReal.ofReal (f t z * Real.exp ((c / 2) * ‖z.2‖)) :=
          (ENNReal.ofReal_mul (hf.positive t ht z).le).symm
      _ ≤ ENNReal.ofReal (C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-((c / 2) * ‖z.2‖)))) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-(c * ‖z.1‖))) *
            ENNReal.ofReal (Real.exp (-((c / 2) * ‖z.2‖)))) := by
          rw [ENNReal.ofReal_mul hf.C_pos.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hfm : Measurable (fun x : Pos => ENNReal.ofReal (Real.exp (-(c * ‖x‖)))) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_norm))).measurable.ennreal_ofReal
  have hgm : Measurable (fun v : Pos => ENNReal.ofReal (Real.exp (-((c / 2) * ‖v‖)))) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_norm))).measurable.ennreal_ofReal
  have hprod : ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c * ‖z.1‖))) * ENNReal.ofReal (Real.exp (-((c / 2) * ‖z.2‖)))
      = (∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-(c * ‖x‖)))) * ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-((c / 2) * ‖v‖))) := by
    rw [Measure.volume_eq_prod]
    exact lintegral_prod_mul hfm.aemeasurable hgm.aemeasurable
  have hmeasP : Measurable (fun z : Phase => ENNReal.ofReal (Real.exp (-(c * ‖z.1‖))) *
      ENNReal.ofReal (Real.exp (-((c / 2) * ‖z.2‖)))) :=
    (hfm.comp measurable_fst).mul (hgm.comp measurable_snd)
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ hmeasP, hprod, mul_assoc]


/-- The exponential moment constant `K0 = C A B` (independent of `f` and `t`), `A, B` the one-dimensional integrals. -/
noncomputable def thc_K0 (C c : ℝ) : ℝ :=
  C * (∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-(c * ‖x‖)))).toReal *
    (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-((c / 2) * ‖v‖)))).toReal

lemma thc_A_lt_top {c : ℝ} (hc : 0 < c) : (∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-(c * ‖x‖)))) < ⊤ :=
  (CoulombCutoff.integrable_exp_neg_const_mul_norm hc).lintegral_lt_top

lemma thc_B_lt_top {c : ℝ} (hc : 0 < c) :
    (∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-((c / 2) * ‖v‖)))) < ⊤ :=
  (CoulombCutoff.integrable_exp_neg_const_mul_norm (half_pos hc)).lintegral_lt_top

/-- The exponential moment of the one-mark law is integrable. -/
lemma thc_expmom_int {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (hc : 0 < c) :
    Integrable (fun z : Phase => Real.exp ((c / 2) * ‖z.2‖)) (markLaw f t) := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp continuous_snd))).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have he : ∀ z : Phase, ‖Real.exp ((c / 2) * ‖z.2‖)‖ₑ = ENNReal.ofReal (Real.exp ((c / 2) * ‖z.2‖)) :=
    fun z => Real.eNorm_eq_ofReal (Real.exp_pos _).le
  simp only [he]
  exact lt_of_le_of_lt (thc_expmom_lint hf ht hc)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (thc_A_lt_top hc)) (thc_B_lt_top hc))

/-- The exponential moment of the one-mark law is bounded by `K0`, uniformly in `t` and `f`. -/
lemma thc_expmom_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (hc : 0 < c) :
    ∫ z, Real.exp ((c / 2) * ‖z.2‖) ∂(markLaw f t) ≤ thc_K0 C c := by
  have hcont : Continuous (fun z : Phase => Real.exp ((c / 2) * ‖z.2‖)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.comp continuous_snd))
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)
    hcont.aestronglyMeasurable]
  apply ENNReal.toReal_le_of_le_ofReal
  · unfold thc_K0
    exact mul_nonneg (mul_nonneg hf.C_pos.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · refine (thc_expmom_lint hf ht hc).trans (le_of_eq ?_)
    unfold thc_K0
    have hA := (thc_A_lt_top hc).ne
    have hB := (thc_B_lt_top hc).ne
    rw [ENNReal.ofReal_mul (mul_nonneg hf.C_pos.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul hf.C_pos.le,
      ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hB]

/-- `exp(N x) = exp(x)^N`. -/
lemma thc_exp_nat (x : ℝ) (N : ℕ) : Real.exp (N * x) = Real.exp x ^ N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih, pow_succ]

/-- Chernoff bound for the average speed of the product law, with the level `V` fixed by `(c/2) V = log K0 + 1`. -/
lemma thc_chernoff {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) (hc : 0 < c)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {N : ℕ} (hN : 1 ≤ N) {V : ℝ}
    (hV : (c / 2) * V = Real.log (max (thc_K0 C c) 1) + 1) :
    (productLaw f t N {Z : Config N | V < thc_meanspeed Z}).toReal ≤ Real.exp (-(N : ℝ)) := by
  set K := max (thc_K0 C c) 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKpos : 0 < K := by linarith
  have hmK : ∫ z, Real.exp ((c / 2) * ‖z.2‖) ∂(markLaw f t) ≤ K := (thc_expmom_bound hf ht hc).trans (le_max_left _ _)
  have hmin := thb_markLaw_prob hf.toDensData ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hprodeq : ∀ Z : Config N, Real.exp ((c / 2) * ∑ i, ‖(Z i).2‖) = ∏ i, Real.exp ((c / 2) * ‖(Z i).2‖) :=
    fun Z => by rw [Finset.mul_sum, Real.exp_sum]
  have hIntg : Integrable (fun Z : Config N => Real.exp ((c / 2) * ∑ i, ‖(Z i).2‖))
      (Measure.pi (fun _ : Fin N => markLaw f t)) := by
    have h := Integrable.fintype_prod (fun _ : Fin N => thc_expmom_int hf ht hc)
    simpa only [hprodeq] using h
  have hint : ∫ Z : Config N, Real.exp ((c / 2) * ∑ i, ‖(Z i).2‖) ∂(Measure.pi (fun _ : Fin N => markLaw f t))
      = (∫ z, Real.exp ((c / 2) * ‖z.2‖) ∂(markLaw f t)) ^ N := by
    simp only [hprodeq]
    rw [integral_fintype_prod_eq_prod (fun _ : Fin N => fun z : Phase => Real.exp ((c / 2) * ‖z.2‖))]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  set ε : ℝ := Real.exp ((c / 2) * N * V) with hε
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi (fun _ : Fin N => markLaw f t))
    (Filter.Eventually.of_forall fun Z => (Real.exp_pos _).le) hIntg ε
  have hsub : {Z : Config N | V < thc_meanspeed Z} ⊆
      {Z : Config N | ε ≤ Real.exp ((c / 2) * ∑ i, ‖(Z i).2‖)} := by
    intro Z hZ
    have hlt : (N : ℝ) * V < ∑ i, ‖(Z i).2‖ := by
      unfold thc_meanspeed at hZ
      have := mul_lt_mul_of_pos_left hZ hNpos
      rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
    show ε ≤ Real.exp ((c / 2) * ∑ i, ‖(Z i).2‖)
    refine Real.exp_le_exp.2 ?_
    rw [show c / 2 * (N : ℝ) * V = c / 2 * ((N : ℝ) * V) by ring]
    exact mul_le_mul_of_nonneg_left hlt.le (half_pos hc).le
  have hP : (productLaw f t N {Z : Config N | V < thc_meanspeed Z}).toReal ≤
      ((Measure.pi (fun _ : Fin N => markLaw f t)) {Z : Config N | ε ≤ Real.exp ((c / 2) * ∑ i, ‖(Z i).2‖)}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hPK : ε * (productLaw f t N {Z : Config N | V < thc_meanspeed Z}).toReal ≤ K ^ N := by
    have h1 := mul_le_mul_of_nonneg_left hP hε0
    have h2 : ∫ Z : Config N, Real.exp ((c / 2) * ∑ i, ‖(Z i).2‖) ∂(Measure.pi (fun _ : Fin N => markLaw f t)) ≤ K ^ N := by
      rw [hint]
      exact pow_le_pow_left₀ (integral_nonneg fun z => (Real.exp_pos _).le) hmK N
    exact (h1.trans hmark).trans h2
  have hεK : ε = (K * Real.exp 1) ^ N := by
    rw [hε, show (c / 2) * (N : ℝ) * V = N * ((c / 2) * V) by ring, hV, thc_exp_nat, Real.exp_add,
      Real.exp_log hKpos, mul_pow]
  rw [hεK] at hPK
  have hKN : 0 < K ^ N := pow_pos hKpos N
  have hPK' : K ^ N * Real.exp 1 ^ N * (productLaw f t N {Z : Config N | V < thc_meanspeed Z}).toReal ≤ K ^ N := by
    rw [mul_pow] at hPK
    exact hPK
  have hmul : K ^ N * (Real.exp 1 ^ N * (productLaw f t N {Z : Config N | V < thc_meanspeed Z}).toReal) ≤ K ^ N * 1 := by
    rw [mul_one, ← mul_assoc]
    exact hPK'
  have h3 := le_of_mul_le_mul_left hmul hKN
  have hinv : Real.exp (-1) ^ N * Real.exp 1 ^ N = 1 := by
    rw [← mul_pow, ← Real.exp_add]; norm_num
  calc (productLaw f t N {Z : Config N | V < thc_meanspeed Z}).toReal
      = Real.exp (-1) ^ N * (Real.exp 1 ^ N * (productLaw f t N {Z : Config N | V < thc_meanspeed Z}).toReal) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ Real.exp (-1) ^ N * 1 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (Real.exp_pos _).le _)
    _ = Real.exp (N * (-1)) := by rw [mul_one, thc_exp_nat]
    _ = Real.exp (-(N : ℝ)) := by congr 1; ring


/-- Item (6): the exceptional average speed. For every `a > 0`, `P(meanspeed > V) <= exp(-a p)` for `N` large,
uniformly in the thermal datum and in `t in [0,T]`; `V` depends on `C, c` only. -/
theorem thc_speed_tail (γ T pad C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ V : ℝ, 0 < V ∧ ∀ a : ℝ, 0 < a → ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc (0 : ℝ) T,
        productLaw f t N {Z : Config N | V < thc_meanspeed Z} ≤
          ENNReal.ofReal (Real.exp (-(a * likelihoodScale N))) := by
  have hK1 : 1 ≤ max (thc_K0 C c) 1 := le_max_right _ _
  have hL : 0 ≤ Real.log (max (thc_K0 C c) 1) := Real.log_nonneg hK1
  refine ⟨(Real.log (max (thc_K0 C c) 1) + 1) / (c / 2), div_pos (by linarith) (half_pos hc),
    fun a ha => ⟨⌈a ^ 2⌉₊ + 1, fun f hf N hN t ht => ?_⟩⟩
  have hV : (c / 2) * ((Real.log (max (thc_K0 C c) 1) + 1) / (c / 2)) =
      Real.log (max (thc_K0 C c) 1) + 1 := by
    field_simp
  have hN1 : 1 ≤ N := by omega
  have htw : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hch := thc_chernoff hf hc htw hN1 hV
  have hNa : a ^ 2 ≤ (N : ℝ) := by
    have h1 : ((⌈a ^ 2⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast (show ⌈a ^ 2⌉₊ ≤ N by omega)
    have h2 := Nat.le_ceil (a ^ 2)
    linarith
  have hp : likelihoodScale N ≤ Real.sqrt N := by
    unfold likelihoodScale eta
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by norm_num)
  have hsq : a * Real.sqrt N ≤ N := by
    have ha' : a ≤ Real.sqrt N := le_trans (le_abs_self a) (Real.abs_le_sqrt hNa)
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_right ha' (Real.sqrt_nonneg (N : ℝ))
    linarith
  have hap : a * likelihoodScale N ≤ N := le_trans (mul_le_mul_of_nonneg_left hp ha.le) hsq
  have hexp : Real.exp (-(N : ℝ)) ≤ Real.exp (-(a * likelihoodScale N)) :=
    Real.exp_le_exp.2 (by linarith)
  haveI := thb_markLaw_prob hf.toDensData htw
  haveI : IsFiniteMeasure (productLaw f t N) := by
    show IsFiniteMeasure (Measure.pi (fun _ : Fin N => markLaw f t))
    infer_instance
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le]
  exact le_trans hch hexp

end ChaosF
