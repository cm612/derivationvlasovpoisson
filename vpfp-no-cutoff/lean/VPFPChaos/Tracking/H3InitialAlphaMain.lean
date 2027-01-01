module

public import VPFPChaos.Tracking.H3.H3InitialZeroMain
public import VPFPChaos.Tracking.H3.H3InitialZeroMeasure
public import VPFPChaos.Tracking.H3.H3InitialZeroAux
public import VPFPChaos.Tracking.H3.ANorm
public import VPFPChaos.Tracking.H3InitialAlpha
public import VPFPChaos.Tracking.H3InitialAlphaMajorant
public import VPFPChaos.Tracking.MeasureRnDeriv

/-!
# Block H3: the initial bound at the two nonzero allowed values of `α`

Combining `trkH3_hk_zero_alpha_le` with the `α = 0` retained-set density
estimate of `H3InitialZeroMeasure` and the product majorant of
`H3InitialAlphaMajorant` proves the H3 initial bound for `α = ± a²` under the
single uniform backward-test estimate `|u 0 z - mfun t| ≤ K a`.  The constant
depends on `K` but not on `N, ν, k, q, λ, Z`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

variable {C₀' : ℝ}

set_option maxHeartbeats 800000 in
/-- **H3 initial bound at `α = ± a²` modulo the uniform backward bound.** -/
theorem trkH3_initial_alpha_q4
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    (M0 : ℝ) (hM0 : 0 < M0)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b →
      ∀ (L0 : ℝ), 2 * b + 1 < L0 →
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
      ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) → (n : ℝ) ≤ (N : ℝ) →
      ∀ Z : Config n × Noise n → ℝ → Config n,
        (∀ᵐ ω ∂(sampleLaw n fIn W), Interface.trkH3_IsSolN N ν T ω.1 ω.2 (Z ω)) →
      ∀ (q : ℕ), 4 ≤ q → q = Interface.trkH3_q N →
      ∀ (lam : ℝ → ℝ), (∀ s ∈ Icc (0 : ℝ) T, 0 < lam s) →
      lam 0 < min (κ / 2) (1 / 2) →
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) T →
      ∀ (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos),
        Interface.trkH3_Backward ν t E u Gfun →
      ∀ (y0 : Pos) (jc0 : Fin 3) (mfun : ℝ → ℝ),
        (∀ z : Phase, u t z = Interface.trkH3_Ja φ (Interface.trkH3_a N) y0 z.1 jc0) →
        (∀ r ∈ Icc (0 : ℝ) T, mfun r = Interface.trkH3_m φ (Interface.trkH3_a N) fIn W γ r y0 jc0) →
      (∀ z : Phase, |u 0 z - mfun t| ≤ K * Interface.trkH3_a N) →
      ∀ (k : ℕ) (hk : k ≤ n) (α : ℝ),
        (α = (Interface.trkH3_a N) ^ 2 ∨ α = -((Interface.trkH3_a N) ^ 2)) →
        Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
          C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / Interface.trkH3_a N) := by
  classical
  let Cinit : ℝ := Real.exp M0 * max 1 C0 * max 1 (trkH3_init0_Xint m * trkH3_init0_Vint κ)
  let C : ℝ := max Cinit (K + 1)
  have hCinit_pos : 0 < Cinit := by
    have h1 : 0 < max 1 C0 := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h2 : 0 < max 1 (trkH3_init0_Xint m * trkH3_init0_Vint κ) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    exact mul_pos (mul_pos (Real.exp_pos M0) h1) h2
  have hCpos : 0 < C := lt_of_lt_of_le hCinit_pos (le_max_left _ _)
  have hC_ge_init : Cinit ≤ C := le_max_left _ _
  have hC_ge_K : K ≤ C := by
    have : K ≤ K + 1 := by linarith
    exact this.trans (le_max_right _ _)
  have hC_ge_one : (1 : ℝ) ≤ C := by
    have : (1 : ℝ) ≤ K + 1 := by linarith
    exact this.trans (le_max_right _ _)
  refine ⟨C, hCpos, ?_⟩
  intro b hb L0 hL0 N ν hN hrange fIn W E γ hD n hnlo hnhi Z hZ q hq4 hqeq
      lam hlam hlam0 t ht u Gfun hB y0 jc0 mfun hu hmf hbound k hk α hα
  set a : ℝ := Interface.trkH3_a N with hadef
  have ha : 0 < a := by rw [hadef]; exact trkH3_a_pos hN
  have hq1 : 1 ≤ q := by omega
  have hq_ne : q ≠ 0 := by omega
  have hC0pos : 0 < C0 := trkH3_init0_C0_pos hD
  have hC0nn : 0 ≤ C0 := hC0pos.le
  have hlam_nn : 0 ≤ lam 0 := (hlam 0 ⟨le_rfl, hT.le⟩).le
  have hlam_pos : 0 < lam 0 := hlam 0 ⟨le_rfl, hT.le⟩
  have hlam_lt_half : lam 0 < 1 / 2 := lt_of_lt_of_le hlam0 (min_le_right _ _)
  have hm0 : 0 < m := by linarith
  -- uniform bound on the backward test minus its mean
  let B : ℝ := K * a
  have hB_nn : 0 ≤ B := mul_nonneg hK ha.le
  have hboundB : ∀ z : Phase, |u 0 z - mfun t| ≤ B := fun z => hbound z
  -- comparison of the two weighted marginals
  let hν0 : Measure (Fin k → Phase) :=
    Interface.trkH3_hk φ m N b M0 T E k hk 0 u Gfun mfun fIn W Z t 0
  let hνα : Measure (Fin k → Phase) :=
    Interface.trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0
  let r : ℝ := Real.exp (|α| * (N : ℝ) * B)
  let rE : ℝ≥0∞ := ENNReal.ofReal r
  have hrpos : 0 < r := Real.exp_pos _
  have hr_nn : 0 ≤ r := hrpos.le
  have hrE_ne0 : rE ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hrpos
  have hrE_ne_top : rE ≠ ⊤ := ENNReal.ofReal_ne_top
  have hαle : hνα ≤ rE • hν0 :=
    trkH3_hk_zero_alpha_le T C0 m κ ν hT φ b M0 N hN fIn W E γ hD n hnhi
      Z hZ k hk α u Gfun mfun t hB_nn hboundB
  have h0info := trkH3_init0_hk_density_le T C0 m κ ν hT φ b M0 N hN fIn W E γ hD
    n hnlo hnhi Z hZ k hk u Gfun mfun t
  haveI hFin0 : IsFiniteMeasure hν0 := h0info.1
  haveI hFinα : IsFiniteMeasure hνα := by
    refine ⟨?_⟩
    have hle := hαle Set.univ
    have hlt : (rE • hν0) Set.univ < ⊤ := by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hrE_ne_top) (measure_lt_top hν0 Set.univ)
    exact lt_of_le_of_lt hle hlt
  have hrn_le := trkH3_rnDeriv_le_of_le_sigma (μ := hνα) (ν := hν0)
    (κ := (volume : Measure (Fin k → Phase))) hrE_ne0 hrE_ne_top hαle
  let S : Set (Fin k → Phase) :=
    {z | trkH3_init0_retainedOK N M0 (fun i => (z i).1)}
  let G : (Fin k → Phase) → ℝ := fun z =>
    if z ∈ S then ∏ i : Fin k, fIn (z i) else 0
  have hG_nn : ∀ z, 0 ≤ G z := by
    intro z
    by_cases hz : z ∈ S
    · simp only [G, hz, if_true]
      exact Finset.prod_nonneg fun i _ => hD.nonneg (z i)
    · simp [G, hz]
  have h0_le_G : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      hν0.rnDeriv volume z ≤ ENNReal.ofReal (G z) := by
    filter_upwards [h0info.2] with z hz
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS] at hz
      have hprod : (∏ i : Fin k, ENNReal.ofReal (fIn (z i))) =
          ENNReal.ofReal (∏ i : Fin k, fIn (z i)) := by
        simpa using (ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
          (f := fun i : Fin k => fIn (z i)) (fun i _ => hD.nonneg (z i))).symm
      simpa [G, hzS, hprod] using hz
    · rw [Set.indicator_of_notMem hzS] at hz
      simpa [G, hzS] using hz
  have hα_le_G : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      hνα.rnDeriv volume z ≤ ENNReal.ofReal (r * G z) := by
    filter_upwards [hrn_le, h0_le_G] with z hz1 hz2
    calc hνα.rnDeriv volume z ≤ rE * hν0.rnDeriv volume z := hz1
      _ ≤ rE * ENNReal.ofReal (G z) :=
          mul_le_mul_of_nonneg_left hz2 bot_le
      _ = ENNReal.ofReal (r * G z) := by
          rw [ENNReal.ofReal_mul hr_nn]
  have hdensα_le_G : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 z ≤ r * G z := by
    filter_upwards [hα_le_G] with z hz
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz
    rwa [ENNReal.toReal_ofReal (mul_nonneg hr_nn (hG_nn z))] at hto
  let gα : (Fin k → Phase) → ℝ := fun z =>
    (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
      Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 z) ^ q *
      Interface.trkH3_Wcal m q k z
  have hWcal_nn : ∀ z : Fin k → Phase, 0 ≤ Interface.trkH3_Wcal m q k z := by
    intro z
    unfold Interface.trkH3_Wcal
    exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (by positivity) _
  have hF_nn : ∀ z : Fin k → Phase, 0 ≤ trkH3_init0_F fIn m (lam 0) q M0 k z := by
    intro z
    unfold trkH3_init0_F
    refine mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ => ?_)
    unfold trkH3_init0_h1
    have hA : 0 ≤ Real.exp ((q : ℝ) * lam 0 * ‖(z i).2‖ ^ 2) := (Real.exp_pos _).le
    have hBq : 0 ≤ (fIn (z i)) ^ q := pow_nonneg (hD.nonneg _) q
    have hCw : 0 ≤ (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg (mul_nonneg hA hBq) hCw
  have hgα_nn : ∀ z : Fin k → Phase, 0 ≤ gα z := by
    intro z
    have hhd : 0 ≤ Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
        fIn W Z t 0 z := ENNReal.toReal_nonneg
    have hexp : 0 ≤ Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
        Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 z :=
      mul_nonneg (Real.exp_pos _).le hhd
    exact mul_nonneg (pow_nonneg hexp q) (hWcal_nn z)
  have hgα_le : gα ≤ᵐ[volume] fun z => r ^ q * trkH3_init0_F fIn m (lam 0) q M0 k z := by
    filter_upwards [hdensα_le_G] with z hz
    by_cases hzS : z ∈ S
    · have hGz : G z = ∏ i : Fin k, fIn (z i) := by simp [G, hzS]
      have hhd_nn : 0 ≤ Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
          fIn W Z t 0 z := ENNReal.toReal_nonneg
      have hstep1 : Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
            Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 z ≤
          r * (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
            ∏ i : Fin k, fIn (z i)) := by
        calc Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
              Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 z
            ≤ Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
                (r * ∏ i : Fin k, fIn (z i)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              rw [← hGz]
              exact hz
          _ = r * (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
                ∏ i : Fin k, fIn (z i)) := by ring
      have hpow := pow_le_pow_left₀
        (mul_nonneg (Real.exp_pos _).le hhd_nn) hstep1 q
      have hmaj := trkH3_init0_majorant_le_F (m := m) (q := q) φ hφ hN hM0 hD.nonneg hlam_nn hlam_lt_half hzS
      calc gα z = (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
            Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun fIn W Z t 0 z) ^ q *
              Interface.trkH3_Wcal m q k z := rfl
        _ ≤ (r * (Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
              ∏ i : Fin k, fIn (z i))) ^ q * Interface.trkH3_Wcal m q k z :=
            mul_le_mul_of_nonneg_right hpow (hWcal_nn z)
        _ = r ^ q * ((Real.exp (lam 0 * Interface.trkH3_Hk φ N k z) *
              ∏ i : Fin k, fIn (z i)) ^ q * Interface.trkH3_Wcal m q k z) := by
            rw [mul_pow]; ring
        _ ≤ r ^ q * trkH3_init0_F fIn m (lam 0) q M0 k z :=
            mul_le_mul_of_nonneg_left hmaj (pow_nonneg hr_nn q)
    · have hGz : G z = 0 := by simp [G, hzS]
      have hhd0 : Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
          fIn W Z t 0 z = 0 := by
        have hle0 : Interface.trkH3_hdens φ m N b M0 T E k hk α u Gfun mfun
            fIn W Z t 0 z ≤ 0 := by
          have := hz
          rw [hGz, mul_zero] at this
          exact this
        exact le_antisymm hle0 ENNReal.toReal_nonneg
      have hzero : gα z = 0 := by
        simp only [gα, hhd0, mul_zero, zero_pow hq_ne, zero_mul]
      rw [hzero]
      exact mul_nonneg (pow_nonneg hr_nn q) (hF_nn z)
  -- integrability and integral bound of the majorant
  have hh1_meas : Measurable (trkH3_init0_h1 fIn m (lam 0) q) := by
    have hE : Measurable (fun x : Phase => Real.exp ((q : ℝ) * lam 0 * ‖x.2‖ ^ 2)) :=
      Real.measurable_exp.comp (by fun_prop)
    have hFq : Measurable (fun x : Phase => (fIn x) ^ q) := hD.measurable.pow_const q
    have hexp_nonneg : 0 ≤ m * ((q : ℝ) - 1) / 2 := by
      have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      nlinarith
    have hW : Measurable (fun x : Phase =>
        (1 + ‖x.1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)) :=
      (Real.continuous_rpow_const (q := m * ((q : ℝ) - 1) / 2) hexp_nonneg).measurable.comp
        (by fun_prop)
    exact (hE.mul hFq).mul hW
  have hF_meas : Measurable (trkH3_init0_F fIn m (lam 0) q M0 k) := by
    unfold trkH3_init0_F
    exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
      hh1_meas.comp (measurable_pi_apply i))
  have hF_lin := trkH3_init0_F_lintegral_le hC0nn hm hκ hq4 hlam_pos hlam0
    hD.measurable hD.nonneg hD.bound M0 k
  have hF_int : Integrable (trkH3_init0_F fIn m (lam 0) q M0 k) volume := by
    refine (lintegral_ofReal_ne_top_iff_integrable hF_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hF_nn)).mp ?_
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF_lin
  have hBbig_nn : 0 ≤ Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
      (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k := by
    have hX := trkH3_init0_Xint_nonneg m
    have hV := trkH3_init0_Vint_nonneg κ
    have hB1 : 0 ≤ C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ :=
      mul_nonneg (mul_nonneg (pow_nonneg hC0nn q) hX) hV
    exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hB1 k)
  have hF_int_le : ∫ z : Fin k → Phase, trkH3_init0_F fIn m (lam 0) q M0 k z ∂volume ≤
      Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k := by
    have hEq := ofReal_integral_eq_lintegral_ofReal hF_int
      (Filter.Eventually.of_forall hF_nn)
    rw [← hEq] at hF_lin
    exact (ENNReal.ofReal_le_ofReal_iff hBbig_nn).mp hF_lin
  have hF_const_int : Integrable
      (fun z : Fin k → Phase => r ^ q * trkH3_init0_F fIn m (lam 0) q M0 k z) volume :=
    hF_int.const_mul (r ^ q)
  have hInt_gα_le : ∫ z : Fin k → Phase, gα z ∂volume ≤
      r ^ q * (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k) := by
    have hmono := integral_mono_of_nonneg (f := gα)
      (g := fun z : Fin k → Phase => r ^ q * trkH3_init0_F fIn m (lam 0) q M0 k z)
      (Filter.Eventually.of_forall hgα_nn) hF_const_int hgα_le
    calc ∫ z : Fin k → Phase, gα z ∂volume
        ≤ ∫ z : Fin k → Phase, r ^ q * trkH3_init0_F fIn m (lam 0) q M0 k z ∂volume := hmono
      _ = r ^ q * ∫ z : Fin k → Phase, trkH3_init0_F fIn m (lam 0) q M0 k z ∂volume :=
          integral_const_mul (r ^ q) _
      _ ≤ r ^ q * (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
            (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k) :=
          mul_le_mul_of_nonneg_left hF_int_le (pow_nonneg hr_nn q)
  have hY_eq : Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 =
      (∫ z : Fin k → Phase, gα z ∂volume) ^ (1 / (q : ℝ) : ℝ) := rfl
  have hInt_nn : 0 ≤ ∫ z : Fin k → Phase, gα z ∂volume := integral_nonneg hgα_nn
  have hYpow : (Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0) ^ q =
      ∫ z : Fin k → Phase, gα z ∂volume := by
    rw [hY_eq, one_div]
    exact Real.rpow_inv_natCast_pow hInt_nn hq_ne
  have hBbig_le := trkH3_init0_Bbig_le_Cinit C0 m κ M0 hC0nn hq1 k
  have hBbig_le_C : Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
        (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k ≤ (C ^ k) ^ q := by
    have hCinit_eq : trkH3_init0_Cinit C0 m κ M0 = Cinit := rfl
    rw [hCinit_eq] at hBbig_le
    have hpow1 : Cinit ^ k ≤ C ^ k := pow_le_pow_left₀ hCinit_pos.le hC_ge_init k
    have hpow2 : (Cinit ^ k) ^ q ≤ (C ^ k) ^ q :=
      pow_le_pow_left₀ (pow_nonneg hCinit_pos.le k) hpow1 q
    exact hBbig_le.trans hpow2
  have hYq_le : (Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0) ^ q ≤
      (r * C ^ k) ^ q := by
    rw [hYpow]
    have h2 : r ^ q * (Real.exp ((q : ℝ) * M0 * (k : ℝ)) *
          (C0 ^ q * trkH3_init0_Xint m * trkH3_init0_Vint κ) ^ k) ≤
        r ^ q * (C ^ k) ^ q :=
      mul_le_mul_of_nonneg_left hBbig_le_C (pow_nonneg hr_nn q)
    have h3 : r ^ q * (C ^ k) ^ q = (r * C ^ k) ^ q := by rw [mul_pow]
    exact hInt_gα_le.trans (h2.trans_eq h3)
  have hY_le : Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0 ≤
      r * C ^ k :=
    le_of_pow_le_pow_left₀ hq_ne (mul_nonneg hr_nn (pow_nonneg hCpos.le k)) hYq_le
  have hα_abs : |α| = a ^ 2 := by
    rcases hα with h | h
    · rw [h]; exact abs_of_nonneg (sq_nonneg a)
    · rw [h, abs_neg]; exact abs_of_nonneg (sq_nonneg a)
  have hα_sq_div : α ^ 2 / a = a ^ 3 := by
    rcases hα with h | h
    · rw [h]; field_simp [ha.ne']
    · rw [h]; field_simp [ha.ne']
  have hrexp : |α| * (N : ℝ) * B = K * (N : ℝ) * (α ^ 2 / a) := by
    simp only [B, hα_abs, hα_sq_div]
    field_simp [ha.ne']
  have hr_le_exp : r ≤ Real.exp (C * (N : ℝ) * α ^ 2 / a) := by
    unfold r
    rw [hrexp]
    refine Real.exp_le_exp.mpr ?_
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hα2a_nonneg : 0 ≤ α ^ 2 / a := by rw [hα_sq_div]; positivity
    have hcoef : K * (N : ℝ) ≤ C * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hC_ge_K hN0
    calc K * (N : ℝ) * (α ^ 2 / a)
        ≤ C * (N : ℝ) * (α ^ 2 / a) :=
          mul_le_mul_of_nonneg_right hcoef hα2a_nonneg
      _ = C * (N : ℝ) * α ^ 2 / a := by ring
  calc Interface.trkH3_Y φ m N b M0 T E k hk q α u Gfun mfun fIn W Z lam t 0
      ≤ r * C ^ k := hY_le
    _ = C ^ k * r := by ring
    _ ≤ C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / a) :=
        mul_le_mul_of_nonneg_left hr_le_exp (pow_nonneg hCpos.le k)

end VPFPChaos.Tracking.H3
