module

public import CoulombCutoff.Long.S2Law.DeductionAux
public import CoulombCutoff.Long.S2Law.LogDerivative

/-!
# Auxiliary facts for the deduction of Theorem 1 relative to `g` (rev3 §2.3): the entropy

Part of node B.2.12 (rev3 L733-736): "Moreover `Ent(F_N(t) | G_t) ≲_T p` by the deterministic
upper bound in `eq:log` on the exceptional set."

* `klDiv_withDensity_eq_integral_log_of_nonneg`: `KL(ν.withDensity ρ ‖ ν) = ∫ log ρ`, for a
  nonnegative density `ρ` of mass one (the rev4 lemma `klDiv_withDensity_eq_integral_log` needs
  `ρ > 0`; here `F_N` may vanish, vacuum);
* `mul_abs_log_sub_log_le`: `a |log a - log b| ≤ (1 + X²) b` for `0 ≤ a ≤ X b`, `b > 0`;
* `one_le_pLong`: `p ≥ 1`;
* `long_entropy_of_event`: from the event of clause 1 of `long_deduction` with `D = 4`, the
  entropy `Ent(F_N(t) | g_t^{⊗N}) = E λ(t) ≤ C p` on `[0, T]`.

Proof of `long_entropy_of_event` (rev3 L733-736): `KL = E λ(t)` (Liouville and `g_t > 0`), where
`λ(t)` is integrable since `λ(0) = log(f_in^{⊗N}/g_0^{⊗N})` with `f_in ≤ (1 + C h) g_0` (so
`f_in^{⊗N} |λ(0)| ≤ (1 + X²) g_0^{⊗N}`) and `|λ(t) - λ(0)| ≤ T sup |𝓡| ≤ T C_σ N^{2+2β}`
(`logRatio_deriv_long`, `σ = 1`). On the event `|λ(t)| ≤ C_s p`, `λ(t) ≤ C_s p`; on its
complement, of probability `≤ C_s N^{-4}`, `λ(t) ≤ C + T C_σ N^4` a.e.

Differs from the paper: the deterministic bound is `N^{2+2β} ≤ N^4` (`σ = 1`), and the
exceptional probability is taken `O(N^{-4})`.

Main declarations: `long_entropy_of_event`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory

/-- Relative entropy of `ν.withDensity ρ` against `ν` for a nonnegative measurable density `ρ` of
mass one with `log ρ` integrable against the measure itself: `KL = ∫ log ρ dP` (B.2.12; variant
of `klDiv_withDensity_eq_integral_log` allowing `ρ` to vanish). -/
theorem klDiv_withDensity_eq_integral_log_of_nonneg {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (ρ : α → ℝ) (hρ : Measurable ρ)
    (hnn : ∀ x, 0 ≤ ρ x) (hmass : ∫⁻ x, ENNReal.ofReal (ρ x) ∂ν = 1)
    (hint : Integrable (fun x => Real.log (ρ x)) (ν.withDensity fun x => ENNReal.ofReal (ρ x))) :
    klDiv (ν.withDensity fun x => ENNReal.ofReal (ρ x)) ν =
      ENNReal.ofReal (∫ x, Real.log (ρ x) ∂(ν.withDensity fun x => ENNReal.ofReal (ρ x))) := by
  set P := ν.withDensity fun x => ENNReal.ofReal (ρ x) with hP
  have hρm : Measurable fun x => ENNReal.ofReal (ρ x) := ENNReal.measurable_ofReal.comp hρ
  have hPprob : IsProbabilityMeasure P :=
    ⟨by rw [hP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hmass]⟩
  have hac : P ≪ ν := withDensity_absolutelyContinuous _ _
  have hllr : llr P ν =ᵐ[P] fun x => Real.log (ρ x) := by
    refine hac.ae_le ?_
    filter_upwards [Measure.rnDeriv_withDensity ν hρm] with x hx
    rw [llr_def]
    show Real.log ((ν.withDensity fun x => ENNReal.ofReal (ρ x)).rnDeriv ν x).toReal = _
    rw [hx, ENNReal.toReal_ofReal (hnn x)]
  have hint' : Integrable (llr P ν) P := hint.congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint', integral_congr_ae hllr]
  simp

/-- `a |log a - log b| ≤ (1 + X²) b` for `0 ≤ a ≤ X b`, `b > 0` (B.2.12; with `r = a/b`,
`r |log r| ≤ 1` for `r ≤ 1` and `r log r ≤ r² ≤ X²` for `r ≥ 1`). -/
theorem mul_abs_log_sub_log_le {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ X * b) :
    a * |Real.log a - Real.log b| ≤ (1 + X ^ 2) * b := by
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul]; positivity
  set r := a / b with hr
  have hr0 : 0 < r := div_pos ha' hb
  have hab' : a = r * b := by rw [hr]; field_simp
  have hlog : Real.log a - Real.log b = Real.log r := by
    rw [hr, Real.log_div ha'.ne' hb.ne']
  have hrX : r ≤ X := by rw [hr, div_le_iff₀ hb]; exact hab
  have key : r * |Real.log r| ≤ 1 + X ^ 2 := by
    rcases le_or_gt r 1 with h1 | h1
    · have := Real.abs_log_mul_self_lt r hr0 h1
      rw [abs_mul, abs_of_pos hr0] at this
      nlinarith [sq_nonneg X]
    · have hl0 : 0 ≤ Real.log r := Real.log_nonneg h1.le
      have hl1 : Real.log r ≤ r - 1 := Real.log_le_sub_one_of_pos hr0
      rw [abs_of_nonneg hl0]
      nlinarith
  rw [hlog, hab']
  calc r * b * |Real.log r| = (r * |Real.log r|) * b := by ring
    _ ≤ (1 + X ^ 2) * b := mul_le_mul_of_nonneg_right key hb.le

/-- `p = L^a ≥ 1` for `β ≥ 1/2`, `κ ≥ 0`, `N ≥ 1` (B.2.12). -/
theorem one_le_pLong {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ pLong β κ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 1 ≤ lScale N := Real.one_le_rpow hN1 (by norm_num)
  have ha : 0 ≤ aExp β κ := by
    unfold aExp aZero aStar yExp
    have : 0 ≤ (42 + 4 * (42 * β - 21)) / 11 := by
      apply div_nonneg _ (by norm_num); nlinarith
    have := le_max_left ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10)
    linarith
  exact Real.one_le_rpow hL ha

/-- **The entropy bound relative to `g`** (rev3 L733-736; B.2.12): from the event of clause 1
of `long_deduction` with constant `C_s` and `D = 4`, `Ent(F_N(t) | g_t^{⊗N}) ≤ C p` on
`[0, T]`, `C` depending on the data, `C₀` and `C_s`. -/
theorem long_entropy_of_event :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Cs : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀| ≤ Cs * pLong β κ N)} ≤
        ENNReal.ofReal (Cs * (N : ℝ) ^ (-(4 : ℝ))) →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
            (Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)) ≤
          ENNReal.ofReal (C * pLong β κ N) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ Cs
  obtain ⟨Cl, Cσ, hLD⟩ := logRatio_deriv_long ω T β c κ W n fin ϕ Cg hdata C₀
  obtain ⟨Cr, Cσ', Csα, hRD⟩ := referenceDensity_bounds hdata.sign hdata.time_pos hdata.datum
    hdata.mollifier hdata.mollifierConstant
  set K : ℝ := |Cl| + T * |Cσ 1| with hK
  refine ⟨max Cs 0 + |Cs| * K, ?_⟩
  intro f φ hsol N hN Kε hKε Φ hΦ hev t ht
  obtain ⟨hl0, hderiv, hRbd⟩ := hLD f φ hsol N hN Kε hKε Φ hΦ
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set p := pLong β κ N with hp
  have hT := hdata.time_pos
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hC₀ : 0 ≤ C₀ := by
    have h := hKε.lipConst_nonneg
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 h
  have hp1 : 1 ≤ p := one_le_pLong hdata.beta_mem.1 hdata.kappa_mem.1.le hN1
  have hfinc := continuous_fin_of_isLongDatum hdata.datum
  have hfinm := hfinc.measurable
  have hfnn := hdata.datum.nonneg
  have hprob := isProbabilityMeasure_initialLaw_of_isLongDatum hdata.datum N
  have hΦc := continuous_particleFlow_of_isCutoffKernel hKε hΦ
  have hΦm : ∀ s, Measurable (Φ s) := fun s =>
    (hΦc.comp (Continuous.prodMk_right s)).measurable
  obtain ⟨hgC1, -, hRDt⟩ := hRD f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hgc : Continuous (fun q : ℝ × Phase => g q.1 q.2) := hgC1.continuous
  have hgm : ∀ s, Measurable (g s) := fun s =>
    (hgc.comp (Continuous.prodMk_right s)).measurable
  have hI0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hIt : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, hg0pos, hg0int, hfing0, -⟩ := hRDt 0 hI0
  obtain ⟨-, hgtpos, hgtint, -⟩ := hRDt t hIt
  have hCg : 0 < Cg := hdata.mollifierConstant.1
  -- the deterministic bound on `λ(t) - λ(0)`
  set Lr : ℝ := Cσ 1 * (N : ℝ) ^ (1 + 1 : ℝ) * (cutoffScale β N)⁻¹ ^ 2 with hLr
  have hdiff : ∀ Z₀, |logRatio Φ g fin t Z₀ - logRatio Φ g fin 0 Z₀| ≤ T * Lr := by
    intro Z₀
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ‖longRcal ω f g Kε s (Φ s Z₀)‖ ≤ Lr := fun s hs => by
      rw [Real.norm_eq_abs]
      exact hRbd 1 one_pos s ⟨hs.1, hs.2.trans ht.2⟩ _
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => logRatio Φ g fin s Z₀)
      (f' := fun s => longRcal ω f g Kε s (Φ s Z₀))
      (C := Lr) (s := Set.Icc (0 : ℝ) t)
      (fun s hs => (hderiv Z₀ s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt) hbd (convex_Icc _ _)
      (x := 0) (y := t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
    have hLr0 : 0 ≤ Lr := (norm_nonneg _).trans (hbd 0 ⟨le_rfl, ht.1⟩)
    calc _ ≤ Lr * t := hmv
      _ ≤ Lr * T := mul_le_mul_of_nonneg_left ht.2 hLr0
      _ = T * Lr := by ring
  have hLrN : Lr ≤ |Cσ 1| * (N : ℝ) ^ (4 : ℝ) := by
    have he : (cutoffScale β N)⁻¹ ^ 2 = (N : ℝ) ^ (2 * β) := by
      unfold cutoffScale
      rw [← Real.rpow_neg hNpos.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      ring_nf
    have h22 : (N : ℝ) ^ (1 + 1 : ℝ) * (N : ℝ) ^ (2 * β) ≤ (N : ℝ) ^ (4 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith [hdata.beta_mem.2])
    rw [hLr, he, mul_assoc]
    calc Cσ 1 * ((N : ℝ) ^ (1 + 1 : ℝ) * (N : ℝ) ^ (2 * β))
        ≤ |Cσ 1| * ((N : ℝ) ^ (1 + 1 : ℝ) * (N : ℝ) ^ (2 * β)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cσ 1| * (N : ℝ) ^ (4 : ℝ) := mul_le_mul_of_nonneg_left h22 (abs_nonneg _)
  -- `λ(0) = log ∏ f_in - log ∏ g_0`
  have hl0eq : ∀ Z₀, logRatio Φ g fin 0 Z₀ =
      Real.log (∏ i, fin (Z₀ i)) - Real.log (∏ i, g 0 (Z₀ i)) := by
    intro Z₀
    simp only [logRatio, hΦ.zero, jointDensity_zero hΦ]
  -- measurability of `λ(s)`
  have hlm : ∀ s, Measurable (logRatio Φ g fin s) := by
    intro s
    unfold logRatio jointDensity
    refine Measurable.sub (Real.measurable_log.comp ?_) (Real.measurable_log.comp ?_)
    · exact Finset.measurable_prod _ fun i _ =>
        hfinm.comp ((measurable_pi_apply i).comp ((hΦm (-s)).comp (hΦm s)))
    · exact Finset.measurable_prod _ fun i _ => (hgm s).comp ((measurable_pi_apply i).comp (hΦm s))
  -- integrability of `λ(0)`
  set X : ℝ := (1 + Cg * (N : ℝ)⁻¹) ^ N with hX
  have hfinX : ∀ Z : Config N, ∏ i, fin (Z i) ≤ X * ∏ i, g 0 (Z i) := by
    intro Z
    have hXp : X = ∏ _i : Fin N, (1 + Cg * (N : ℝ)⁻¹) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hXp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => hfnn _) fun i _ => ?_
    have h1 := hfing0 (Z i)
    have h2 : 0 < 1 + Cg * (N : ℝ)⁻¹ := by positivity
    rwa [div_le_iff₀ h2, mul_comm] at h1
  have hint0 : Integrable (logRatio Φ g fin 0) (initialLaw fin N) := by
    refine ⟨(hlm 0).aestronglyMeasurable, ?_⟩
    have hFm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (fin (Z i))) :=
      Finset.measurable_prod _ fun i _ =>
        (ENNReal.measurable_ofReal.comp hfinm).comp (measurable_pi_apply i)
    have hlem : Measurable (fun Z : Config N => ‖logRatio Φ g fin 0 Z‖ₑ) := (hlm 0).eNorm
    rw [hasFiniteIntegral_iff_eNorm, initialLaw_eq_withDensity hfinm,
      lintegral_withDensity_eq_lintegral_mul _ hFm hlem]
    have hpt : ∀ Z : Config N, ((fun Z : Config N => ∏ i, ENNReal.ofReal (fin (Z i))) *
        fun Z => ‖logRatio Φ g fin 0 Z‖ₑ) Z ≤
        ENNReal.ofReal (1 + X ^ 2) * ∏ i, ENNReal.ofReal (g 0 (Z i)) := by
      intro Z
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hfnn _),
        ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hg0pos _).le), Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => hfnn _),
        ← ENNReal.ofReal_mul (by positivity), hl0eq]
      exact ENNReal.ofReal_le_ofReal (mul_abs_log_sub_log_le
        (Finset.prod_nonneg fun i _ => hfnn _) (Finset.prod_pos fun i _ => hg0pos _) (hfinX Z))
    have hg0prob : IsProbabilityMeasure (vlasovMeasure g 0) :=
      isProbabilityMeasure_vlasovMeasure_of_pos hg0pos hg0int
    have hmass0 : ∫⁻ Z : Config N, ∏ i, ENNReal.ofReal (g 0 (Z i)) = 1 := by
      have h1 := initialLaw_eq_withDensity (N := N) (hgm 0)
      have h2 : (initialLaw (g 0) N) Set.univ = 1 := by
        show (Measure.pi fun _ : Fin N => vlasovMeasure g 0) Set.univ = 1
        simp
      rw [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
      exact h2
    calc _ ≤ ∫⁻ Z : Config N, ENNReal.ofReal (1 + X ^ 2) * ∏ i, ENNReal.ofReal (g 0 (Z i)) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (1 + X ^ 2) := by
          have hG0m : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (g 0 (Z i))) :=
            Finset.measurable_prod _ fun i _ =>
              (ENNReal.measurable_ofReal.comp (hgm 0)).comp (measurable_pi_apply i)
          rw [lintegral_const_mul _ hG0m, hmass0, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- integrability of `λ(t)`
  have hintt : Integrable (logRatio Φ g fin t) (initialLaw fin N) := by
    refine Integrable.mono' (hint0.abs.add (integrable_const (T * Lr)))
      (hlm t).aestronglyMeasurable (Filter.Eventually.of_forall fun Z₀ => ?_)
    rw [Real.norm_eq_abs]
    have := hdiff Z₀
    have h2 := abs_sub_abs_le_abs_sub (logRatio Φ g fin t Z₀) (logRatio Φ g fin 0 Z₀)
    simp only [Pi.add_apply]
    linarith
  -- the entropy is `E λ(t)`
  have hent : InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
      (Measure.pi (fun _ : Fin N => vlasovMeasure g t)) =
      ENNReal.ofReal (∫ Z₀, logRatio Φ g fin t Z₀ ∂initialLaw fin N) := by
    set F : Config N → ℝ := jointDensity Φ fin t with hF
    set G : Config N → ℝ := fun Z => ∏ i, g t (Z i) with hGdef
    have hFm : Measurable F := Finset.measurable_prod _ (fun i _ =>
      hfinm.comp ((measurable_pi_apply i).comp (hΦm (-t))))
    have hGm : Measurable G := Finset.measurable_prod _ (fun i _ =>
      (hgm t).comp (measurable_pi_apply i))
    have hFnn : ∀ Z, 0 ≤ F Z := fun Z => Finset.prod_nonneg (fun i _ => hfnn _)
    have hGpos : ∀ Z, 0 < G Z := fun Z => Finset.prod_pos (fun i _ => hgtpos _)
    set ρ : Config N → ℝ := fun Z => F Z / G Z with hρ
    have hρm : Measurable ρ := hFm.div hGm
    have hρnn : ∀ Z, 0 ≤ ρ Z := fun Z => div_nonneg (hFnn Z) (hGpos Z).le
    have hlaw := law_eq_withDensity_jointDensity hε hC₀ hKε hΦ hfinm hfnn t
    have hν : Measure.pi (fun _ : Fin N => vlasovMeasure g t) =
        volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (g t (Z i))) :=
      initialLaw_eq_withDensity (hgm t)
    have hGρm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (g t (Z i))) :=
      Finset.measurable_prod _ fun i _ =>
        (ENNReal.measurable_ofReal.comp (hgm t)).comp (measurable_pi_apply i)
    have hρm' : Measurable (fun Z => ENNReal.ofReal (ρ Z)) := ENNReal.measurable_ofReal.comp hρm
    have hlaw' : (initialLaw fin N).map (Φ t) =
        (Measure.pi (fun _ : Fin N => vlasovMeasure g t)).withDensity
          (fun Z => ENNReal.ofReal (ρ Z)) := by
      rw [hlaw, hν, ← withDensity_mul _ hGρm hρm']
      congr 1
      funext Z
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hgtpos _).le),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun i _ => (hgtpos _).le))]
      congr 1
      show F Z = G Z * (F Z / G Z)
      rw [mul_div_cancel₀ _ (hGpos Z).ne']
    have hνprob : IsProbabilityMeasure (vlasovMeasure g t) :=
      isProbabilityMeasure_vlasovMeasure_of_pos hgtpos hgtint
    have hmassρ : ∫⁻ Z, ENNReal.ofReal (ρ Z) ∂(Measure.pi (fun _ : Fin N => vlasovMeasure g t)) =
        1 := by
      have h1 : ∫⁻ Z, ENNReal.ofReal (ρ Z) ∂(Measure.pi (fun _ : Fin N => vlasovMeasure g t)) =
          ((Measure.pi (fun _ : Fin N => vlasovMeasure g t)).withDensity
            (fun Z => ENNReal.ofReal (ρ Z))) Set.univ := by
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [h1, ← hlaw', Measure.map_apply (hΦm t) MeasurableSet.univ]
      simp
    -- `f_in^{⊗N} > 0` almost surely
    have hpos_ae : ∀ᵐ Z₀ ∂(initialLaw fin N), 0 < ∏ i, fin (Z₀ i) := by
      rw [ae_iff]
      have hPm : Measurable (fun Z₀ : Config N => ∏ i, fin (Z₀ i)) :=
        Finset.measurable_prod _ fun i _ => hfinm.comp (measurable_pi_apply i)
      have hS : MeasurableSet {Z₀ : Config N | ¬ 0 < ∏ i, fin (Z₀ i)} :=
        (measurableSet_lt measurable_const hPm).compl
      rw [initialLaw_eq_withDensity hfinm, withDensity_apply _ hS]
      calc _ = ∫⁻ Z in {Z₀ : Config N | ¬ 0 < ∏ i, fin (Z₀ i)}, (0 : ENNReal) := by
            refine setLIntegral_congr_fun hS fun Z hZ => ?_
            rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hfnn _)]
            exact ENNReal.ofReal_eq_zero.2 (not_lt.1 hZ)
        _ = 0 := by simp
    have hlogeq : ∀ᵐ Z₀ ∂(initialLaw fin N),
        Real.log (ρ (Φ t Z₀)) = logRatio Φ g fin t Z₀ := by
      filter_upwards [hpos_ae] with Z₀ hZ₀
      have hFZ : F (Φ t Z₀) = ∏ i, fin (Z₀ i) := jointDensity_comp_flow hε hC₀ hKε hΦ fin t Z₀
      show Real.log (F (Φ t Z₀) / G (Φ t Z₀)) = Real.log (F (Φ t Z₀)) - Real.log (G (Φ t Z₀))
      rw [Real.log_div (by rw [hFZ]; exact hZ₀.ne') (hGpos _).ne']
    have hint' : Integrable (fun Z => Real.log (ρ Z))
        ((Measure.pi (fun _ : Fin N => vlasovMeasure g t)).withDensity
          fun Z => ENNReal.ofReal (ρ Z)) := by
      rw [← hlaw']
      refine (integrable_map_measure (g := fun Z => Real.log (ρ Z))
        (Real.measurable_log.comp hρm).aestronglyMeasurable (hΦm t).aemeasurable).2 ?_
      exact hintt.congr (hlogeq.mono fun Z₀ h => h.symm)
    rw [hlaw', klDiv_withDensity_eq_integral_log_of_nonneg _ ρ hρm hρnn hmassρ hint', ← hlaw',
      integral_map (φ := Φ t) (f := fun Z => Real.log (ρ Z)) (hΦm t).aemeasurable
        (Real.measurable_log.comp hρm).aestronglyMeasurable]
    congr 1
    exact integral_congr_ae hlogeq
  -- the bound on `E λ(t)`
  rw [hent]
  refine ENNReal.ofReal_le_ofReal ?_
  set S : Set (Config N) := {Z₀ | max Cs 0 * p < logRatio Φ g fin t Z₀} with hS
  have hSm : MeasurableSet S := measurableSet_lt measurable_const (hlm t)
  have hSsub : S ⊆ {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀| ≤ Cs * pLong β κ N)} := by
    intro Z₀ hZ hgood
    have h1 := hgood.2 t ht
    have h2 : Cs * p ≤ max Cs 0 * p := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have h3 := le_abs_self (logRatio Φ g fin t Z₀)
    have h4 : max Cs 0 * p < logRatio Φ g fin t Z₀ := hZ
    linarith
  have hSμ : (initialLaw fin N).real S ≤ |Cs| * (N : ℝ) ^ (-(4 : ℝ)) := by
    have h1 := (measure_mono hSsub).trans hev
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  set Lb : ℝ := |Cl| + T * (|Cσ 1| * (N : ℝ) ^ (4 : ℝ)) with hLb
  have hupper : ∀ᵐ Z₀ ∂(initialLaw fin N), logRatio Φ g fin t Z₀ ≤ Lb := by
    filter_upwards [hl0] with Z₀ hZ₀
    have h1 := (abs_le.1 (hdiff Z₀)).2
    have h3 : T * Lr ≤ T * (|Cσ 1| * (N : ℝ) ^ (4 : ℝ)) := mul_le_mul_of_nonneg_left hLrN hT.le
    linarith [le_abs_self Cl]
  have hpt : ∀ᵐ Z₀ ∂(initialLaw fin N),
      logRatio Φ g fin t Z₀ ≤ max Cs 0 * p + Lb * S.indicator 1 Z₀ := by
    filter_upwards [hupper] with Z₀ hZ₀
    by_cases hZ : Z₀ ∈ S
    · simp only [Set.indicator_of_mem hZ, Pi.one_apply, mul_one]
      have : 0 ≤ max Cs 0 * p := by positivity
      linarith
    · simp only [Set.indicator_of_notMem hZ, mul_zero, add_zero]
      exact not_lt.1 hZ
  have hind : Integrable (S.indicator (1 : Config N → ℝ)) (initialLaw fin N) :=
    (integrable_const (1 : ℝ)).indicator hSm
  have hrhs : Integrable (fun Z₀ => max Cs 0 * p + Lb * S.indicator (1 : Config N → ℝ) Z₀)
      (initialLaw fin N) := (integrable_const _).add (hind.const_mul _)
  have hI := integral_mono_ae hintt hrhs hpt
  rw [integral_add (integrable_const _) (hind.const_mul _), integral_const_mul Lb,
    integral_indicator_one hSm] at hI
  simp only [integral_const, probReal_univ, one_smul] at hI
  refine hI.trans ?_
  have hpow : (N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(4 : ℝ)) = 1 := by
    rw [← Real.rpow_add hNpos]; simp
  have hpow' : (N : ℝ) ^ (-(4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num)
  have hLb0 : 0 ≤ Lb := by positivity
  calc max Cs 0 * p + Lb * (initialLaw fin N).real S
      ≤ max Cs 0 * p + Lb * (|Cs| * (N : ℝ) ^ (-(4 : ℝ))) := by gcongr
    _ = max Cs 0 * p + |Cs| * (|Cl| * (N : ℝ) ^ (-(4 : ℝ)) +
          T * |Cσ 1| * ((N : ℝ) ^ (4 : ℝ) * (N : ℝ) ^ (-(4 : ℝ)))) := by rw [hLb]; ring
    _ ≤ max Cs 0 * p + |Cs| * (|Cl| * 1 + T * |Cσ 1| * 1) := by rw [hpow]; gcongr
    _ ≤ max Cs 0 * p + |Cs| * K * p := by
        rw [hK]
        have : 0 ≤ |Cs| * (|Cl| + T * |Cσ 1|) := by positivity
        nlinarith
    _ = (max Cs 0 + |Cs| * K) * p := by ring

end CoulombCutoff
