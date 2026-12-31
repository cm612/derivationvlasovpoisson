module

public import RieszChaos.ProofsB.VarConc.VarConcK4d

/-! # K4e: the concentration criterion, from the overlap estimate as a hypothesis -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma conc_overlapError_nonneg (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ overlapError N τ := by
  unfold overlapError
  have h1 : 0 ≤ (N : ℝ) ^ (-coulombOmega) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h2 : 0 ≤ (N : ℝ) ^ coulombOmega := Real.rpow_nonneg (Nat.cast_nonneg N) _
  exact add_nonneg h1 (mul_nonneg hτ h2)

/-- Concentration of the empirical means under the particle law, uniformly in time, with the
overlap estimate of `theo:overlap` given as the hypothesis `hov`. -/
theorem conc_criterion_of_overlap {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    (hov : ConcOverlap T f)
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow 2 (S N))
    (hc : ConcCondition T f S) :
    ∀ φ : Phase →ᵇ ℝ, ‖φ‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Icc (0 : ℝ) T, (particleLaw (S N) (f 0) t).real
        {Z | δ < |concMean φ Z - ∫ z, φ z ∂vlasovMeasure f t|} ≤ ε := by
  intro φ hφ δ hδ ε hε
  have hmin_pos : 0 < min ε (1 / 8) := lt_min hε (by norm_num)
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = min ε (1 / 8) / 2 := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam_def]; exact div_pos hmin_pos two_pos
  have hlam_lt : lam < 1 / 4 := by
    have := min_le_right ε (1 / 8); rw [hlam_def]; linarith
  have hlam_le : lam ≤ ε / 2 := by
    have := min_le_left ε (1 / 8); rw [hlam_def]; linarith
  obtain ⟨γ, hγω, hTend⟩ := hc φ hφ lam ⟨hlam0, hlam_lt⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℝ, m = min coulombOmega (γ - coulombOmega) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm_def]; exact lt_min coulombOmega_pos (by linarith)
  have hmω : m ≤ coulombOmega := by rw [hm_def]; exact min_le_left _ _
  have hmγ : m ≤ γ - coulombOmega := by rw [hm_def]; exact min_le_right _ _
  obtain ⟨C, hC0, hCb⟩ := hov (m / 2) (by linarith)
  -- eventual conditions in `N`
  have hη := conc_eta_tendsto (C := C) (γ := γ) hm0 hmω hmγ hC0
  have hmin8 : (0 : ℝ) < min (1 / 8) (ε / 2) := lt_min (by norm_num) (by linarith)
  have hηev : ∀ᶠ N : ℕ in atTop, C * (N : ℝ) ^ (m / 2) * overlapError N ((N : ℝ) ^ (-γ))
      ≤ min (1 / 8) (ε / 2) :=
    (hη.eventually (gt_mem_nhds hmin8)).mono fun N h => h.le
  have hAev : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal ((N : ℝ) ^ γ) *
      (⨆ t ∈ Icc (0 : ℝ) T, ∫⁻ s in Ioc 0 t, ENNReal.ofReal (concWidth (S N) f φ lam s t))
        < ENNReal.ofReal (δ / 18) :=
    hTend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by linarith)))
  have hrKev : ∀ᶠ N : ℕ in atTop, Real.sqrt (1 / ((N : ℝ) * lam)) ≤ δ / 6 := by
    refine eventually_atTop.2 ⟨⌈36 / (lam * δ ^ 2)⌉₊ + 1, fun N hN => ?_⟩
    have h2 : (⌈36 / (lam * δ ^ 2)⌉₊ : ℝ) ≤ N := by
      exact_mod_cast (by omega : ⌈36 / (lam * δ ^ 2)⌉₊ ≤ N)
    have h1 : 36 / (lam * δ ^ 2) ≤ (N : ℝ) := (Nat.le_ceil _).trans h2
    have hld : 0 < lam * δ ^ 2 := by positivity
    have h36 : 36 ≤ (N : ℝ) * (lam * δ ^ 2) := by
      have := (div_le_iff₀ hld).1 h1
      linarith [mul_comm ((N : ℝ)) (lam * δ ^ 2)]
    have hNl : 0 < (N : ℝ) * lam := by
      have : (0 : ℝ) < N := by
        have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
        linarith
      positivity
    have hle : 1 / ((N : ℝ) * lam) ≤ (δ / 6) ^ 2 := by
      rw [div_le_iff₀ hNl]
      nlinarith
    calc Real.sqrt (1 / ((N : ℝ) * lam)) ≤ Real.sqrt ((δ / 6) ^ 2) := Real.sqrt_le_sqrt hle
      _ = δ / 6 := Real.sqrt_sq (by positivity)
  filter_upwards [hηev, hAev, hrKev, eventually_ge_atTop 1] with N hηN hAN hrKN hN1
  intro t ht
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨H, hH_def⟩ : ∃ H : ℝ, H = (N : ℝ) ^ (-γ) := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH_def]; exact Real.rpow_pos_of_pos hNr _
  obtain ⟨ηB, hηB_def⟩ : ∃ ηB : ℝ, ηB = C * (N : ℝ) ^ (m / 2) * overlapError N H := ⟨_, rfl⟩
  have hηB_le : ηB ≤ min (1 / 8) (ε / 2) := by rw [hηB_def, hH_def]; exact hηN
  have hηB0 : 0 ≤ ηB := by
    rw [hηB_def]
    have hK0 : 0 ≤ C * (N : ℝ) ^ (m / 2) :=
      mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    exact mul_nonneg hK0 (conc_overlapError_nonneg N hH0.le)
  have hηB_le' : ηB ≤ 1 / 8 := hηB_le.trans (min_le_left _ _)
  have hηB_le'' : ηB ≤ ε / 2 := hηB_le.trans (min_le_right _ _)
  have hsT : t ∈ profileTimeInterval T := ⟨ht.1, by linarith [ht.2]⟩
  have h0T : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.toBaseProfile.hT]⟩
  have hK0 : 0 ≤ C * (N : ℝ) ^ (m / 2) := mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hovN := hCb N (S N) (hS N)
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℝ → Measure (Config N),
      Q = fun s => particleLaw (S N) (concF T f s) (t - s) := ⟨_, rfl⟩
  have hQprob : ∀ s, IsProbabilityMeasure (Q s) := by
    intro s; rw [hQ_def]; exact conc_concF_particle_isProb hf (hS N) s (t - s)
  have hQt : Q t = productLaw f t N := by
    rw [hQ_def]; exact conc_end hf (hS N) hsT
  have hQ0 : Q 0 = particleLaw (S N) (f 0) t := by
    rw [hQ_def]
    simp only [sub_zero]
    rw [concF_eq_of_mem h0T]
  haveI := hQprob
  have hstep : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ t → s' - s ≤ H →
      tvDistPaper (Q s) (Q s') ≤ ηB := by
    intro s s' h0 hss' hs't hgap
    rw [hQ_def, hηB_def]
    refine (conc_step hf (hS N) hovN h0 hss' hs't ht.2).trans ?_
    exact mul_le_mul_of_nonneg_left (conc_overlapError_mono N (by linarith) (by linarith : s' - s ≤ H))
      hK0
  obtain ⟨ct, hct⟩ : ∃ ct : ℝ, ct = ∫ z, φ z ∂vlasovMeasure f t := ⟨_, rfl⟩
  obtain ⟨rK, hrK_def⟩ : ∃ rK : ℝ, rK = Real.sqrt (1 / ((N : ℝ) * lam)) := ⟨_, rfl⟩
  have hrK0 : 0 ≤ rK := by rw [hrK_def]; exact Real.sqrt_nonneg _
  have hrKpos : 0 < rK := by
    rw [hrK_def]; exact Real.sqrt_pos.2 (by positivity)
  have hrK_le : rK ≤ δ / 6 := by rw [hrK_def]; exact hrKN
  haveI hG : IsProbabilityMeasure (productLaw f t N) := conc_productLaw_isProb hf hsT N
  have hG_mass : 1 - lam ≤ (productLaw f t N).real {Z | |concMean φ Z - ct| ≤ rK} := by
    have h := conc_cheb hf hsT hN0 φ hφ hrKpos
    rw [← hct] at h
    have e : 1 / ((N : ℝ) * rK ^ 2) = lam := by
      rw [hrK_def, Real.sq_sqrt (by positivity)]
      field_simp
    rw [e] at h
    exact h
  have hm_meas : Measurable (fun Z : Config N => concMean φ Z) := conc_mean_measurable φ
  have hm1 : ∀ Z : Config N, |concMean φ Z| ≤ 1 := conc_mean_abs_le φ hφ
  have hgm : Measurable (fun s : ℝ => ENNReal.ofReal (concW (concMean φ) lam Q s)) := by
    rw [hQ_def]
    exact conc_width_measurable (S N) (hS N) (concF_measurable hf) φ hφ lam t hlam0.le
      (fun s => conc_concF_particle_isProb hf (hS N) s (t - s))
  by_cases htH : H ≤ t
  · -- the chain case `t ≥ H`
    have hI : ∫⁻ s in Ico 0 t, ENNReal.ofReal (concW (concMean φ) lam Q s)
        ≤ ENNReal.ofReal (H * (δ / 18)) := by
      have hcongr : ∫⁻ s in Ico 0 t, ENNReal.ofReal (concW (concMean φ) lam Q s)
          = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (concWidth (S N) f φ lam s t) := by
        rw [setLIntegral_congr Ico_ae_eq_Ioc]
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hsS : s ∈ profileTimeInterval T := ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
        rw [hQ_def]
        simp only [concW, concRadii, concWidth, concF_eq_of_mem hsS]
      rw [hcongr]
      have hle : ENNReal.ofReal ((N : ℝ) ^ γ) *
          ∫⁻ s in Ioc 0 t, ENNReal.ofReal (concWidth (S N) f φ lam s t)
          ≤ ENNReal.ofReal (δ / 18) := by
        refine le_trans ?_ hAN.le
        gcongr
        exact le_iSup₂ (f := fun t' (_ : t' ∈ Icc (0 : ℝ) T) =>
          ∫⁻ s in Ioc 0 t', ENNReal.ofReal (concWidth (S N) f φ lam s t')) t ht
      have hpow : (0 : ℝ) < (N : ℝ) ^ γ := Real.rpow_pos_of_pos hNr _
      have h2 := conc_scale hpow (by linarith) hle
      have e : H * (δ / 18) = (δ / 18) / (N : ℝ) ^ γ := by
        rw [hH_def, Real.rpow_neg hNr.le]
        ring
      rw [e]
      exact h2
    obtain ⟨c0, r0, hr0, hsum, hmass⟩ := conc_core (concMean φ) hm_meas hm1 hlam0.le hlam_lt
      Q (productLaw f t N) ct rK hrK0 hG_mass (t := t) (H := H) (ηB := ηB) (Bw := δ / 18)
      (ζ := δ / 18) hH0 ht.1 htH hQt hηB_le' hstep hgm hI (by linarith) (by linarith)
    have hδ' : r0 + |c0 - ct| ≤ δ := by linarith
    have hfin := conc_bad_le (Q 0) (concMean φ) hm_meas (p := lam + ηB) hδ'
      (by linarith)
    rw [hQ0, hct] at hfin
    linarith
  · -- the direct case `t < H`
    push_neg at htH
    have hstep0 := hstep 0 t le_rfl ht.1 le_rfl (by linarith)
    rw [hQt] at hstep0
    have hA : MeasurableSet {z : Config N | |concMean φ z - ct| ≤ rK} :=
      measurableSet_le ((hm_meas.sub_const _).abs) measurable_const
    have habs := abs_measureReal_sub_le_tvDistPaper (Q 0) (productLaw f t N)
      {z : Config N | |concMean φ z - ct| ≤ rK} hA
    have hmass0 : 1 - lam - ηB ≤ (Q 0).real {z | |concMean φ z - ct| ≤ rK} := by
      have := (abs_le.1 (habs.trans hstep0)).1
      linarith
    have hfin := conc_bad_le (Q 0) (concMean φ) hm_meas (p := lam + ηB) (ct := ct) (c0 := ct)
      (r0 := rK) (δ := δ)
      (by simp only [sub_self, abs_zero]; linarith) (by linarith)
    rw [hQ0, hct] at hfin
    linarith

end RieszChaos.ProofsB
