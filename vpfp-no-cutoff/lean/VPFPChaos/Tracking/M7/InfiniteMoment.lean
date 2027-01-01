module

public import VPFPChaos.Tracking.M7.Assembly
public import VPFPChaos.Tracking.M7.Telescope

/-!
# Block L (m7): the infinite moment of order `3/2` in `TrackLowerClaim`

Using geometric scales `δ_k = δ₀ 2^{-k}` and the nested-union telescoping lemma
`trkM7_telescope_integral`, we show that `∫ trackSup^{3/2} = ⊤`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.M7

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- The geometric sequence of small scales `δ_k = δ₀ 2^{-k}`. -/
noncomputable def trkM7_deltaSeq (δ0 : ℝ) (k : ℕ) : ℝ :=
  δ0 * (1 / 2 : ℝ) ^ k

/-- Every term of the geometric scale sequence is positive. -/
lemma trkM7_deltaSeq_pos {δ0 : ℝ} (hδ0 : 0 < δ0) (k : ℕ) :
    0 < trkM7_deltaSeq δ0 k := by
  unfold trkM7_deltaSeq
  positivity

/-- Every term of the geometric scale sequence is bounded by its initial scale. -/
lemma trkM7_deltaSeq_le {δ0 : ℝ} (hδ0 : 0 < δ0) (k : ℕ) :
    trkM7_deltaSeq δ0 k ≤ δ0 := by
  unfold trkM7_deltaSeq
  have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc δ0 * (1 / 2 : ℝ) ^ k ≤ δ0 * 1 := mul_le_mul_of_nonneg_left hpow hδ0.le
    _ = δ0 := mul_one _

/-- Each successive geometric scale is half the preceding scale. -/
lemma trkM7_deltaSeq_succ (δ0 : ℝ) (k : ℕ) :
    trkM7_deltaSeq δ0 (k + 1) = trkM7_deltaSeq δ0 k / 2 := by
  unfold trkM7_deltaSeq
  rw [pow_succ]
  ring

/-- The real power `4^(3/2)` evaluates to `8`. -/
lemma trkM7_four_rpow_three_halves : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
  have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-- The close-pair probability coefficient is bounded below by `1/2`. -/
lemma trkM7_half_le_ratio (n : ℕ) :
    (1 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / trkM7_x n := by
  have hxval : trkM7_x n = ((n + 2 : ℕ) : ℝ) := rfl
  rw [hxval]
  have hpos2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have h1 : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos2]
    have h2n : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      push_cast
      exact_mod_cast (by omega : 2 ≤ n + 2)
    nlinarith
  have hgoal : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) =
      1 - 1 / ((n + 2 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hgoal]
  linarith

/-- **Second half of `TrackLowerClaim`**: infinite `3/2`-moment of `trackSup 1`. -/
theorem trkM7_trackLower_infinite (T C₀ m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (hcont_all : ∀ (ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
      (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
      IsData T C₀ m κ ν fIn W E γ →
      ∀ᵐ q ∂(oneLaw fIn W),
        Tendsto (fun s => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1))) :
    ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 → ∀ fIn W E γ,
      IsData T C₀ m κ ν fIn W E γ →
      ∀ Z : Config N × Noise N → ℝ → Config N, Solves T ν fIn W Z →
        ∫⁻ ω, trackSup 1 T Z γ ω ^ (3 / 2 : ℝ) ∂(sampleLaw N fIn W) = ⊤ := by
  intro N ν hN hν0 hν1 fIn W E γ hdata Z hsol
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 2 := ⟨N - 2, by omega⟩
  have hC₀ : 0 < C₀ := trkM7_isData_C₀_pos hT hdata
  obtain ⟨R, hR1, hcube_all⟩ := trkL_exists_cube_mass hC₀ hm hκ
  let δ0 : ℝ := trkM7_delta0 C₀ κ
  have hδ0pos : 0 < δ0 := trkM7_delta0_pos hC₀ hκ
  have hparam := (trkM7_parameters_good hC₀ hκ).2
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμdef
  haveI hμprob : IsProbabilityMeasure μ := trkL_spatialMeasure_isProbability hdata
  haveI hInitProb : IsProbabilityMeasure (initialMeasure fIn) :=
    trkX2_initialMeasure_isProb fIn hdata.mass
  haveI hWprob : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have hPprob : IsProbabilityMeasure (sampleLaw (n + 2) fIn W) := by
    unfold sampleLaw; infer_instance
  have hcube : ENNReal.ofReal (1 / 2) ≤ μ (trkL_cube R) := by
    have h := hcube_all (T := T) (ν := ν) hT rfl rfl rfl hdata
    simpa [μ] using h
  have hcont := hcont_all ν fIn W E γ hdata
  set P : Measure (Config (n + 2) × Noise (n + 2)) := sampleLaw (n + 2) fIn W with hPdef
  let δ : ℕ → ℝ := fun k => trkM7_deltaSeq δ0 k
  have hδpos : ∀ k : ℕ, 0 < δ k := fun k => trkM7_deltaSeq_pos hδ0pos k
  have hδle : ∀ k : ℕ, δ k ≤ δ0 := fun k => trkM7_deltaSeq_le hδ0pos k
  have hpk : ∀ k : ℕ,
      0 < trkM7_r n (δ k) ∧ trkM7_r n (δ k) ≤ 1 ∧
      0 < trkM7_t n (δ k) ∧ trkM7_pmax C₀ κ n (δ k) ≤ 1 ∧
      ((3 / 2 : ℝ) * trkM7_x n * trkM7_t n (δ k) + 2 * C₀ ≤
        (trkM7_r n (δ k)) ^ (-2 : ℝ)) ∧
      0 < trkM7_x n * trkM7_t n (δ k) / 2 / 3 -
        (n : ℝ) * (trkM7_pmax C₀ κ n (δ k) * C₀ + trkM7_A1 C₀ κ n (δ k)) ∧
      (n : ℝ) * trkM7_pmax C₀ κ n (δ k) +
        3 * (((n : ℝ) * (2 * trkM7_A2 C₀ κ n (δ k) + 2 * C₀ ^ 2)) /
          (trkM7_x n * trkM7_t n (δ k) / 2 / 3 -
            (n : ℝ) * (trkM7_pmax C₀ κ n (δ k) * C₀ + trkM7_A1 C₀ κ n (δ k))) ^ 2)
        ≤ 1 / 2 := fun k => hparam n (δ k) (hδpos k) (hδle k)
  let Sfun : Config (n + 2) × Noise (n + 2) → ℝ≥0∞ := fun ω => trackSup 1 T Z γ ω
  let sSeq : ℕ → ℝ := fun k => trkM7_t n (δ k) / ((n + 2 : ℕ) : ℝ)
  have hR3pos : 0 < R ^ 3 := by positivity
  have hNpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hℓpos : 0 < trkM7_ell n := trkM7_ell_pos n
  -- probability lower bound for each scale event
  have hD0_ge : ∀ k : ℕ, (δ k) ^ 3 / (2000 * R ^ 3) ≤
      ((n + 1 : ℕ) : ℝ) / 2 * ((1 / (500 * R ^ 3)) * (trkM7_r n (δ k)) ^ 3) := by
    intro k
    have hxpos := trkM7_x_pos n
    have hRne : R ≠ 0 := hRpos.ne'
    have hxne : trkM7_x n ≠ 0 := hxpos.ne'
    have hr3 : (trkM7_r n (δ k)) ^ 3 = (δ k) ^ 3 * (trkM7_x n)⁻¹ := by
      unfold trkM7_r
      rw [mul_pow, trkM7_ell_cube n]
    rw [hr3]
    have hratio := trkM7_half_le_ratio n
    have hA : 0 ≤ (δ k) ^ 3 / (1000 * R ^ 3) :=
      div_nonneg (pow_nonneg (hδpos k).le 3) (by positivity)
    have hstep : (1 / 2 : ℝ) * (δ k) ^ 3 / (1000 * R ^ 3) ≤
        (((n + 1 : ℕ) : ℝ) / trkM7_x n) * ((δ k) ^ 3 / (1000 * R ^ 3)) :=
      (by
        have h := mul_le_mul_of_nonneg_right hratio hA
        convert h using 1 <;> ring)
    have heq : ((n + 1 : ℕ) : ℝ) / 2 *
          ((1 / (500 * R ^ 3)) * ((δ k) ^ 3 * (trkM7_x n)⁻¹))
        = (((n + 1 : ℕ) : ℝ) / trkM7_x n) * ((δ k) ^ 3 / (1000 * R ^ 3)) := by
      field_simp [hRne, hxne]
      ring
    rw [heq]
    calc (δ k) ^ 3 / (2000 * R ^ 3)
        = (1 / 2 : ℝ) * (δ k) ^ 3 / (1000 * R ^ 3) := by field_simp; ring
      _ ≤ _ := hstep
  have hexists : ∀ k : ℕ, ∃ Ev : Set (Config (n + 2) × Noise (n + 2)),
      MeasurableSet Ev ∧
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2 *
        ((1 / (500 * R ^ 3)) * (trkM7_r n (δ k)) ^ 3)) ≤ P Ev ∧
      ∀ᵐ ω ∂P, ω ∈ Ev → ENNReal.ofReal (sSeq k) ≤ Sfun ω := by
    intro k
    obtain ⟨hrpos, hrle1, htpos, hpmax1, hnum, hgap, hsmall⟩ := hpk k
    have hres := trkM7_tail_event_of_tag0 (T := T) (C₀ := C₀) (m := m) (κ := κ)
      (ν := ν) hT hC₀ hm hκ hdata (n := n) (R := R)
      (r := trkM7_r n (δ k)) (t := trkM7_t n (δ k))
      (A₁ := trkM7_A1 C₀ κ n (δ k)) (A₂ := trkM7_A2 C₀ κ n (δ k))
      (pmax := trkM7_pmax C₀ κ n (δ k))
      hR1 hrpos hrle1 hcube rfl rfl rfl hpmax1 htpos hnum hgap hsmall Z hsol hcont
    obtain ⟨Ev, hmeas, hprob, hdom⟩ := hres
    refine ⟨Ev, hmeas, hprob, ?_⟩
    simpa [Sfun, sSeq] using hdom
  let E : ℕ → Set (Config (n + 2) × Noise (n + 2)) := fun k => (hexists k).choose
  have hEmeas : ∀ k : ℕ, MeasurableSet (E k) := fun k => (hexists k).choose_spec.1
  have hEprob_raw : ∀ k : ℕ, ENNReal.ofReal (((n + 1 : ℕ) : ℝ) / 2 *
        ((1 / (500 * R ^ 3)) * (trkM7_r n (δ k)) ^ 3)) ≤ P (E k) :=
    fun k => (hexists k).choose_spec.2.1
  have hEprob : ∀ k : ℕ, ENNReal.ofReal ((δ k) ^ 3 / (2000 * R ^ 3)) ≤ P (E k) := by
    intro k
    exact (ENNReal.ofReal_le_ofReal (hD0_ge k)).trans (hEprob_raw k)
  have hEdom : ∀ k : ℕ, ∀ᵐ ω ∂P, ω ∈ E k → ENNReal.ofReal (sSeq k) ≤ Sfun ω :=
    fun k => (hexists k).choose_spec.2.2
  -- monotonicity of `sSeq`
  have hs_nonneg : ∀ k : ℕ, 0 ≤ sSeq k := by
    intro k
    unfold sSeq
    exact div_nonneg (le_of_lt (hpk k).2.2.1) hNpos.le
  have hs_ratio : ∀ k : ℕ, sSeq (k + 1) = 4 * sSeq k := by
    intro k
    have hδne : δ k ≠ 0 := (hδpos k).ne'
    have hδ2ne : (δ k) ^ 2 ≠ 0 := pow_ne_zero 2 hδne
    have ht_ratio : trkM7_t n (δ (k + 1)) = 4 * trkM7_t n (δ k) := by
      unfold trkM7_t
      simp only [δ, trkM7_deltaSeq_succ]
      field_simp [hδne]
      ring
    unfold sSeq
    rw [ht_ratio]
    ring
  have hs_mono : ∀ k : ℕ, sSeq k ≤ sSeq (k + 1) := by
    intro k
    rw [hs_ratio k]
    have h0 := hs_nonneg k
    nlinarith
  have hmono_seq : Monotone sSeq := monotone_nat_of_le_succ hs_mono
  -- constant `A0` such that `sSeq k^{3/2} * δ_k^3 = A0^{3/2}`
  set A0 : ℝ := trkM7_ell n / (2 * ((n + 2 : ℕ) : ℝ)) with hA0def
  have hA0pos : 0 < A0 := by rw [hA0def]; positivity
  have hs_delta : ∀ k : ℕ, (sSeq k) ^ (3 / 2 : ℝ) * (δ k) ^ 3 = A0 ^ (3 / 2 : ℝ) := by
    intro k
    have hδposk := hδpos k
    have hδ2pos : 0 < (δ k) ^ 2 := by positivity
    have hs_eq : sSeq k = A0 / (δ k) ^ 2 := by
      unfold sSeq trkM7_t
      rw [hA0def]
      field_simp [hδposk.ne']
    rw [hs_eq, Real.div_rpow (le_of_lt hA0pos) (le_of_lt hδ2pos) (3 / 2 : ℝ)]
    have hden : ((δ k) ^ 2) ^ (3 / 2 : ℝ) = (δ k) ^ 3 := by
      rw [← Real.rpow_natCast (δ k) 2, ← Real.rpow_mul (le_of_lt hδposk)]
      norm_num
    rw [hden]
    field_simp [hδposk.ne']
  set Cprod : ℝ := (1 / (2000 * R ^ 3)) * (A0 ^ (3 / 2 : ℝ)) with hCdef
  have hCprodpos : 0 < Cprod := by rw [hCdef]; positivity
  -- estimates of the single terms
  have hinit_ge : ENNReal.ofReal Cprod ≤
      ENNReal.ofReal ((sSeq 0) ^ (3 / 2 : ℝ)) * P (E 0) := by
    have hP := hEprob 0
    have hsn : 0 ≤ (sSeq 0) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (hs_nonneg 0) _
    have hCeq : Cprod = (sSeq 0) ^ (3 / 2 : ℝ) * ((δ 0) ^ 3 / (2000 * R ^ 3)) := by
      rw [hCdef, ← hs_delta 0]
      ring
    calc ENNReal.ofReal Cprod
        = ENNReal.ofReal ((sSeq 0) ^ (3 / 2 : ℝ) * ((δ 0) ^ 3 / (2000 * R ^ 3))) := by
            rw [hCeq]
      _ = ENNReal.ofReal ((sSeq 0) ^ (3 / 2 : ℝ)) *
            ENNReal.ofReal ((δ 0) ^ 3 / (2000 * R ^ 3)) := ENNReal.ofReal_mul hsn
      _ ≤ ENNReal.ofReal ((sSeq 0) ^ (3 / 2 : ℝ)) * P (E 0) := by gcongr
  have hdiff_ge : ∀ k : ℕ, (1 / 2 : ℝ) * (sSeq (k + 1)) ^ (3 / 2 : ℝ) ≤
      (sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ) := by
    intro k
    have hpowratio : (sSeq (k + 1)) ^ (3 / 2 : ℝ) = 8 * (sSeq k) ^ (3 / 2 : ℝ) := by
      rw [hs_ratio k, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (hs_nonneg k),
        trkM7_four_rpow_three_halves]
    have hkn : 0 ≤ (sSeq k) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (hs_nonneg k) _
    nlinarith
  have hterm_ge : ∀ k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * Cprod) ≤
      ENNReal.ofReal ((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
        P (E (k + 1)) := by
    intro k
    have hP := hEprob (k + 1)
    have hdiff_nn : 0 ≤ (sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ) := by
      have := hdiff_ge k
      have hnn := Real.rpow_nonneg (hs_nonneg (k + 1)) (3 / 2 : ℝ)
      linarith
    have hb_nn : 0 ≤ (δ (k + 1)) ^ 3 / (2000 * R ^ 3) :=
      div_nonneg (pow_nonneg (hδpos (k + 1)).le 3) (by positivity)
    have hprod_ge : (1 / 2 : ℝ) * Cprod ≤
        ((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
          ((δ (k + 1)) ^ 3 / (2000 * R ^ 3)) := by
      have h1 := hdiff_ge k
      have h2 := hs_delta (k + 1)
      have hCeq : Cprod = (sSeq (k + 1)) ^ (3 / 2 : ℝ) *
          ((δ (k + 1)) ^ 3 / (2000 * R ^ 3)) := by
        rw [hCdef, ← h2]
        ring
      calc (1 / 2 : ℝ) * Cprod
          = ((1 / 2 : ℝ) * (sSeq (k + 1)) ^ (3 / 2 : ℝ)) *
              ((δ (k + 1)) ^ 3 / (2000 * R ^ 3)) := by rw [hCeq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hb_nn
    calc ENNReal.ofReal ((1 / 2 : ℝ) * Cprod)
        ≤ ENNReal.ofReal (((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
            ((δ (k + 1)) ^ 3 / (2000 * R ^ 3))) := ENNReal.ofReal_le_ofReal hprod_ge
      _ = ENNReal.ofReal ((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
            ENNReal.ofReal ((δ (k + 1)) ^ 3 / (2000 * R ^ 3)) :=
          ENNReal.ofReal_mul hdiff_nn
      _ ≤ ENNReal.ofReal ((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
            P (E (k + 1)) := by gcongr
  -- lower bound for every finite telescoping stage
  have hlower_K : ∀ K : ℕ, ENNReal.ofReal (Cprod + K * ((1 / 2 : ℝ) * Cprod)) ≤
      ∫⁻ ω, Sfun ω ^ (3 / 2 : ℝ) ∂P := by
    intro K
    let F : ℕ → Set (Config (n + 2) × Noise (n + 2)) := fun k =>
      ⋃ j ∈ Finset.Icc k K, E j
    have hFmeas : ∀ k ≤ K, MeasurableSet (F k) := by
      intro k hk
      exact Finset.measurableSet_biUnion _ fun j _ => hEmeas j
    have hFnest : ∀ k < K, F (k + 1) ⊆ F k := by
      intro k hk ω hω
      simp only [F, Set.mem_iUnion, Finset.mem_Icc] at hω ⊢
      rcases hω with ⟨j, ⟨hjk, hjK⟩, hjω⟩
      exact ⟨j, ⟨by omega, hjK⟩, hjω⟩
    have hFdom : ∀ᵐ ω ∂P, ∀ k ≤ K, ω ∈ F k → ENNReal.ofReal (sSeq k) ≤ Sfun ω := by
      have hall_ae : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (K + 1),
          (ω ∈ E j → ENNReal.ofReal (sSeq j) ≤ Sfun ω) := by
        rw [Finset.eventually_all]
        intro j hj
        exact hEdom j
      filter_upwards [hall_ae] with ω hω k hk hkF
      simp only [F, Set.mem_iUnion, Finset.mem_Icc] at hkF
      rcases hkF with ⟨j, ⟨hkj, hjK⟩, hjω⟩
      have hjran : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      have h1 := hω j hjran hjω
      exact (ENNReal.ofReal_le_ofReal (hmono_seq hkj)).trans h1
    have htel := trkM7_telescope_integral (P := P) (S := Sfun) (s := sSeq)
      (F := F) (K := K) hs_nonneg hs_mono hFmeas hFnest hFdom
    -- compare `P (F k)` with `P (E k)`
    have hFge : ∀ k ≤ K, ENNReal.ofReal ((δ k) ^ 3 / (2000 * R ^ 3)) ≤ P (F k) := by
      intro k hk
      have hsub : E k ⊆ F k := by
        intro ω hω
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, hω⟩
      exact (hEprob k).trans (measure_mono hsub)
    have hinit_term : ENNReal.ofReal Cprod ≤
        ENNReal.ofReal ((sSeq 0) ^ (3 / 2 : ℝ)) * P (F 0) := by
      have hsub : E 0 ⊆ F 0 := by
        intro ω hω
        exact Set.mem_iUnion₂.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le K⟩, hω⟩
      refine hinit_ge.trans ?_
      exact mul_le_mul_of_nonneg_left (measure_mono hsub)
        zero_le
    have hsum_term : ∀ k ∈ Finset.range K, ENNReal.ofReal ((1 / 2 : ℝ) * Cprod) ≤
        ENNReal.ofReal ((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
          P (F (k + 1)) := by
      intro k hk
      have hkK : k + 1 ≤ K := by
        have := Finset.mem_range.mp hk
        omega
      have hsub : E (k + 1) ⊆ F (k + 1) := by
        intro ω hω
        exact Set.mem_iUnion₂.mpr ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hkK⟩, hω⟩
      refine (hterm_ge k).trans ?_
      exact mul_le_mul_of_nonneg_left (measure_mono hsub)
        zero_le
    have hsum_lower : ∑ k ∈ Finset.range K, ENNReal.ofReal ((1 / 2 : ℝ) * Cprod) ≤
        ∑ k ∈ Finset.range K,
          ENNReal.ofReal ((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
            P (F (k + 1)) :=
      Finset.sum_le_sum fun k hk => hsum_term k hk
    have hsum_const : ∑ k ∈ Finset.range K, ENNReal.ofReal ((1 / 2 : ℝ) * Cprod) =
        ENNReal.ofReal (K * ((1 / 2 : ℝ) * Cprod)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
    have hcombine : ENNReal.ofReal (Cprod + K * ((1 / 2 : ℝ) * Cprod)) ≤
        ENNReal.ofReal (sSeq 0 ^ (3 / 2 : ℝ)) * P (F 0) +
          ∑ k ∈ Finset.range K,
            ENNReal.ofReal (sSeq (k + 1) ^ (3 / 2 : ℝ) - sSeq k ^ (3 / 2 : ℝ)) *
              P (F (k + 1)) := by
      have h1 : 0 ≤ Cprod := hCprodpos.le
      have h2 : 0 ≤ (K : ℝ) * ((1 / 2 : ℝ) * Cprod) := by positivity
      calc ENNReal.ofReal (Cprod + (K : ℝ) * ((1 / 2 : ℝ) * Cprod))
          = ENNReal.ofReal Cprod + ENNReal.ofReal ((K : ℝ) * ((1 / 2 : ℝ) * Cprod)) :=
            ENNReal.ofReal_add h1 h2
        _ ≤ ENNReal.ofReal (sSeq 0 ^ (3 / 2 : ℝ)) * P (F 0) +
            ∑ k ∈ Finset.range K,
              ENNReal.ofReal ((sSeq (k + 1)) ^ (3 / 2 : ℝ) - (sSeq k) ^ (3 / 2 : ℝ)) *
                P (F (k + 1)) :=
          add_le_add hinit_term (hsum_const ▸ hsum_lower)
    exact hcombine.trans htel
  -- conclude the integral is top
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense ?_
  intro r hr
  have hrne : r ≠ ⊤ := hr.ne
  have hr_eq : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrne).symm
  obtain ⟨K, hK⟩ := exists_nat_gt (r.toReal / ((1 / 2 : ℝ) * Cprod))
  have hhalfpos : 0 < (1 / 2 : ℝ) * Cprod := by positivity
  have hKle : r.toReal ≤ Cprod + (K : ℝ) * ((1 / 2 : ℝ) * Cprod) := by
    have h1 : r.toReal < (K : ℝ) * ((1 / 2 : ℝ) * Cprod) := by
      have := (div_lt_iff₀ hhalfpos).mp hK
      simpa [mul_comm] using this
    nlinarith [hCprodpos]
  rw [hr_eq]
  exact (ENNReal.ofReal_le_ofReal hKle).trans (hlower_K K)

end VPFPChaos.Tracking.M7
