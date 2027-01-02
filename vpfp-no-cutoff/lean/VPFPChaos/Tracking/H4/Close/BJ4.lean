module

public import VPFPChaos.Tracking.H4.Close.BJ3

/-!
# The flux majorant in lintegral form

`trkH4b_flux_lint`: with `n ≤ N`, the integral of `wt · ψ(Z_{1..k}) · (B + N^{-1} Σ_{j ≥ k} |A(x_i - x_j)|)`
against the sample law is at most `∫ ψ (B h_k + e^L A_k) dz`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

theorem trkH4b_flux_lint (φ : Pos → ℝ) (hφ : trkH2_Mollifier φ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n k : ℕ} (hkn : k ≤ n) (hk1 : k + 1 ≤ n) (hN : 2 ≤ N) (hnN : n ≤ N)
    (hB0 : 0 ≤ trkH2_B b N)
    (α : ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    {ν : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    [IsProbabilityMeasure (initialMeasure fIn)]
    (hν : 0 < ν) (hT : 0 ≤ T) (hW : IsWienerMeasure W)
    {Z : Config n × Noise n → ℝ → Config n}
    (hZ : ∀ᵐ ω ∂(sampleLaw n fIn W), trkH4_IsSolN N ν T ω.1 ω.2 (Z ω))
    {t s L : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (htT : t ≤ T)
    (hL : ∀ z : Phase, |α * (u s z - mfun t)| ≤ L)
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s)]
    [IsFiniteMeasure (trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s)]
    {D₀ D₁ : ℝ≥0∞}
    (hle0 : trkH4_hk φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s
      ≤ D₀ • (volume : Measure (Fin k → Phase)))
    (hle1 : trkH4_hk φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
      ≤ D₁ • (volume : Measure (Fin (k + 1) → Phase)))
    (hZmAll : ∀ j : Fin n, AEMeasurable (fun ω => Z ω s j) (sampleLaw n fIn W))
    (hWm0 : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    (hWm1 : AEMeasurable (fun ω => ENNReal.ofReal
      (trkH4_weight φ m N b M0 T E (k + 1) hk1 α u Gfun mfun Z t s ω)) (sampleLaw n fIn W))
    (i : Fin k) {ψ : (Fin k → Phase) → ℝ} (hψm : Measurable ψ) (hψ0 : ∀ z, 0 ≤ ψ z) :
    ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)) * trkH4b_fluxMaj φ b N hkn i (Z ω s))
        ∂(sampleLaw n fIn W)
      ≤ ∫⁻ z, ENNReal.ofReal (ψ z) * (ENNReal.ofReal (trkH2_B b N)
          * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z)
          + ENNReal.ofReal (Real.exp L) * trkH4b_Ak φ N i
              (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z) := by
  have hn : 0 < n := by omega
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hzk : AEMeasurable (fun ω => fun a : Fin k => Z ω s (Fin.castLE hkn a))
      (sampleLaw n fIn W) :=
    aemeasurable_pi_lambda (fun a : Fin k => hZmAll (Fin.castLE hkn a))
  have hp : AEMeasurable (fun ω => ENNReal.ofReal
      (ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)))) (sampleLaw n fIn W) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hψm.comp_aemeasurable hzk)
  have hA' : Measurable (fun x : Pos => ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) x‖) :=
    ENNReal.measurable_ofReal.comp
      (VPFPChaos.Tracking.H2.Close.trkH2f_A_meas hφ (by omega : 1 ≤ N)).norm
  -- the `A`-values at the pairs `(i, j)`
  set Gy : (Fin k → Phase) → Phase → ℝ≥0∞ := fun z y =>
    ENNReal.ofReal (ψ z) * ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((z i).1 - y.1)‖ with hGy
  set jk : Fin n := ⟨k, by omega⟩ with hjk
  -- pointwise splitting of the majorant
  have hreal : ∀ ω, trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)) * trkH4b_fluxMaj φ b N hkn i (Z ω s)
      = trkH2_B b N * (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
            * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)))
          + ∑ j : Fin n, if k ≤ (j : ℕ) then (N : ℝ)⁻¹ * (trkH4_weight φ m N b M0 T E k hkn α u
              Gfun mfun Z t s ω * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a))
              * ‖trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hkn i)).1 - (Z ω s j).1)‖) else 0 := by
    intro ω
    unfold trkH4b_fluxMaj
    rw [mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
  have hwnn : ∀ ω, 0 ≤ trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω := by
    intro ω
    rw [← trkH4b_weight_eq φ m N b M0 T E hkn α u Gfun mfun]
    exact trkH4b_weight_nonneg hkn ω
  have hpt : ∀ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)) * trkH4b_fluxMaj φ b N hkn i (Z ω s))
      = ENNReal.ofReal (trkH2_B b N)
          * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * ENNReal.ofReal (ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a))))
        + ∑ j : Fin n, (if k ≤ (j : ℕ) then
            ENNReal.ofReal (N : ℝ)⁻¹ * (ENNReal.ofReal
              (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s j))
          else 0) := by
    intro ω
    have ha := hwnn ω
    have hp0 := hψ0 (fun a : Fin k => Z ω s (Fin.castLE hkn a))
    have hnn : ∀ j : Fin n, 0 ≤ (if k ≤ (j : ℕ) then (N : ℝ)⁻¹ * (trkH4_weight φ m N b M0 T E k hkn α u
              Gfun mfun Z t s ω * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a))
              * ‖trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hkn i)).1 - (Z ω s j).1)‖) else 0) := by
      intro j
      split_ifs
      · exact mul_nonneg (inv_nonneg.2 hNr.le)
          (mul_nonneg (mul_nonneg ha hp0) (norm_nonneg _))
      · exact le_rfl
    rw [hreal ω, ENNReal.ofReal_add (mul_nonneg hB0 (mul_nonneg ha hp0))
      (Finset.sum_nonneg fun j _ => hnn j), ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j,
      ENNReal.ofReal_mul hB0, ENNReal.ofReal_mul ha]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · simp only [hGy]
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hNr.le), ENNReal.ofReal_mul (mul_nonneg ha hp0),
        ENNReal.ofReal_mul ha]
      ring
    · simp
  -- measurability
  have hψe : Measurable (fun x => ENNReal.ofReal (ψ x)) :=
    ENNReal.measurable_ofReal.comp hψm
  have hhk := trkH4b_hdens_measurable φ m N b M0 T E hkn α u Gfun mfun fIn W Z t s
  have hhk1 : Measurable (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)
  have hAk := trkH4b_Ak_measurable φ hφ N (by omega) i hhk1
  -- the exchange value `V`
  set V : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
      * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s jk) ∂(sampleLaw n fIn W) with hVdef
  have hcN : ENNReal.ofReal (N : ℝ)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hIj : ∀ j : Fin n, ∫⁻ ω, (if k ≤ (j : ℕ) then ENNReal.ofReal (N : ℝ)⁻¹
        * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s j)) else 0)
        ∂(sampleLaw n fIn W) ≤ ENNReal.ofReal (N : ℝ)⁻¹ * V := by
    intro j
    by_cases hj : k ≤ (j : ℕ)
    · simp only [if_pos hj]
      rw [lintegral_const_mul' _ _ hcN, hVdef]
      have hex := trkH4b_exch_single φ m N b M0 T E hkn α u Gfun mfun hNpos hn hν hT hW hZ hs htT
        Gy (i := jk) (j := j) le_rfl hj
      rw [← hex]
    · simp only [if_neg hj, lintegral_zero]
      exact zero_le
  have hnc : (n : ℝ≥0∞) * ENNReal.ofReal (N : ℝ)⁻¹ ≤ 1 := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_one.2 ?_
    rw [← div_eq_mul_inv, div_le_one hNr]
    exact_mod_cast hnN
  have hsumV : ∑ j : Fin n, ∫⁻ ω, (if k ≤ (j : ℕ) then ENNReal.ofReal (N : ℝ)⁻¹
        * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s j)) else 0)
        ∂(sampleLaw n fIn W) ≤ V := by
    calc _ ≤ ∑ _j : Fin n, ENNReal.ofReal (N : ℝ)⁻¹ * V :=
          Finset.sum_le_sum fun j _ => hIj j
      _ = (n : ℝ≥0∞) * (ENNReal.ofReal (N : ℝ)⁻¹ * V) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((n : ℝ≥0∞) * ENNReal.ofReal (N : ℝ)⁻¹) * V := by ring
      _ ≤ 1 * V := mul_le_mul_of_nonneg_right hnc zero_le
      _ = V := one_mul V
  -- domination at level `k+1` for `V`
  have hA' : Measurable (fun x : Pos => ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) x‖) := hA'
  set F : (Fin k → Phase) × (Fin 1 → Phase) → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (ψ q.1) * ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((q.1 i).1 - (q.2 0).1)‖
    with hFdef
  have hFm : Measurable F := by
    refine Measurable.mul (ENNReal.measurable_ofReal.comp (hψm.comp measurable_fst)) ?_
    have m1 : Measurable (fun q : (Fin k → Phase) × (Fin 1 → Phase) => (q.1 i).1) :=
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
    have m2 : Measurable (fun q : (Fin k → Phase) × (Fin 1 → Phase) => (q.2 0).1) :=
      measurable_fst.comp ((measurable_pi_apply 0).comp measurable_snd)
    exact hA'.comp (m1.sub m2)
  have hdom := trkH4b_domination φ m N b M0 T E hkn hk1 α u Gfun mfun hL (D := D₁) hle1
    (fun q => hZmAll _) hWm1 MeasurableSet.univ F hFm
  have hdomL : ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
        * Set.univ.indicator (fun _ => (1 : ℝ≥0∞)) (fun a : Fin k => Z ω s (Fin.castLE hkn a))
        * F ((fun a : Fin k => Z ω s (Fin.castLE hkn a)),
            (fun a : Fin 1 => Z ω s (Fin.castLE hk1 (Fin.natAdd k a))))
        ∂(sampleLaw n fIn W) = V := by
    rw [hVdef]
    refine lintegral_congr fun ω => ?_
    have hy : Z ω s (Fin.castLE hk1 (Fin.natAdd k (0 : Fin 1))) = Z ω s jk := rfl
    simp only [hFdef, Set.indicator_univ, mul_one]
    rw [hy]
  have hdomR : ∫⁻ z in Set.univ, (∫⁻ y : Fin 1 → Phase, F (z, y) * ENNReal.ofReal
        (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s (Fin.append z y))
        ∂(volume : Measure (Fin 1 → Phase)))
        ∂(volume : Measure (Fin k → Phase))
      = ∫⁻ z, ENNReal.ofReal (ψ z) * trkH4b_Ak φ N i
          (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z := by
    rw [Measure.restrict_univ]
    refine lintegral_congr fun z => ?_
    rw [trkH4b_Ak, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y => ?_
    rw [hFdef]
    ring
  have hdomV : V ≤ ENNReal.ofReal (Real.exp L) * ∫⁻ z, ENNReal.ofReal (ψ z) * trkH4b_Ak φ N i
          (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z := by
    rw [hdomL, hdomR] at hdom
    simpa using hdom
  -- the `B`-part by the density identity at level `k`
  have hB := trkH4b_density_id φ m N b M0 T E hkn α u Gfun mfun (D := D₀) hle0
    (fun i => hZmAll (Fin.castLE hkn i)) hWm0 (fun x => ENNReal.ofReal (ψ x)) hψe
  have hsplit : ∫⁻ ω, (ENNReal.ofReal (trkH2_B b N)
          * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * ENNReal.ofReal (ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)))))
        ∂(sampleLaw n fIn W)
      = ENNReal.ofReal (trkH2_B b N) * ∫⁻ z, ENNReal.ofReal (ψ z)
          * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
  -- assembly
  have hAE : AEMeasurable (fun ω => ENNReal.ofReal (trkH2_B b N)
      * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * ENNReal.ofReal (ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)))))
      (sampleLaw n fIn W) :=
    aemeasurable_const.mul (hWm0.mul hp)
  have hIjm : ∀ j : Fin n, AEMeasurable (fun ω => if k ≤ (j : ℕ) then ENNReal.ofReal (N : ℝ)⁻¹
        * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
          * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s j)) else 0)
        (sampleLaw n fIn W) := by
    intro j
    by_cases hj : k ≤ (j : ℕ)
    · simp only [if_pos hj]
      refine aemeasurable_const.mul (hWm0.mul ?_)
      have hA2 : AEMeasurable (fun ω => ENNReal.ofReal ‖trkH2_A φ (trkH2_a N) ((Z ω s (Fin.castLE hkn i)).1 - (Z ω s j).1)‖) (sampleLaw n fIn W) :=
        (hA'.comp_aemeasurable (((measurable_fst.comp_aemeasurable (hZmAll (Fin.castLE hkn i))).sub
          (measurable_fst.comp_aemeasurable (hZmAll j)))))
      simp only [hGy]
      exact hp.mul hA2
    · simp only [if_neg hj]
      exact aemeasurable_const
  have hI : ∫⁻ ω, ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω
        * ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a)) * trkH4b_fluxMaj φ b N hkn i (Z ω s))
        ∂(sampleLaw n fIn W)
      = ∫⁻ ω, (ENNReal.ofReal (trkH2_B b N)
          * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * ENNReal.ofReal (ψ (fun a : Fin k => Z ω s (Fin.castLE hkn a))))
          + ∑ j : Fin n, (if k ≤ (j : ℕ) then ENNReal.ofReal (N : ℝ)⁻¹
            * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s j))
          else 0)) ∂(sampleLaw n fIn W) :=
    lintegral_congr fun ω => hpt ω
  have hsumInt : ∫⁻ ω, ∑ j : Fin n, (if k ≤ (j : ℕ) then ENNReal.ofReal (N : ℝ)⁻¹
            * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s j))
          else 0) ∂(sampleLaw n fIn W)
      = ∑ j : Fin n, ∫⁻ ω, (if k ≤ (j : ℕ) then ENNReal.ofReal (N : ℝ)⁻¹
            * (ENNReal.ofReal (trkH4_weight φ m N b M0 T E k hkn α u Gfun mfun Z t s ω)
              * Gy (fun a : Fin k => Z ω s (Fin.castLE hkn a)) (Z ω s j))
          else 0) ∂(sampleLaw n fIn W) :=
    trkH4b_lint_sum Finset.univ _ fun j _ => hIjm j
  have hcB : ENNReal.ofReal (trkH2_B b N) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcL : ENNReal.ofReal (Real.exp L) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hRHS : (∫⁻ z, ENNReal.ofReal (ψ z) * (ENNReal.ofReal (trkH2_B b N)
          * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z)
          + ENNReal.ofReal (Real.exp L) * trkH4b_Ak φ N i
              (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z))
      = ENNReal.ofReal (trkH2_B b N) * (∫⁻ z, ENNReal.ofReal (ψ z)
          * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z))
        + ENNReal.ofReal (Real.exp L) * (∫⁻ z, ENNReal.ofReal (ψ z) * trkH4b_Ak φ N i
          (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z) := by
    have e : ∀ z, ENNReal.ofReal (ψ z) * (ENNReal.ofReal (trkH2_B b N)
          * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z)
          + ENNReal.ofReal (Real.exp L) * trkH4b_Ak φ N i
              (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z)
        = ENNReal.ofReal (trkH2_B b N) * (ENNReal.ofReal (ψ z)
          * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z))
        + ENNReal.ofReal (Real.exp L) * (ENNReal.ofReal (ψ z) * trkH4b_Ak φ N i
          (trkH4_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s) z) := fun z => by ring
    have h1 : Measurable (fun z => ENNReal.ofReal (trkH2_B b N) * (ENNReal.ofReal (ψ z)
        * ENNReal.ofReal (trkH4_hdens φ m N b M0 T E k hkn α u Gfun mfun fIn W Z t s z))) :=
      measurable_const.mul (hψe.mul hhk)
    rw [lintegral_congr e, lintegral_add_left' h1.aemeasurable,
      lintegral_const_mul' _ _ hcB, lintegral_const_mul' _ _ hcL]
    try rfl
  rw [hI, lintegral_add_left' hAE, hsplit, hsumInt]
  refine le_trans (add_le_add le_rfl hsumV) ?_
  rw [hRHS]
  exact add_le_add le_rfl hdomV

end VPFPChaos.Tracking.H4.Close
