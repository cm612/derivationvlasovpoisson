module

public import VPFPChaos.Tracking.H3.FluxNorm

/-!
# M6: exterior flux norm bound via the repaired H3 projection estimate
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.Support

/-- The scalar modulus `‖A(x_i - y_0)‖` used in the exterior projection. -/
noncomputable def trkH3_m6_testPhi (φ : Pos → ℝ) (N : ℕ) (k : ℕ) (i : Fin k)
    (z : Fin k → Phase) (y : Fin 1 → Phase) : ℝ :=
  ‖trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖

lemma trkH3_m6_testPhi_measurable {φ : Pos → ℝ} (N k : ℕ) (i : Fin k)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x)) :
    Measurable (Function.uncurry (trkH3_m6_testPhi φ N k i)) := by
  have hz : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hy : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => p.2 0) :=
    (measurable_pi_apply (0 : Fin 1)).comp measurable_snd
  have hposz : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.1 i).1) :=
    measurable_fst.comp hz
  have hposy : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) => (p.2 0).1) :=
    measurable_fst.comp hy
  have hsub : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      (p.1 i).1 - (p.2 0).1) := hposz.sub hposy
  have hcomp : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
      ‖trkH3_A φ (trkH3_a N) ((p.1 i).1 - (p.2 0).1)‖) :=
    continuous_norm.measurable.comp (hA_meas.comp hsub)
  simpa [trkH3_m6_testPhi, Function.uncurry_def] using hcomp


lemma trkH3_m6_testPhi_measurable_right {φ : Pos → ℝ} (N k : ℕ) (i : Fin k)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x))
    (z : Fin k → Phase) :
    Measurable (fun y : Fin 1 → Phase => trkH3_m6_testPhi φ N k i z y) := by
  have hy0 : Measurable (fun y : Fin 1 → Phase => (y 0).1) :=
    measurable_fst.comp (measurable_pi_apply (0 : Fin 1))
  unfold trkH3_m6_testPhi
  exact continuous_norm.measurable.comp (hA_meas.comp (measurable_const.sub hy0))

/-- The exterior flux profile expressed with the `(k+1)`-marginal density. -/
noncomputable def trkH3_m6_extProfile
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk1 : k + 1 ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (i : Fin k) (z : Fin k → Phase) : Pos :=
  (((n : ℝ) - (k : ℝ)) / (N : ℝ)) •
    ∫ y : Fin 1 → Phase,
      (trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
        (Fin.append z y)) • trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)

/-- Pointwise norm bound of the exterior profile. -/
lemma trkH3_m6_extProfile_norm_le
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    {n : ℕ} (k : ℕ) (hk1 : k + 1 ≤ n) (α : ℝ) (hN1 : 1 ≤ N)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ)
    (i : Fin k) (z : Fin k → Phase) :
    ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖ ≤
      (((n : ℝ) - (k : ℝ)) / (N : ℝ)) *
        ∫ y : Fin 1 → Phase,
          trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
            (Fin.append z y) *
          ‖trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖ := by
  classical
  have hc_nn : 0 ≤ ((n : ℝ) - (k : ℝ)) / (N : ℝ) := by
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hN0 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    exact div_nonneg (by linarith) (by linarith)
  unfold trkH3_m6_extProfile
  rw [norm_smul, Real.norm_of_nonneg hc_nn]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc_nn) ?_
  have hcongr : (∫ y : Fin 1 → Phase,
      ‖(trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append z y)) • trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖
        ∂(volume : Measure (Fin 1 → Phase))) =
      ∫ y : Fin 1 → Phase,
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
          (Fin.append z y) *
        ‖trkH3_A φ (trkH3_a N) ((z i).1 - (y 0).1)‖ ∂(volume : Measure (Fin 1 → Phase)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (trkSupport_trkH3_hdens_nonneg φ m N b M0 T E
      (k + 1) hk1 α u Gfun mfun fIn W Z t s (Fin.append z y))]
  rw [hcongr]

set_option maxHeartbeats 800000 in
/-- The lower Lebesgue integral estimate for the exterior profile, obtained by
the repaired projection estimate. -/
lemma trkH3_m6_extProfile_lintegral_bound
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (hk1 : k + 1 ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam : ℝ → ℝ) (hlam : trkH4_lamODE lam T)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (i : Fin k)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x))
    (hYfin1 : (∫⁻ w : Fin (k + 1) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + 1) w) *
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + 1) w) ∂(volume : Measure (Fin (k + 1) → Phase))) ≠ ⊤)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdual : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin 1 → Phase,
        ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^
          ((q : ℝ) / ((q : ℝ) - 1)) * trkH3_wtensor m (lam T) 1 y)
        ∂(volume : Measure (Fin 1 → Phase)))
        ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) ≤ ENNReal.ofReal Cd) :
    (∫⁻ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≤
      ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s) ^ q := by
  classical
  haveI : SigmaFinite (volume : Measure (Fin 1 → Phase)) := by
    haveI hPh : SigmaFinite (volume : Measure Phase) := by
      change SigmaFinite ((volume : Measure Pos).prod (volume : Measure Pos))
      infer_instance
    infer_instance
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq2)
  have hqnat : (0 : ℕ) < q := by omega
  let hd1 : (Fin (k + 1) → Phase) → ℝ := fun w =>
    trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w
  have hd1_nn : ∀ w, 0 ≤ hd1 w := fun w => trkSupport_trkH3_hdens_nonneg φ m N b M0 T E
    (k + 1) hk1 α u Gfun mfun fIn W Z t s w
  have hd1_meas : Measurable hd1 :=
    trkSupport_trkH3_hdens_measurable φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s
  have hΦ_nn : ∀ (z : Fin k → Phase) (y : Fin 1 → Phase),
      0 ≤ trkH3_m6_testPhi φ N k i z y := fun z y => norm_nonneg _
  have hΦ_meas : Measurable (Function.uncurry (trkH3_m6_testPhi φ N k i)) :=
    trkH3_m6_testPhi_measurable N k i hA_meas
  have hproj := trkSupport_trkH3_projection_Y
    (φ := φ) (m := m) (N := N) (b := b) (M0 := M0) (T := T) (E := E)
    (n := n) (k := k) (hk := hk) (j := 1) (hkj := hk1)
    (q := q) (hq2 := hq2) (hq := hqnat) (α := α) (u := u) (Gfun := Gfun)
    (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (lam := lam) (t := t) (s := s)
    hφ hN hlam ht hs hΦ_nn hΦ_meas hYfin1
  let Dfun : (Fin k → Phase) → ℝ≥0∞ := fun z =>
    (∫⁻ y : Fin 1 → Phase,
      ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^
        ((q : ℝ) / ((q : ℝ) - 1)) * trkH3_wtensor m (lam T) 1 y)
        ∂(volume : Measure (Fin 1 → Phase)))
      ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ)
  have hsup : (⨆ z : Fin k → Phase, Dfun z) ≤ ENNReal.ofReal Cd :=
    iSup_le fun z => hdual z
  let Y : ℝ := trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
  have hY_nn : 0 ≤ Y := trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + 1) hk1 q α u
    Gfun mfun fIn W Z lam t s
  have hproj2 : (∫⁻ z : Fin k → Phase,
      (∫⁻ y : Fin 1 → Phase,
        ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) * hd1 (Fin.append z y) *
          trkH3_m6_testPhi φ N k i z y) ∂(volume : Measure (Fin 1 → Phase))) ^ q *
        ENNReal.ofReal (trkH3_Wcal m q k z)
      ∂(volume : Measure (Fin k → Phase))) ^ (1 / (q : ℝ) : ℝ) ≤
      ENNReal.ofReal (Cd * Y) := by
    refine hproj.trans ?_
    calc
      ENNReal.ofReal Y * (⨆ z : Fin k → Phase, Dfun z) ≤
        ENNReal.ofReal Y * ENNReal.ofReal Cd :=
          mul_le_mul_of_nonneg_left hsup bot_le
      _ = ENNReal.ofReal (Y * Cd) := by rw [ENNReal.ofReal_mul hY_nn]
      _ = ENNReal.ofReal (Cd * Y) := by rw [mul_comm]
  let S : (Fin k → Phase) → ℝ≥0∞ := fun z =>
    ∫⁻ y : Fin 1 → Phase,
      ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) * hd1 (Fin.append z y) *
        trkH3_m6_testPhi φ N k i z y) ∂(volume : Measure (Fin 1 → Phase))
  have hAproj_le : (∫⁻ z : Fin k → Phase, S z ^ q *
      ENNReal.ofReal (trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≤
      (ENNReal.ofReal (Cd * Y)) ^ q := by
    have hpow := ENNReal.rpow_le_rpow hproj2 (le_of_lt hqpos)
    rw [← ENNReal.rpow_mul] at hpow
    have hmul : (1 / (q : ℝ)) * (q : ℝ) = 1 := by field_simp
    rw [hmul, ENNReal.rpow_one, ENNReal.rpow_natCast] at hpow
    exact hpow
  let c : ℝ := ((n : ℝ) - (k : ℝ)) / (N : ℝ)
  have hc_nn : 0 ≤ c := by
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hN0 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact div_nonneg (by linarith) (by linarith)
  -- pointwise estimate on the profile integrand
  have hpoint : ∀ z : Fin k → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
          ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) ≤
      ENNReal.ofReal c ^ q * S z ^ q * ENNReal.ofReal (trkH3_Wcal m q k z) := by
    intro z
    let Ef : ℝ := Real.exp (lam s * trkH3_Hk φ N k z)
    let g : (Fin 1 → Phase) → ℝ := fun y =>
      hd1 (Fin.append z y) * trkH3_m6_testPhi φ N k i z y
    have hEf_nn : 0 ≤ Ef := (Real.exp_pos _).le
    have hg_nn : ∀ y, 0 ≤ g y := fun y => mul_nonneg (hd1_nn _) (hΦ_nn z y)
    have hg_meas : Measurable g := by
      have happ : Measurable (fun y : Fin 1 → Phase => Fin.append z y) :=
        (trkH3_append_measurable k 1).comp (measurable_const.prodMk measurable_id)
      have h1 : Measurable (fun y : Fin 1 → Phase => hd1 (Fin.append z y)) :=
        hd1_meas.comp happ
      have h2 : Measurable (fun y : Fin 1 → Phase => trkH3_m6_testPhi φ N k i z y) :=
        trkH3_m6_testPhi_measurable_right N k i hA_meas z
      exact h1.mul h2
    have h1point : ENNReal.ofReal (Ef * ∫ y : Fin 1 → Phase, g y
        ∂(volume : Measure (Fin 1 → Phase))) ≤ S z := by
      rw [← integral_const_mul Ef g]
      have hI := trkH3_m6_ofReal_integral_le_lintegral
        (f := fun y : Fin 1 → Phase => Ef * g y)
        (measurable_const.mul hg_meas) (fun y => mul_nonneg hEf_nn (hg_nn y))
      refine hI.trans ?_
      unfold S
      refine lintegral_mono fun y => ?_
      rw [show Ef * g y = Ef * hd1 (Fin.append z y) *
          trkH3_m6_testPhi φ N k i z y by
        unfold g
        rw [mul_assoc]]
    have hprof := trkH3_m6_extProfile_norm_le φ m N b M0 T E k hk1 α (by omega : 1 ≤ N)
      u Gfun mfun fIn W Z t s i z
    have hprof_scaled : Ef * ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
        fIn W Z t s i z‖ ≤ c * (Ef * ∫ y : Fin 1 → Phase, g y
          ∂(volume : Measure (Fin 1 → Phase))) := by
      calc Ef * ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
            fIn W Z t s i z‖
          ≤ Ef * (c * ∫ y : Fin 1 → Phase, g y
              ∂(volume : Measure (Fin 1 → Phase))) := by
            refine mul_le_mul_of_nonneg_left ?_ hEf_nn
            simpa [g, trkH3_m6_testPhi] using hprof
        _ = c * (Ef * ∫ y : Fin 1 → Phase, g y
              ∂(volume : Measure (Fin 1 → Phase))) := by ring
    have hA_nn : 0 ≤ Ef * ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
        fIn W Z t s i z‖ := mul_nonneg hEf_nn (norm_nonneg _)
    have hB_nn : 0 ≤ Ef * ∫ y : Fin 1 → Phase, g y
        ∂(volume : Measure (Fin 1 → Phase)) :=
      mul_nonneg hEf_nn (integral_nonneg hg_nn)
    have hgW : 0 ≤ trkH3_Wcal m q k z := trkH3_m6_Wcal_nonneg m q k z
    have hpowers : (Ef * ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z‖) ^ q ≤ c ^ q * (Ef * ∫ y : Fin 1 → Phase, g y
            ∂(volume : Measure (Fin 1 → Phase))) ^ q := by
      calc _ ≤ (c * (Ef * ∫ y : Fin 1 → Phase, g y
              ∂(volume : Measure (Fin 1 → Phase)))) ^ q :=
            pow_le_pow_left₀ hA_nn hprof_scaled q
        _ = c ^ q * (Ef * ∫ y : Fin 1 → Phase, g y
              ∂(volume : Measure (Fin 1 → Phase))) ^ q := mul_pow _ _ q
    have hreal_le : (Ef * ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z‖) ^ q * trkH3_Wcal m q k z ≤
        c ^ q * (Ef * ∫ y : Fin 1 → Phase, g y
          ∂(volume : Measure (Fin 1 → Phase))) ^ q * trkH3_Wcal m q k z :=
      mul_le_mul_of_nonneg_right hpowers hgW
    have hgoal_eq : (Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z =
        (Ef * ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun
          fIn W Z t s i z‖) ^ q * trkH3_Wcal m q k z := rfl
    rw [hgoal_eq]
    refine (ENNReal.ofReal_le_ofReal hreal_le).trans ?_
    have hmul1 : ENNReal.ofReal (c ^ q * (Ef * ∫ y : Fin 1 → Phase, g y
          ∂(volume : Measure (Fin 1 → Phase))) ^ q * trkH3_Wcal m q k z) =
        ENNReal.ofReal c ^ q *
          (ENNReal.ofReal (Ef * ∫ y : Fin 1 → Phase, g y
            ∂(volume : Measure (Fin 1 → Phase)))) ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hc_nn q) (pow_nonneg hB_nn q))]
      rw [ENNReal.ofReal_mul (pow_nonneg hc_nn q)]
      rw [ENNReal.ofReal_pow hc_nn, ENNReal.ofReal_pow hB_nn]
    rw [hmul1]
    have hpowle : (ENNReal.ofReal (Ef * ∫ y : Fin 1 → Phase, g y
          ∂(volume : Measure (Fin 1 → Phase)))) ^ q ≤ S z ^ q :=
      pow_le_pow_left' h1point q
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpowle bot_le) bot_le
  -- integrate the pointwise bound
  have hmeasSW : Measurable (fun z : Fin k → Phase =>
      S z ^ q * ENNReal.ofReal (trkH3_Wcal m q k z)) := by
    have hS_meas : Measurable S := by
      have hHk_meas : Measurable (trkH3_Hk φ N k) :=
        trkSupport_trkH3_Hk_measurable hφ (by omega : 1 ≤ N) k
      have hExp : Measurable (fun z : Fin k → Phase =>
          Real.exp (lam s * trkH3_Hk φ N k z)) :=
        Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)
      have hun : Measurable (Function.uncurry fun (z : Fin k → Phase)
          (y : Fin 1 → Phase) =>
          ENNReal.ofReal (Real.exp (lam s * trkH3_Hk φ N k z) *
            hd1 (Fin.append z y) * trkH3_m6_testPhi φ N k i z y)) := by
        have h1 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
            Real.exp (lam s * trkH3_Hk φ N k p.1)) := hExp.comp measurable_fst
        have h2 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
            hd1 (Fin.append p.1 p.2)) := hd1_meas.comp (trkH3_append_measurable k 1)
        have h3 : Measurable (fun p : (Fin k → Phase) × (Fin 1 → Phase) =>
            trkH3_m6_testPhi φ N k i p.1 p.2) := hΦ_meas
        exact ENNReal.measurable_ofReal.comp ((h1.mul h2).mul h3)
      unfold S
      exact Measurable.lintegral_prod_right (ν := (volume : Measure (Fin 1 → Phase))) hun
    exact (hS_meas.pow_const q).mul (ENNReal.measurable_ofReal.comp
      (trkH3_m6_Wcal_measurable m q k))
  calc (∫⁻ z : Fin k → Phase,
        ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N k z) *
          ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
          trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase)))
      ≤ ∫⁻ z : Fin k → Phase, ENNReal.ofReal c ^ q * S z ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z) := lintegral_mono hpoint
    _ = ∫⁻ z : Fin k → Phase, ENNReal.ofReal c ^ q *
          (S z ^ q * ENNReal.ofReal (trkH3_Wcal m q k z)) := by
          refine lintegral_congr fun z => ?_
          ring
    _ = ENNReal.ofReal c ^ q * ∫⁻ z : Fin k → Phase, S z ^ q *
          ENNReal.ofReal (trkH3_Wcal m q k z) :=
          lintegral_const_mul (f := fun z => S z ^ q *
            ENNReal.ofReal (trkH3_Wcal m q k z)) (ENNReal.ofReal c ^ q) hmeasSW
    _ ≤ ENNReal.ofReal c ^ q * (ENNReal.ofReal (Cd * Y)) ^ q :=
          mul_le_mul_of_nonneg_left hAproj_le bot_le
    _ = (ENNReal.ofReal c * ENNReal.ofReal (Cd * Y)) ^ q := by rw [mul_pow]
    _ = ENNReal.ofReal (c * (Cd * Y)) ^ q := by rw [← ENNReal.ofReal_mul hc_nn]
    _ = ENNReal.ofReal (c * Cd * Y) ^ q := by rw [show c * (Cd * Y) = c * Cd * Y by ring]

/-- **Exterior flux norm bound** for a fixed retained label `i`. -/
theorem trkH3_m6_fluxNorm_ext_bound
    {φ : Pos → ℝ} (hφ : trkH3_Mollifier φ) {m : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (hk1 : k + 1 ≤ n) (i : Fin k) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} {q : ℕ} (hq2 : 2 ≤ q)
    (lam : ℝ → ℝ) (hlam : trkH4_lamODE lam T)
    (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) t)
    (hA_meas : Measurable (fun x : Pos => trkH3_A φ (trkH3_a N) x))
    (hYfin1 : (∫⁻ w : Fin (k + 1) → Phase,
      ENNReal.ofReal ((Real.exp (lam s * trkH3_Hk φ N (k + 1) w) *
        trkH3_hdens φ m N b M0 T E (k + 1) hk1 α u Gfun mfun fIn W Z t s w) ^ q *
        trkH3_Wcal m q (k + 1) w) ∂(volume : Measure (Fin (k + 1) → Phase))) ≠ ⊤)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdual : ∀ z : Fin k → Phase,
      (∫⁻ y : Fin 1 → Phase,
        ENNReal.ofReal (trkH3_m6_testPhi φ N k i z y ^
          ((q : ℝ) / ((q : ℝ) - 1)) * trkH3_wtensor m (lam T) 1 y)
        ∂(volume : Measure (Fin 1 → Phase)))
        ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ) ≤ ENNReal.ofReal Cd)
    {J : (Fin k → Phase) → Pos} (hJm : Measurable J)
    (hJ_eq : J =ᵐ[volume] trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun
      mfun fIn W Z t s i)
    (hIntJ : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase))) :
    trkH3_fluxNorm φ m N q lam s k J ≤
      (((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hq2)
  have hlin_eq : (∫⁻ z : Fin k → Phase, ENNReal.ofReal
      ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) =
      (∫⁻ z : Fin k → Phase, ENNReal.ofReal
      ((Real.exp (lam s * trkH3_Hk φ N k z) *
        ‖trkH3_m6_extProfile φ m N b M0 T E k hk1 α u Gfun mfun fIn W Z t s i z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hJ_eq] with z hz
    rw [hz]
  have hlin_base := trkH3_m6_extProfile_lintegral_bound
    (hφ := hφ) (hN := hN) (φ := φ) (m := m) (N := N) (b := b) (M0 := M0) (T := T) (E := E)
    (n := n) (k := k) (hk := hk) (hk1 := hk1) (α := α) (u := u) (Gfun := Gfun)
    (mfun := mfun) (fIn := fIn) (W := W) (Z := Z) (t := t) (s := s) (q := q)
    (hq2 := hq2) (lam := lam) (hlam := hlam) (ht := ht) (hs := hs) (i := i)
    (hA_meas := hA_meas) (hYfin1 := hYfin1) (hCd := hCd) (hdual := hdual)
  have hlin_le : (∫⁻ z : Fin k → Phase, ENNReal.ofReal
      ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≤
      ENNReal.ofReal ((((n : ℝ) - (k : ℝ)) / (N : ℝ)) * Cd *
        trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s) ^ q := by
    rw [hlin_eq]
    exact hlin_base
  have hlin_ne_top : (∫⁻ z : Fin k → Phase, ENNReal.ofReal
      ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hlin_le
  have hIntJ' : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) := by
    have hHk_meas : Measurable (trkH3_Hk φ N k) :=
      trkSupport_trkH3_Hk_measurable hφ (by omega : 1 ≤ N) k
    have hmeas : Measurable (fun z : Fin k → Phase =>
        (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
          trkH3_Wcal m q k z) :=
      (((Real.continuous_exp.measurable.comp (measurable_const.mul hHk_meas)).mul
        (continuous_norm.measurable.comp hJm)).pow_const q).mul
        (trkH3_m6_Wcal_measurable m q k)
    exact trkH3_m6_integrable_of_lintegral_ofReal_ne_top hmeas (fun z =>
      mul_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) q)
        (trkH3_m6_Wcal_nonneg m q k z)) hlin_ne_top
  have hIntJ_eq : Integrable (fun z : Fin k → Phase =>
      (Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
        trkH3_Wcal m q k z) (volume : Measure (Fin k → Phase)) := hIntJ
  have hflux_eq : ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k J) =
      (∫⁻ z : Fin k → Phase, ENNReal.ofReal
        ((Real.exp (lam s * trkH3_Hk φ N k z) * ‖J z‖) ^ q *
          trkH3_Wcal m q k z) ∂(volume : Measure (Fin k → Phase))) ^
        (1 / (q : ℝ) : ℝ) := by
    exact trkH3_m6_ofReal_fluxNorm_eq_lintegral_fun (φ := φ) (m := m) (N := N) (q := q)
      hq2 lam s k (J := J) hIntJ_eq
  let Y : ℝ := trkH3_Y φ m N b M0 T E (k + 1) hk1 q α u Gfun mfun fIn W Z lam t s
  have hY_nn : 0 ≤ Y := trkSupport_trkH3_Y_nonneg φ m N b M0 T E (k + 1) hk1 q α u
    Gfun mfun fIn W Z lam t s
  let c : ℝ := ((n : ℝ) - (k : ℝ)) / (N : ℝ)
  have hc_nn : 0 ≤ c := by
    have hnk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hN0 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    exact div_nonneg (by linarith) (by linarith)
  have hbound_ofReal : ENNReal.ofReal (trkH3_fluxNorm φ m N q lam s k J) ≤
      ENNReal.ofReal (c * Cd * Y) := by
    rw [hflux_eq]
    refine (ENNReal.rpow_le_rpow hlin_le (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))).trans ?_
    have hshow : (ENNReal.ofReal (c * Cd * Y) ^ q) ^ (1 / (q : ℝ) : ℝ) =
        ENNReal.ofReal (c * Cd * Y) := by
      rw [← ENNReal.rpow_natCast (ENNReal.ofReal (c * Cd * Y)) q]
      rw [← ENNReal.rpow_mul]
      rw [show (q : ℝ) * (1 / (q : ℝ)) = 1 by field_simp]
      rw [ENNReal.rpow_one]
    rw [hshow]
  have hRnn : 0 ≤ c * Cd * Y := mul_nonneg (mul_nonneg hc_nn hCd) hY_nn
  have hreal := (ENNReal.ofReal_le_ofReal_iff hRnn).mp hbound_ofReal
  simpa [c, Y, mul_assoc] using hreal

end VPFPChaos.Tracking.H3
