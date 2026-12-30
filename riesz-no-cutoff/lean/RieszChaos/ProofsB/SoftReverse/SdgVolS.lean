module

public import RieszChaos.ProofsB.SoftReverse.SdgVolH

/-! # The abstract Volterra step for the row bound (prefix `sdg_`, item (1))

For a Volterra identity `P0 z z' = ∫_s^t (b_u(z,z') - ∫_w (W_u(w,z) P_u(w,z') + P_u(z,w) W_u(w,z')))`
with globally continuous `W, P, b` and the induction hypothesis `∫_{z'} P_u(w,z')² ≤ Φ(t-u)`, the
row norm satisfies `∫_{z'} P0(z,z')² ≤ 3 ∫_{z'} (∫_s^t b)² + 6 L² (t-s) ∫_s^t Φ(t-u) du`.
The two `W`-terms are Schur bounds (`sdg_L2_left`, `sdg_L2_right`), the time integral is
Cauchy-Schwarz (`sdg_int_cs`) and Fubini (`sdg_fubini_int`). -/

@[expose] public section

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- The first `W`-term `∫_w W_u(w,z) P_u(w,z') dμ(w)`. -/
noncomputable def sdgA (μ : Measure Phase) (Wf Pf : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) : ℝ :=
  ∫ w, Wf u w z * Pf u w z' ∂μ

/-- The second `W`-term `∫_w P_u(z,w) W_u(w,z') dμ(w)`. -/
noncomputable def sdgB (μ : Measure Phase) (Wf Pf : ℝ → Phase → Phase → ℝ) (u : ℝ) (z z' : Phase) : ℝ :=
  ∫ w, Pf u z w * Wf u w z' ∂μ

lemma sdg_param_int {X : Type*} [TopologicalSpace X] (K : X → ℝ → ℝ) (hK : Continuous (fun p : X × ℝ => K p.1 p.2))
    (s t : ℝ) : Continuous (fun x => ∫ u in s..t, K x u) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hK s t

/-- A bounded integrand gives a bounded interval integral. -/
lemma sdg_ibd {f : ℝ → ℝ} {s t B : ℝ} (hst : s ≤ t) (hf : ∀ u ∈ uIcc s t, |f u| ≤ B) :
    |∫ u in s..t, f u| ≤ B * (t - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := B)
    (f := f) (fun u hu => by
      rw [uIoc_of_le hst] at hu
      rw [Real.norm_eq_abs]
      apply hf
      rw [uIcc_of_le hst]
      exact ⟨le_of_lt hu.1, hu.2⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hst)] at h
  exact h

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

lemma sq3_bound (x y w : ℝ) : (x - y - w) ^ 2 ≤ 3 * x ^ 2 + 3 * y ^ 2 + 3 * w ^ 2 := by
  nlinarith [sq_nonneg (x + y), sq_nonneg (x + w), sq_nonneg (y - w)]

theorem sdg_volterra_step {Wf Pf bf : ℝ → Phase → Phase → ℝ} {Φ : ℝ → ℝ}
    (hWc : Continuous (fun p : ℝ × Phase × Phase => Wf p.1 p.2.1 p.2.2))
    (hPc : Continuous (fun p : ℝ × Phase × Phase => Pf p.1 p.2.1 p.2.2))
    (hbc : Continuous (fun p : ℝ × Phase × Phase => bf p.1 p.2.1 p.2.2))
    {BW BP Bb : ℝ} (hWB : ∀ u w z, |Wf u w z| ≤ BW) (hPB : ∀ u w z, |Pf u w z| ≤ BP)
    (hbB : ∀ u z z', |bf u z z'| ≤ Bb)
    {s t L : ℝ} (hst : s ≤ t) (hL0 : 0 ≤ L)
    (hLc : ∀ u ∈ uIcc s t, ∀ z', ∫ w, |Wf u w z'| ∂μ ≤ L)
    (hLr : ∀ u ∈ uIcc s t, ∀ w, ∫ z', |Wf u w z'| ∂μ ≤ L)
    (hΦc : Continuous Φ) (hΦ0 : ∀ σ ∈ uIcc 0 (t - s), 0 ≤ Φ σ)
    (hIH : ∀ u ∈ uIcc s t, ∀ w, ∫ z', Pf u w z' ^ 2 ∂μ ≤ Φ (t - u))
    {P0 : Phase → Phase → ℝ}
    (hvol : ∀ z z', P0 z z' = ∫ u in s..t, (bf u z z'
      - ∫ w, (Wf u w z * Pf u w z' + Pf u z w * Wf u w z') ∂μ))
    (z : Phase) :
    ∫ z', P0 z z' ^ 2 ∂μ ≤ 3 * ∫ z', (∫ u in s..t, bf u z z') ^ 2 ∂μ
      + 6 * L ^ 2 * (t - s) * ∫ u in s..t, Φ (t - u) := by
  have hBW : 0 ≤ BW := (abs_nonneg _).trans (hWB 0 0 0)
  have hBP : 0 ≤ BP := (abs_nonneg _).trans (hPB 0 0 0)
  have hIcc : ∀ u ∈ uIcc s t, s ≤ u ∧ u ≤ t := fun u hu => by
    rw [uIcc_of_le hst] at hu; exact hu
  have hΦ0' : ∀ u ∈ uIcc s t, 0 ≤ Φ (t - u) := fun u hu => by
    apply hΦ0
    rw [uIcc_of_le (sub_nonneg.2 hst)]
    exact ⟨sub_nonneg.2 (hIcc u hu).2, by linarith [(hIcc u hu).1]⟩
  have hWu : ∀ u : ℝ, Continuous (fun q : Phase × Phase => Wf u q.1 q.2) := fun u =>
    hWc.comp (continuous_const.prodMk continuous_id)
  have hPu : ∀ u : ℝ, Continuous (fun q : Phase × Phase => Pf u q.1 q.2) := fun u =>
    hPc.comp (continuous_const.prodMk continuous_id)
  -- the two `W`-terms, as functions of `(u, z')`
  have hAj : ∀ z : Phase, Continuous (fun p : ℝ × Phase => sdgA μ Wf Pf p.1 z p.2) := fun z => by
    have c1 : Continuous (fun q : (ℝ × Phase) × Phase => (q.1.1, (q.2, z))) :=
      (continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const)
    have c2 : Continuous (fun q : (ℝ × Phase) × Phase => (q.1.1, (q.2, q.1.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact sdg_cont_joint (μ := μ) (fun p w => Wf p.1 w z * Pf p.1 w p.2)
      ((hWc.comp c1).mul (hPc.comp c2)) (B := BW * BP) (fun (p : ℝ × Phase) (w : Phase) => by
        rw [abs_mul]; exact mul_le_mul (hWB _ _ _) (hPB _ _ _) (abs_nonneg _) hBW)
  have hBj : ∀ z : Phase, Continuous (fun p : ℝ × Phase => sdgB μ Wf Pf p.1 z p.2) := fun z => by
    have c1 : Continuous (fun q : (ℝ × Phase) × Phase => (q.1.1, (z, q.2))) :=
      (continuous_fst.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    have c2 : Continuous (fun q : (ℝ × Phase) × Phase => (q.1.1, (q.2, q.1.2))) :=
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    exact sdg_cont_joint (μ := μ) (fun p w => Pf p.1 z w * Wf p.1 w p.2)
      ((hPc.comp c1).mul (hWc.comp c2)) (B := BP * BW) (fun (p : ℝ × Phase) (w : Phase) => by
        rw [abs_mul]; exact mul_le_mul (hPB _ _ _) (hWB _ _ _) (abs_nonneg _) hBP)
  have hAB : ∀ u z z', |sdgA μ Wf Pf u z z'| ≤ BW * BP := fun u z z' =>
    sdg_int_const_bound (μ := μ) (F := fun w => Wf u w z * Pf u w z') (fun w => by
      rw [abs_mul]; exact mul_le_mul (hWB _ _ _) (hPB _ _ _) (abs_nonneg _) hBW)
  have hAu : ∀ z z', Continuous (fun u => sdgA μ Wf Pf u z z') := fun z z' =>
    (hAj z).comp (continuous_id.prodMk continuous_const)
  have hBu : ∀ z z', Continuous (fun u => sdgB μ Wf Pf u z z') := fun z z' =>
    (hBj z).comp (continuous_id.prodMk continuous_const)
  have hbu : ∀ z z', Continuous (fun u => bf u z z') := fun z z' =>
    hbc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  -- splitting of the Volterra integral
  have hpt : ∀ z z' u, (bf u z z' - ∫ w, (Wf u w z * Pf u w z' + Pf u z w * Wf u w z') ∂μ)
      = bf u z z' - (sdgA μ Wf Pf u z z' + sdgB μ Wf Pf u z z') := by
    intro z z' u
    have i1 : Integrable (fun w => Wf u w z * Pf u w z') μ :=
      sdg_integrable_of_bdd (((hWu u).comp (continuous_id.prodMk continuous_const)).mul
        ((hPu u).comp (continuous_id.prodMk continuous_const))) (B := BW * BP)
        (fun w => by rw [abs_mul]; exact mul_le_mul (hWB _ _ _) (hPB _ _ _) (abs_nonneg _) hBW)
    have i2 : Integrable (fun w => Pf u z w * Wf u w z') μ :=
      sdg_integrable_of_bdd (((hPu u).comp (continuous_const.prodMk continuous_id)).mul
        ((hWu u).comp (continuous_id.prodMk continuous_const))) (B := BP * BW)
        (fun w => by rw [abs_mul]; exact mul_le_mul (hPB _ _ _) (hWB _ _ _) (abs_nonneg _) hBP)
    rw [integral_add i1 i2]
    rfl
  have split : ∀ z z', P0 z z' = (∫ u in s..t, bf u z z') - (∫ u in s..t, sdgA μ Wf Pf u z z')
      - (∫ u in s..t, sdgB μ Wf Pf u z z') := by
    intro z z'
    rw [hvol z z']
    simp only [hpt z z']
    have hABc : Continuous (fun u => sdgA μ Wf Pf u z z' + sdgB μ Wf Pf u z z') :=
      (hAu z z').add (hBu z z')
    rw [intervalIntegral.integral_sub ((hbu z z').intervalIntegrable _ _)
      (hABc.intervalIntegrable _ _),
      intervalIntegral.integral_add ((hAu z z').intervalIntegrable _ _)
        ((hBu z z').intervalIntegrable _ _)]
    ring
  -- continuity in the second mark
  have hIb : Continuous (fun z' => ∫ u in s..t, bf u z z') :=
    sdg_param_int (fun z' u => bf u z z')
      (hbc.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))) s t
  have hIA : Continuous (fun z' => ∫ u in s..t, sdgA μ Wf Pf u z z') :=
    sdg_param_int (fun z' u => sdgA μ Wf Pf u z z') ((hAj z).comp continuous_swap) s t
  have hIB : Continuous (fun z' => ∫ u in s..t, sdgB μ Wf Pf u z z') :=
    sdg_param_int (fun z' u => sdgB μ Wf Pf u z z') ((hBj z).comp continuous_swap) s t
  have hP0c : Continuous (fun z' => P0 z z') := by
    simp only [split z]
    exact (hIb.sub hIA).sub hIB
  -- the square of the first term: Cauchy-Schwarz in time, Fubini, Schur
  have hAsq : ∀ u ∈ uIcc s t, ∫ z', sdgA μ Wf Pf u z z' ^ 2 ∂μ ≤ L ^ 2 * Φ (t - u) := fun u hu =>
    sdg_L2_left (μ := μ) (X := fun a b => Wf u a b) (G := fun a b => Pf u a b) (hWu u)
      (fun a b => hWB u a b) (hPu u) (fun a b => hPB u a b) hL0 (hΦ0' u hu) (hLc u hu)
      (hIH u hu) z
  have hBsq : ∀ u ∈ uIcc s t, ∫ z', sdgB μ Wf Pf u z z' ^ 2 ∂μ ≤ L ^ 2 * Φ (t - u) := fun u hu =>
    sdg_L2_right (μ := μ) (X := fun a b => Wf u a b) (G := fun a b => Pf u a b) (hWu u)
      (fun a b => hWB u a b) (hPu u) (fun a b => hPB u a b) hL0 (hΦ0' u hu) (hLc u hu)
      (hLr u hu) (hIH u hu) z
  have hΦt : Continuous (fun u => L ^ 2 * Φ (t - u)) :=
    continuous_const.mul (hΦc.comp (continuous_const.sub continuous_id))
  have hsqc : ∀ z : Phase, Continuous (fun p : ℝ × Phase => sdgA μ Wf Pf p.1 z p.2 ^ 2) :=
    fun z => (hAj z).pow 2
  have hsqB : ∀ z : Phase, Continuous (fun p : ℝ × Phase => sdgB μ Wf Pf p.1 z p.2 ^ 2) :=
    fun z => (hBj z).pow 2
  have hBB : ∀ u z z', |sdgB μ Wf Pf u z z'| ≤ BP * BW := fun u z z' =>
    sdg_int_const_bound (μ := μ) (F := fun w => Pf u z w * Wf u w z') (fun w => by
      rw [abs_mul]; exact mul_le_mul (hPB _ _ _) (hWB _ _ _) (abs_nonneg _) hBP)
  have hsqBd : ∀ u z z', |sdgA μ Wf Pf u z z' ^ 2| ≤ (BW * BP) ^ 2 := fun u z z' => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hAB u z z') 2
  have hsqBdB : ∀ u z z', |sdgB μ Wf Pf u z z' ^ 2| ≤ (BP * BW) ^ 2 := fun u z z' => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBB u z z') 2
  -- the square of the time integral of the first `W`-term
  have hAint : ∫ z', (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2 ∂μ
      ≤ (t - s) * (L ^ 2 * ∫ u in s..t, Φ (t - u)) := by
    have hcs : ∀ z', (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2
        ≤ (t - s) * ∫ u in s..t, sdgA μ Wf Pf u z z' ^ 2 :=
      fun z' => sdg_int_cs (fun u => sdgA μ Wf Pf u z z') (hAu z z') hst
    have hcont1 : Continuous (fun z' => ∫ u in s..t, sdgA μ Wf Pf u z z' ^ 2) :=
      sdg_param_int (fun z' u => sdgA μ Wf Pf u z z' ^ 2) ((hsqc z).comp continuous_swap) s t
    have hint1 : Integrable (fun z' => (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2) μ :=
      sdg_integrable_of_bdd (hIA.pow 2) (B := ((BW * BP) * (t - s)) ^ 2) (fun z' => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (sdg_ibd (f := fun u => sdgA μ Wf Pf u z z') hst (fun u _ => hAB u z z')) 2)
    have hint2 : Integrable (fun z' => (t - s) * ∫ u in s..t, sdgA μ Wf Pf u z z' ^ 2) μ :=
      sdg_integrable_of_bdd (continuous_const.mul hcont1) (B := (t - s) * ((BW * BP) ^ 2 * (t - s)))
        (fun z' => by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
          exact mul_le_mul_of_nonneg_left
            (sdg_ibd (f := fun u => sdgA μ Wf Pf u z z' ^ 2) hst (fun u _ => hsqBd u z z'))
            (sub_nonneg.2 hst))
    have hF : ∫ z', (∫ u in s..t, sdgA μ Wf Pf u z z' ^ 2) ∂μ
        = ∫ u in s..t, ∫ z', sdgA μ Wf Pf u z z' ^ 2 ∂μ :=
      sdg_fubini_int (fun u w => sdgA μ Wf Pf u z w ^ 2) (hsqc z) (fun u w => hsqBd u z w) hst
    have hLint : Continuous (fun u => ∫ z', sdgA μ Wf Pf u z z' ^ 2 ∂μ) :=
      sdg_cont_joint (μ := μ) (X := ℝ) (fun u z' => sdgA μ Wf Pf u z z' ^ 2) (hsqc z)
        (B := (BW * BP) ^ 2) (fun u w => hsqBd u z w)
    calc ∫ z', (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2 ∂μ
        ≤ ∫ z', ((t - s) * ∫ u in s..t, sdgA μ Wf Pf u z z' ^ 2) ∂μ :=
          integral_mono hint1 hint2 (fun z' => hcs z')
      _ = (t - s) * ∫ u in s..t, (∫ z', sdgA μ Wf Pf u z z' ^ 2 ∂μ) := by
          rw [integral_const_mul, hF]
      _ ≤ (t - s) * ∫ u in s..t, (L ^ 2 * Φ (t - u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst)
          refine intervalIntegral.integral_mono_on hst (hLint.intervalIntegrable _ _)
            (hΦt.intervalIntegrable _ _) (fun u hu => hAsq u ?_)
          rw [uIcc_of_le hst]; exact hu
      _ = (t - s) * (L ^ 2 * ∫ u in s..t, Φ (t - u)) := by
          rw [intervalIntegral.integral_const_mul]
  -- the same for the second `W`-term
  have hBint : ∫ z', (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2 ∂μ
      ≤ (t - s) * (L ^ 2 * ∫ u in s..t, Φ (t - u)) := by
    have hcs : ∀ z', (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2
        ≤ (t - s) * ∫ u in s..t, sdgB μ Wf Pf u z z' ^ 2 :=
      fun z' => sdg_int_cs (fun u => sdgB μ Wf Pf u z z') (hBu z z') hst
    have hcont1 : Continuous (fun z' => ∫ u in s..t, sdgB μ Wf Pf u z z' ^ 2) :=
      sdg_param_int (fun z' u => sdgB μ Wf Pf u z z' ^ 2) ((hsqB z).comp continuous_swap) s t
    have hint1 : Integrable (fun z' => (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2) μ :=
      sdg_integrable_of_bdd (hIB.pow 2) (B := ((BP * BW) * (t - s)) ^ 2) (fun z' => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (sdg_ibd (f := fun u => sdgB μ Wf Pf u z z') hst (fun u _ => hBB u z z')) 2)
    have hint2 : Integrable (fun z' => (t - s) * ∫ u in s..t, sdgB μ Wf Pf u z z' ^ 2) μ :=
      sdg_integrable_of_bdd (continuous_const.mul hcont1) (B := (t - s) * ((BP * BW) ^ 2 * (t - s)))
        (fun z' => by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
          exact mul_le_mul_of_nonneg_left
            (sdg_ibd (f := fun u => sdgB μ Wf Pf u z z' ^ 2) hst (fun u _ => hsqBdB u z z'))
            (sub_nonneg.2 hst))
    have hF : ∫ z', (∫ u in s..t, sdgB μ Wf Pf u z z' ^ 2) ∂μ
        = ∫ u in s..t, ∫ z', sdgB μ Wf Pf u z z' ^ 2 ∂μ :=
      sdg_fubini_int (fun u w => sdgB μ Wf Pf u z w ^ 2) (hsqB z) (fun u w => hsqBdB u z w) hst
    have hLint : Continuous (fun u => ∫ z', sdgB μ Wf Pf u z z' ^ 2 ∂μ) :=
      sdg_cont_joint (μ := μ) (X := ℝ) (fun u z' => sdgB μ Wf Pf u z z' ^ 2) (hsqB z)
        (B := (BP * BW) ^ 2) (fun u w => hsqBdB u z w)
    calc ∫ z', (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2 ∂μ
        ≤ ∫ z', ((t - s) * ∫ u in s..t, sdgB μ Wf Pf u z z' ^ 2) ∂μ :=
          integral_mono hint1 hint2 (fun z' => hcs z')
      _ = (t - s) * ∫ u in s..t, (∫ z', sdgB μ Wf Pf u z z' ^ 2 ∂μ) := by
          rw [integral_const_mul, hF]
      _ ≤ (t - s) * ∫ u in s..t, (L ^ 2 * Φ (t - u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst)
          refine intervalIntegral.integral_mono_on hst (hLint.intervalIntegrable _ _)
            (hΦt.intervalIntegrable _ _) (fun u hu => hBsq u ?_)
          rw [uIcc_of_le hst]; exact hu
      _ = (t - s) * (L ^ 2 * ∫ u in s..t, Φ (t - u)) := by
          rw [intervalIntegral.integral_const_mul]
  -- integrability of the squares of the three terms and the pointwise bound
  have hIbsq : Integrable (fun z' => (∫ u in s..t, bf u z z') ^ 2) μ :=
    sdg_integrable_of_bdd (hIb.pow 2) (B := (Bb * (t - s)) ^ 2) (fun z' => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (sdg_ibd (f := fun u => bf u z z') hst (fun u _ => hbB u z z')) 2)
  have hIAsq : Integrable (fun z' => (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2) μ :=
    sdg_integrable_of_bdd (hIA.pow 2) (B := ((BW * BP) * (t - s)) ^ 2) (fun z' => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (sdg_ibd (f := fun u => sdgA μ Wf Pf u z z') hst (fun u _ => hAB u z z')) 2)
  have hIBsq : Integrable (fun z' => (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2) μ :=
    sdg_integrable_of_bdd (hIB.pow 2) (B := ((BP * BW) * (t - s)) ^ 2) (fun z' => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (sdg_ibd (f := fun u => sdgB μ Wf Pf u z z') hst (fun u _ => hBB u z z')) 2)
  have hsum : Integrable (fun z' => 3 * (∫ u in s..t, bf u z z') ^ 2
      + 3 * (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2 + 3 * (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2) μ :=
    ((hIbsq.const_mul 3).add (hIAsq.const_mul 3)).add (hIBsq.const_mul 3)
  have pw : ∀ z', P0 z z' ^ 2 ≤ 3 * (∫ u in s..t, bf u z z') ^ 2
      + 3 * (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2 + 3 * (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2 :=
    fun z' => by rw [split z z']; exact sq3_bound _ _ _
  have hP0int : Integrable (fun z' => P0 z z' ^ 2) μ :=
    Integrable.mono' hsum (hP0c.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pw z')
  have hint3 : ∫ z', P0 z z' ^ 2 ∂μ ≤ ∫ z', (3 * (∫ u in s..t, bf u z z') ^ 2
      + 3 * (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2 + 3 * (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2) ∂μ :=
    integral_mono hP0int hsum pw
  have e : ∫ z', (3 * (∫ u in s..t, bf u z z') ^ 2
      + 3 * (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2 + 3 * (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2) ∂μ
      = 3 * ∫ z', (∫ u in s..t, bf u z z') ^ 2 ∂μ + 3 * ∫ z', (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2 ∂μ
        + 3 * ∫ z', (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2 ∂μ := by
    have hf1 : Integrable (fun z' => 3 * (∫ u in s..t, bf u z z') ^ 2
        + 3 * (∫ u in s..t, sdgA μ Wf Pf u z z') ^ 2) μ := (hIbsq.const_mul 3).add (hIAsq.const_mul 3)
    have hg1 : Integrable (fun z' => 3 * (∫ u in s..t, sdgB μ Wf Pf u z z') ^ 2) μ :=
      hIBsq.const_mul 3
    rw [integral_add hf1 hg1,
      integral_add (hIbsq.const_mul 3 : Integrable (fun z' => 3 * (∫ u in s..t, bf u z z') ^ 2) μ)
        (hIAsq.const_mul 3), integral_const_mul, integral_const_mul,
      integral_const_mul]
  have e2 : 6 * L ^ 2 * (t - s) * ∫ u in s..t, Φ (t - u)
      = 3 * ((t - s) * (L ^ 2 * ∫ u in s..t, Φ (t - u)))
        + 3 * ((t - s) * (L ^ 2 * ∫ u in s..t, Φ (t - u))) := by ring
  rw [e2]
  linarith [hint3, e, hAint, hBint]

end RieszChaos.ProofsB
