module
public import RieszChaos.ProofsB.InfoData.VariantActualPropagator
public import RieszChaos.ProofsB.InfoGram.ShortSchattenDuhamelExplicit
public import RieszChaos.ProofsB.InfoGram.ShortPropagatorNorm

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace ENNReal NNReal

/-- Minimal data for the operator proof, with the actual kernel of any
variant. No uncut-only profile or frame assumption. -/
structure W1VariantOperatorData (T : ℝ) (μ : Measure Phase) where
  K : ℝ → Phase → Phase → ℝ
  Tfam : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  Ufam : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  T_continuous : ContinuousOn Tfam (fixedTimeInterval T)
  propagator : IsLinearisedPropagator (fixedTimeInterval T) K Tfam Ufam

variable {T : ℝ} {μ : Measure Phase}
lemma w1_variant_U_continuousOn_apply (D : W1VariantOperatorData T μ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) (x : Lp ℝ 2 μ) :
    ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hprim := intervalIntegral.continuousOn_primitive_interval' hInt Set.left_mem_uIcc
  rw [Set.uIcc_of_le ht.1] at hprim
  refine ((continuousOn_const (c := x)).sub hprim).congr ?_
  intro s hs
  have hsp : s ∈ fixedTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  exact (D.propagator.integral_eq 0 h0 s hsp x)

/-- `s ↦ ‖U_{s,0} x‖` is continuous on `[0,t]`. -/
lemma w1_variant_U_norm_continuousOn (D : W1VariantOperatorData T μ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) (x : Lp ℝ 2 μ) :
    ContinuousOn (fun s : ℝ => ‖D.Ufam s 0 x‖) (Set.Icc 0 t) :=
  (w1_variant_U_continuousOn_apply D ht x).norm

theorem w1_variant_propagator_norm {M : ℝ} (hM : 0≤M) (hTime : 0≤T)
    (D : W1VariantOperatorData T μ) (hD : ∀ s∈fixedTimeInterval T,‖D.Tfam s‖≤M) :
    ∀ s ∈ fixedTimeInterval T, ‖D.Ufam s 0‖ ≤ Real.exp (M*(T)) := by
  have hmem : (T : ℝ) ∈ fixedTimeInterval T := ⟨hTime, le_rfl⟩
  -- scalar Grönwall for each vector
  have hvec : ∀ x : Lp ℝ 2 μ, ∀ s ∈ Set.Icc (0 : ℝ) (T),
      ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (M * (T)) := by
    intro x s hs
    have h0 : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, by linarith⟩
    have hsp : s ∈ fixedTimeInterval T := hs
    let g : ℝ → ℝ := fun r => ‖D.Ufam r 0 x‖
    have hgcont : ContinuousOn g (Set.Icc (0 : ℝ) (T)) :=
      w1_variant_U_norm_continuousOn D hmem x
    have hgnonneg : ∀ r ∈ Set.Icc (0 : ℝ) (T), 0 ≤ g r := fun _ _ => norm_nonneg _
    have hbound : ∀ u ∈ Set.Icc (0 : ℝ) (T),
        g u ≤ ‖x‖ + M * ∫ r in (0 : ℝ)..u, g r := by
      intro u hu
      have hup : u ∈ fixedTimeInterval T := hu
      have hInt : IntervalIntegrable (fun r : ℝ => D.Tfam r (D.Ufam r 0 x)) volume 0 u :=
        D.propagator.integrable 0 h0 u hup x
      have hIntnorm : IntervalIntegrable (fun r : ℝ => ‖D.Tfam r (D.Ufam r 0 x)‖)
          volume 0 u := hInt.norm
      have hIntg : IntervalIntegrable g volume 0 u :=
        (hgcont.mono (Set.Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      have heq := D.propagator.integral_eq 0 h0 u hup x
      have hstep1 : g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := by
        change ‖D.Ufam u 0 x‖ ≤ _
        rw [heq]
        have h := norm_sub_le x (∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x))
        simpa using h
      have hstep2 : ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
      have hstep3 : ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ ≤
          ∫ r in (0 : ℝ)..u, M * g r := by
        refine intervalIntegral.integral_mono_on hu.1 hIntnorm (hIntg.const_mul M) ?_
        intro r hr
        exact (D.Tfam r).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right (hD r ⟨hr.1, hr.2.trans hu.2⟩) (norm_nonneg _))
      have hstep4 : ∫ r in (0 : ℝ)..u, M * g r = M * ∫ r in (0 : ℝ)..u, g r :=
        intervalIntegral.integral_const_mul _ _
      calc g u ≤ ‖x‖ + ‖∫ r in (0 : ℝ)..u, D.Tfam r (D.Ufam r 0 x)‖ := hstep1
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, ‖D.Tfam r (D.Ufam r 0 x)‖ := by linarith
        _ ≤ ‖x‖ + ∫ r in (0 : ℝ)..u, M * g r := by linarith
        _ = ‖x‖ + M * ∫ r in (0 : ℝ)..u, g r := by rw [hstep4]
    have hgron := hsvolterra_integral_gronwall_bound
      (g := g) (a := (0 : ℝ)) (b := T) (A := ‖x‖) (K := M)
      (by linarith) hM hgcont hgnonneg hbound
    have hs' := hgron s hs
    rw [sub_zero] at hs'
    calc g s ≤ ‖x‖ * Real.exp (M * s) := hs'
      _ ≤ ‖x‖ * Real.exp (M * (T)) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg x)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hM)
  intro s hs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
  have h := hvec x s ⟨hs.1, hs.2⟩
  calc ‖D.Ufam s 0 x‖ ≤ ‖x‖ * Real.exp (M * (T)) := h
    _ = Real.exp (M * (T)) * ‖x‖ := by ring

noncomputable def w1VariantDuhamelRiemann (D : W1VariantOperatorData T μ) (t : ℝ) (N : ℕ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  - ∑ i ∈ Finset.range (N + 1),
      (t / ((N : ℝ) + 1)) •
        (D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1)) ∘L
          D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0)

lemma w1_variant_duhamel_riemann_bound
    (D : W1VariantOperatorData T μ)
    {C4 M : ℝ} (hC4 : 0 ≤ C4) (hM0 : 0 ≤ M)
    (hT4 : ∀ s ∈ fixedTimeInterval T, IsSchatten4 (D.Tfam s))
    (hT4b : ∀ s (hs : s ∈ fixedTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4)
    (hM : ∀ s ∈ fixedTimeInterval T, ‖D.Ufam s 0‖ ≤ M)
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) (N : ℕ) :
    ∃ h : IsSchatten4 (w1VariantDuhamelRiemann D t N),
      schatten4Norm (w1VariantDuhamelRiemann D t N) h ≤ C4 * M * t := by
  classical
  let d : ℝ := (N : ℝ) + 1
  have hdpos : 0 < d := by positivity
  let c : ℝ := t / d
  have hc0 : 0 ≤ c := div_nonneg ht.1 hdpos.le
  let term : ℕ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun i =>
    if hi : i < N + 1 then
      c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)
    else 0
  have hgrid_mem : ∀ i : ℕ, i < N + 1 →
      ((i : ℝ) * t / d) ∈ fixedTimeInterval T := by
    intro i hi
    have hi_le : (i : ℝ) ≤ d := by
      have hile : i ≤ N + 1 := Nat.le_of_lt hi
      simpa [d] using (show (i : ℝ) ≤ (N : ℝ) + 1 by exact_mod_cast hile)
    have hsi_nonneg : 0 ≤ (i : ℝ) * t / d := by
      refine div_nonneg ?_ hdpos.le
      exact mul_nonneg (Nat.cast_nonneg i) ht.1
    have hsi_le_t : (i : ℝ) * t / d ≤ t := by
      rw [div_le_iff₀ hdpos]
      calc (i : ℝ) * t ≤ d * t := mul_le_mul_of_nonneg_right hi_le ht.1
        _ = t * d := by ring
    exact ⟨hsi_nonneg, hsi_le_t.trans ht.2⟩
  have hterm4 : ∀ i, IsSchatten4 (term i) := by
    intro i
    by_cases hi : i < N + 1
    · have hsi := hgrid_mem i hi
      have hcomp : IsSchatten4
          (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) :=
        sd_isSchatten4_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
          (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      have hsmul : IsSchatten4
          (c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)) :=
        sd_isSchatten4_smul _ hcomp c
      have hterm_eq : term i =
          c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
        dsimp only [term]
        rw [dif_pos hi]
      rw [hterm_eq]
      exact hsmul
    · have hterm_eq : term i = 0 := by
        dsimp only [term]
        rw [dif_neg hi]
      rw [hterm_eq]
      exact isSchatten4_zero
  have hterm_bound : ∀ i ∈ Finset.range (N + 1),
      schatten4Norm (term i) (hterm4 i) ≤ c * (C4 * M) := by
    intro i hi_range
    have hi : i < N + 1 := Finset.mem_range.mp hi_range
    have hsi := hgrid_mem i hi
    have hcomp : IsSchatten4
        (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) :=
      sd_isSchatten4_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
        (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
    have hsmul : IsSchatten4
        (c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)) :=
      sd_isSchatten4_smul _ hcomp c
    have hterm_eq : term i =
        c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
      dsimp only [term]
      rw [dif_pos hi]
    let X : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
      D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0
    have hnorm1 : schatten4Norm (term i) (hterm4 i) =
        schatten4Norm (c • X) hsmul := by
      exact sd_schatten4Norm_congr_op hterm_eq (hterm4 i) hsmul
    have hproofeq : schatten4Norm (c • X) hsmul =
        schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) :=
      sd_schatten4Norm_congr_proof hsmul (sd_isSchatten4_smul X hcomp c)
    have hnorm2 : schatten4Norm (c • X) (sd_isSchatten4_smul X hcomp c) =
        |c| * schatten4Norm X hcomp := sd_schatten4Norm_smul X hcomp c
    rw [hnorm1, hproofeq, hnorm2, abs_of_nonneg hc0]
    refine mul_le_mul_of_nonneg_left ?_ hc0
    calc schatten4Norm X hcomp
        ≤ schatten4Norm (D.Tfam ((i : ℝ) * t / d)) (hT4 _ hsi) *
            ‖D.Ufam ((i : ℝ) * t / d) 0‖ := by
          exact sd_schatten4Norm_comp_right_bounded (D.Tfam ((i : ℝ) * t / d))
            (D.Ufam ((i : ℝ) * t / d) 0) (hT4 _ hsi)
      _ ≤ C4 * M := by
          exact mul_le_mul (hT4b _ hsi) (hM _ hsi) (norm_nonneg _) hC4
  have hsum4 := sd_schatten4_finset_sum (Finset.range (N + 1)) term hterm4
  have hsum_eq : (∑ i ∈ Finset.range (N + 1), term i) =
      ∑ i ∈ Finset.range (N + 1),
        c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi_lt := Finset.mem_range.mp hi
    dsimp only [term]
    rw [dif_pos hi_lt]
  let S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    ∑ i ∈ Finset.range (N + 1),
      c • (D.Tfam ((i : ℝ) * t / d) ∘L D.Ufam ((i : ℝ) * t / d) 0)
  have hS4 : IsSchatten4 S := by
    dsimp only [S]
    rw [← hsum_eq]
    exact hsum4.1
  have hSb : schatten4Norm S hS4 ≤ C4 * M * t := by
    have h1 : schatten4Norm S hS4 = schatten4Norm (∑ i ∈ Finset.range (N + 1), term i)
        hsum4.1 := sd_schatten4Norm_congr_op hsum_eq.symm hS4 hsum4.1
    rw [h1]
    calc schatten4Norm (∑ i ∈ Finset.range (N + 1), term i) hsum4.1
        ≤ ∑ i ∈ Finset.range (N + 1), schatten4Norm (term i) (hterm4 i) :=
          hsum4.2 hsum4.1
      _ ≤ ∑ i ∈ Finset.range (N + 1), c * (C4 * M) :=
          Finset.sum_le_sum hterm_bound
      _ = (N + 1 : ℝ) * (c * (C4 * M)) := by simp
      _ = C4 * M * t := by
          simp only [c, d]
          field_simp
  have hneg4 : IsSchatten4 (-S) := by
    have h := sd_isSchatten4_smul S hS4 (-1)
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have h4 : IsSchatten4 (-S) := by rw [← heq]; exact h
    exact h4
  have hnegb : schatten4Norm (-S) hneg4 ≤ C4 * M * t := by
    have heq : (-1 : ℝ) • S = -S := neg_one_smul ℝ S
    have hsmul := sd_isSchatten4_smul S hS4 (-1)
    have h1 : schatten4Norm (-S) hneg4 = schatten4Norm ((-1 : ℝ) • S) hsmul :=
      sd_schatten4Norm_congr_op heq.symm hneg4 hsmul
    rw [h1, sd_schatten4Norm_smul]
    have hcabs : |(-1 : ℝ)| = 1 := by norm_num
    rw [hcabs, one_mul]
    exact hSb
  have hRS_eq : w1VariantDuhamelRiemann D t N = -S := by
    simp only [w1VariantDuhamelRiemann, S, c, d]
  have hRS4 : IsSchatten4 (w1VariantDuhamelRiemann D t N) := by
    rw [hRS_eq]; exact hneg4
  refine ⟨hRS4, ?_⟩
  have hnorm : schatten4Norm (w1VariantDuhamelRiemann D t N) hRS4 = schatten4Norm (-S) hneg4 :=
    sd_schatten4Norm_congr_op hRS_eq hRS4 hneg4
  rw [hnorm]
  exact hnegb

theorem w1_variant_duhamel_schatten4
    (D : W1VariantOperatorData T μ)
    (M : ℝ) (hM0 : 0≤M) (hM : ∀ s∈fixedTimeInterval T, ‖D.Ufam s 0‖≤M)
    (C4 : ℝ) (hC4 : 0 ≤ C4)
    (hT4 : ∀ s ∈ fixedTimeInterval T, IsSchatten4 (D.Tfam s))
    (hT4b : ∀ s (hs : s ∈ fixedTimeInterval T),
      schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4) :
      (∀ t (ht : t ∈ fixedTimeInterval T),
        ∃ h0 : IsSchatten4 (D.Ufam t 0 - 1),
          schatten4Norm (D.Ufam t 0 - 1) h0 ≤ C4 * M * t) ∧
      (∀ t (ht : t ∈ fixedTimeInterval T),
        ∃ h0 : IsSchatten4 ((D.Ufam t 0 - 1)†),
          schatten4Norm ((D.Ufam t 0 - 1)†) h0 ≤ C4 * M * t) := by
  classical
  have hU4 : ∀ t (ht : t ∈ fixedTimeInterval T),
      ∃ h0 : IsSchatten4 (D.Ufam t 0 - 1),
        schatten4Norm (D.Ufam t 0 - 1) h0 ≤ C4 * M * t := by
    intro t ht
    have htp : t ∈ fixedTimeInterval T := ht
    have hpair : ∀ N : ℕ, ∃ h : IsSchatten4 (w1VariantDuhamelRiemann D t N),
        schatten4Norm (w1VariantDuhamelRiemann D t N) h ≤ C4 * M * t :=
      fun N => w1_variant_duhamel_riemann_bound D hC4 hM0 hT4 hT4b hM ht N
    let hRS4 : ∀ N : ℕ, IsSchatten4 (w1VariantDuhamelRiemann D t N) := fun N => (hpair N).choose
    have hRSb : ∀ N : ℕ, schatten4Norm (w1VariantDuhamelRiemann D t N) (hRS4 N) ≤ C4 * M * t :=
      fun N => (hpair N).choose_spec
    have hconv : ∀ x : Lp ℝ 2 μ,
        Tendsto (fun N : ℕ => (w1VariantDuhamelRiemann D t N) x) atTop
          (𝓝 ((D.Ufam t 0 - 1) x)) := by
      intro x
      have h0mem : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, ht.1.trans ht.2⟩
      have hTcont : ContinuousOn (fun s : ℝ => D.Tfam s) (Set.Icc 0 t) :=
        D.T_continuous.mono (fun s hs =>
          ⟨hs.1, hs.2.trans ht.2⟩)
      have hUcont : ContinuousOn (fun s : ℝ => D.Ufam s 0 x) (Set.Icc 0 t) :=
        w1_variant_U_continuousOn_apply D htp x
      have hgcont : ContinuousOn
          (fun s : ℝ => D.Tfam s (D.Ufam s 0 x)) (Set.Icc 0 t) :=
        hTcont.clm_apply hUcont
      have hR := sd_tendsto_riemannSum_left ht.1 hgcont
      have hInt : ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x) =
          x - D.Ufam t 0 x := by
        have hin := D.propagator.integral_eq 0 h0mem t htp x
        calc ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x)
            = x - (x - ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x)) := by abel
          _ = x - D.Ufam t 0 x := by rw [← hin]
      have hneg : Tendsto (fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1))
                  (D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x)) atTop
          (𝓝 (- ∫ s in (0 : ℝ)..t, D.Tfam s (D.Ufam s 0 x))) :=
        hR.neg
      rw [hInt] at hneg
      have hlim_eq : -(x - D.Ufam t 0 x) = (D.Ufam t 0 - 1) x := by
        change -(x - D.Ufam t 0 x) = D.Ufam t 0 x - x
        abel
      rw [hlim_eq] at hneg
      have hfun : (fun N : ℕ => (w1VariantDuhamelRiemann D t N) x) =
          fun N : ℕ =>
            - ∑ i ∈ Finset.range (N + 1),
              (t / ((N : ℝ) + 1)) •
                D.Tfam ((i : ℝ) * t / ((N : ℝ) + 1))
                  (D.Ufam ((i : ℝ) * t / ((N : ℝ) + 1)) 0 x) := by
        funext N
        simp [w1VariantDuhamelRiemann]
      rw [hfun]
      exact hneg
    obtain ⟨hlim, hlimb⟩ := sd_isSchatten4_of_tendsto_strong_seq
      (Z := fun N => w1VariantDuhamelRiemann D t N) (Zlim := D.Ufam t 0 - 1)
      (C := C4 * M * t)
      (mul_nonneg (mul_nonneg hC4 hM0) ht.1) hRS4 hRSb hconv
    exact ⟨hlim, by simpa [mul_assoc] using hlimb⟩
  refine ⟨hU4, ?_⟩
  intro t ht
  obtain ⟨h0, h0b⟩ := hU4 t ht
  let h0adj : IsSchatten4 ((D.Ufam t 0 - 1)†) := sd_isSchatten4_adjoint _ h0
  refine ⟨h0adj, ?_⟩
  have hnorm : schatten4Norm ((D.Ufam t 0 - 1)†) h0adj =
      schatten4Norm (D.Ufam t 0 - 1) h0 :=
    sd_schatten4Norm_adjoint_eq (D.Ufam t 0 - 1) h0
  rw [hnorm]
  exact h0b




end RieszChaos.ProofsB
