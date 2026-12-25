module
public import RieszChaos.ProofsB.InfoData.VariantS4Duhamel
public import RieszChaos.ProofsB.InfoGram.ShortSchattenRemainder

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped InnerProduct InnerProductSpace RealInnerProductSpace ENNReal NNReal

variable {T : ℝ} {μ : Measure Phase}
noncomputable def w1VariantKop (D : W1VariantOperatorData T μ) (t : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∫ s in (0 : ℝ)..t, D.Tfam s

lemma w1_variant_Kop_apply (D : W1VariantOperatorData T μ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) (x : Lp ℝ 2 μ) :
    w1VariantKop D t x = ∫ s in (0 : ℝ)..t, D.Tfam s x := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ fixedTimeInterval T := by
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact ⟨hs.1, hs.2.trans ht.2⟩
  have hInt : IntervalIntegrable D.Tfam volume (0 : ℝ) t :=
    (D.T_continuous.mono hsub).intervalIntegrable
  exact ContinuousLinearMap.intervalIntegral_apply hInt x

/-- Pointwise integral form of `H_t := U_{t,0} - 1 + ∫_0^t T_s ds`:
it equals `- ∫_0^t T_s (U_{s,0} - 1) ds`. -/
lemma w1_variant_H_apply_eq (D : W1VariantOperatorData T μ) {t : ℝ}
    (ht : t ∈ fixedTimeInterval T) (x : Lp ℝ 2 μ) :
    (D.Ufam t 0 - 1 + w1VariantKop D t) x =
      - ∫ s in (0 : ℝ)..t, D.Tfam s ((D.Ufam s 0 - 1) x) := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hIntU : IntervalIntegrable (fun s : ℝ => D.Tfam s (D.Ufam s 0 x)) volume 0 t :=
    D.propagator.integrable 0 h0 t ht x
  have hIntX : IntervalIntegrable (fun s : ℝ => D.Tfam s x) volume 0 t := by
    have hc : ContinuousOn (fun s : ℝ => D.Tfam s x) (Set.Icc (0 : ℝ) t) := by
      have hsub : Set.Icc (0 : ℝ) t ⊆ fixedTimeInterval T := fun s hs =>
        ⟨hs.1, hs.2.trans ht.2⟩
      exact (D.T_continuous.mono hsub).clm_apply continuousOn_const
    have hc' : ContinuousOn (fun s : ℝ => D.Tfam s x) (Set.uIcc (0 : ℝ) t) := by
      rwa [Set.uIcc_of_le ht.1]
    exact hc'.intervalIntegrable
  have hIntD : IntervalIntegrable (fun s : ℝ => D.Tfam s ((D.Ufam s 0 - 1) x))
      volume 0 t := by
    have hfun : (fun s : ℝ => D.Tfam s ((D.Ufam s 0 - 1) x)) =
        fun s : ℝ => D.Tfam s (D.Ufam s 0 x) - D.Tfam s x := by
      funext s
      change (D.Tfam s) (D.Ufam s 0 x - x) = _
      rw [map_sub]
    rw [hfun]
    exact hIntU.sub hIntX
  have heq := D.propagator.integral_eq 0 h0 t ht x
  change D.Ufam t 0 x - x + (w1VariantKop D t) x = _
  rw [w1_variant_Kop_apply D ht x, heq]
  have hsub : (fun s : ℝ => D.Tfam s ((D.Ufam s 0 - 1) x)) =
      fun s : ℝ => D.Tfam s (D.Ufam s 0 x) - D.Tfam s x := by
    funext s
    change (D.Tfam s) (D.Ufam s 0 x - x) = _
    rw [map_sub]
  rw [hsub, intervalIntegral.integral_sub hIntU hIntX]
  abel

structure W1VariantSchattenInputs (D : W1VariantOperatorData T μ) where
  C4 : ℝ
  hC4 : 0 ≤ C4
  hT4 : ∀ s ∈ fixedTimeInterval T, IsSchatten4 (D.Tfam s)
  hT4_bound : ∀ s (hs : s ∈ fixedTimeInterval T),
    schatten4Norm (D.Tfam s) (hT4 s hs) ≤ C4
  CU : ℝ
  hCU : 0 ≤ CU
  hU4 : ∀ t (ht : t ∈ fixedTimeInterval T), IsSchatten4 (D.Ufam t 0 - 1)
  hU4_bound : ∀ t (ht : t ∈ fixedTimeInterval T),
    schatten4Norm (D.Ufam t 0 - 1) (hU4 t ht) ≤ CU * t
  hU4adj : ∀ t (ht : t ∈ fixedTimeInterval T), IsSchatten4 ((D.Ufam t 0 - 1)†)
  hU4adj_bound : ∀ t (ht : t ∈ fixedTimeInterval T),
    schatten4Norm ((D.Ufam t 0 - 1)†) (hU4adj t ht) ≤ CU * t

/-- `H_t := U_{t,0} - 1 + ∫_0^t T_s ds` is Hilbert--Schmidt with
`‖H_t‖_HS ≤ C_4 C_U t²`, assuming the Schatten-4 inputs. -/
theorem w1_variant_H_isHilbertSchmidt (D : W1VariantOperatorData T μ) (SI : W1VariantSchattenInputs D)
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) :
    IsHilbertSchmidt (D.Ufam t 0 - 1 + w1VariantKop D t) ∧
      ∀ h, hsNorm (D.Ufam t 0 - 1 + w1VariantKop D t) h ≤ SI.C4 * SI.CU * t ^ 2 := by
  classical
  have htp : t ∈ fixedTimeInterval T := ht
  have hsp : ∀ s ∈ Set.Icc (0 : ℝ) t, s ∈ fixedTimeInterval T := by
    intro s hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  have hstT : ∀ s ∈ Set.Icc (0 : ℝ) t, s ∈ fixedTimeInterval T := by
    intro s hs; exact ⟨hs.1, hs.2.trans ht.2⟩
  let E := Lp ℝ 2 μ
  let A : ℝ → E →L[ℝ] E := fun s => D.Tfam s ∘L (D.Ufam s 0 - 1)
  -- the Schatten-4 product bound
  have hA_HS : ∀ s ∈ Set.Icc (0 : ℝ) t, IsHilbertSchmidt (A s) := by
    intro s hs
    exact (schatten4_comp_hs (SI.hT4 s (hsp s hs)) (SI.hU4 s (hstT s hs))).1
  have hA_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ h,
      hsNorm (A s) h ≤ SI.C4 * (SI.CU * s) := by
    intro s hs h
    refine (schatten4_comp_hs (SI.hT4 s (hsp s hs)) (SI.hU4 s (hstT s hs))).2 h |>.trans ?_
    refine mul_le_mul (SI.hT4_bound s (hsp s hs)) (SI.hU4_bound s (hstT s hs)) ?_ SI.hC4
    exact schatten4Norm_nonneg _ _
  -- choose a Hilbert basis of L²
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E)
  have hA_sum : ∀ s ∈ Set.Icc (0 : ℝ) t,
      Summable fun i => ‖A s (b i)‖ ^ 2 := by
    intro s hs
    exact (hsvolterra_summable_and_tsum_le b
      ⟨hA_HS s hs, hA_bound s hs (hA_HS s hs)⟩).1
  have hA_tsum_bound : ∀ s ∈ Set.Icc (0 : ℝ) t,
      (∑' i, ‖A s (b i)‖ ^ 2) ≤ (SI.C4 * (SI.CU * s)) ^ 2 := by
    intro s hs
    exact (hsvolterra_summable_and_tsum_le b
      ⟨hA_HS s hs, hA_bound s hs (hA_HS s hs)⟩).2
  -- continuity of the integrand in time for fixed basis vector
  have hA_cont : ∀ i, ContinuousOn (fun s => ‖A s (b i)‖) (Set.Icc (0 : ℝ) t) := by
    intro i
    have hUcont : ContinuousOn (fun s : ℝ => (D.Ufam s 0 - 1) (b i)) (Set.Icc (0 : ℝ) t) := by
      have h1 := w1_variant_U_continuousOn_apply D htp (b i)
      have h2 : (fun s : ℝ => (D.Ufam s 0 - 1) (b i)) =
          fun s : ℝ => D.Ufam s 0 (b i) - b i := by
        funext s
        change D.Ufam s 0 (b i) - b i = _
        rfl
      rw [h2]
      exact h1.sub continuousOn_const
    have hTcont : ContinuousOn (fun s : ℝ => D.Tfam s) (Set.Icc (0 : ℝ) t) :=
      D.T_continuous.mono (fun s hs => hsp s hs)
    exact (hTcont.clm_apply hUcont).norm
  -- pointwise estimate for each basis vector
  have hHi : ∀ i, ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ^ 2 ≤
      t * ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 := by
    intro i
    have h1 : ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ≤
        ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ := by
      have heq := w1_variant_H_apply_eq D htp (b i)
      rw [heq, norm_neg]
      exact intervalIntegral.norm_integral_le_integral_norm ht.1
    have hcs := sq_intervalIntegral_le (f := fun s => ‖A s (b i)‖) ht.1
      (hA_cont i) (fun s _ => norm_nonneg _)
    have hrpow : (fun s : ℝ => ‖A s (b i)‖ ^ (2 : ℝ)) =
        fun s : ℝ => ‖A s (b i)‖ ^ 2 := by
      funext s
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow, sub_zero] at hcs
    calc ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ^ 2
        ≤ (∫ s in (0 : ℝ)..t, ‖A s (b i)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ t * ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 := hcs
  -- finite partial-sum bound
  have hF : ∀ F : Finset ι,
      ∑ i ∈ F, ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ^ 2 ≤
        (SI.C4 * SI.CU * t ^ 2) ^ 2 := by
    intro F
    have hintA : ∀ i ∈ F, IntervalIntegrable (fun s : ℝ => ‖A s (b i)‖ ^ 2)
        volume (0 : ℝ) t := by
      intro i _
      have hc : ContinuousOn (fun s : ℝ => ‖A s (b i)‖ ^ 2) (Set.uIcc (0 : ℝ) t) := by
        have := (hA_cont i).pow 2
        rwa [Set.uIcc_of_le ht.1]
      exact hc.intervalIntegrable
    have hsum_int : (∑ i ∈ F, ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2) =
        ∫ s in (0 : ℝ)..t, ∑ i ∈ F, ‖A s (b i)‖ ^ 2 :=
      (intervalIntegral.integral_finsetSum (s := F) hintA).symm
    have hIntF : IntervalIntegrable (fun s : ℝ => ∑ i ∈ F, ‖A s (b i)‖ ^ 2)
        volume (0 : ℝ) t := by
      rw [← Finset.sum_fn F (fun i s => ‖A s (b i)‖ ^ 2)]
      exact IntervalIntegrable.sum F hintA
    have hrhs_int : IntervalIntegrable (fun s : ℝ => (SI.C4 * SI.CU * s) ^ 2)
        volume (0 : ℝ) t := by
      have hc : Continuous (fun s : ℝ => (SI.C4 * SI.CU * s) ^ 2) := by fun_prop
      exact hc.intervalIntegrable (0 : ℝ) t
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        (∑ i ∈ F, ‖A s (b i)‖ ^ 2) ≤ (SI.C4 * SI.CU * s) ^ 2 := by
      intro s hs
      calc ∑ i ∈ F, ‖A s (b i)‖ ^ 2
          ≤ ∑' i, ‖A s (b i)‖ ^ 2 :=
            Summable.sum_le_tsum F (fun i _ => sq_nonneg _) (hA_sum s hs)
        _ ≤ (SI.C4 * (SI.CU * s)) ^ 2 := hA_tsum_bound s hs
        _ = (SI.C4 * SI.CU * s) ^ 2 := by ring
    have hint_le : (∫ s in (0 : ℝ)..t, ∑ i ∈ F, ‖A s (b i)‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t, (SI.C4 * SI.CU * s) ^ 2 :=
      intervalIntegral.integral_mono_on ht.1 hIntF hrhs_int hpt
    have hpow_int : (∫ s in (0 : ℝ)..t, (SI.C4 * SI.CU * s) ^ 2) =
        (SI.C4 * SI.CU) ^ 2 * (t ^ 3 / 3) := by
      have hfun : (fun s : ℝ => (SI.C4 * SI.CU * s) ^ 2) =
          fun s : ℝ => (SI.C4 * SI.CU) ^ 2 * s ^ 2 := by
        funext s; ring
      rw [hfun, intervalIntegral.integral_const_mul, integral_pow 2]
      norm_num
    calc ∑ i ∈ F, ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ^ 2
        ≤ ∑ i ∈ F, t * ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => hHi i)
      _ = t * ∑ i ∈ F, ∫ s in (0 : ℝ)..t, ‖A s (b i)‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = t * ∫ s in (0 : ℝ)..t, ∑ i ∈ F, ‖A s (b i)‖ ^ 2 := by rw [hsum_int]
      _ ≤ t * ∫ s in (0 : ℝ)..t, (SI.C4 * SI.CU * s) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hint_le ht.1
      _ = t * ((SI.C4 * SI.CU) ^ 2 * (t ^ 3 / 3)) := by rw [hpow_int]
      _ ≤ (SI.C4 * SI.CU * t ^ 2) ^ 2 := by
          have hC4CU : 0 ≤ SI.C4 * SI.CU := mul_nonneg SI.hC4 SI.hCU
          have ht0 : 0 ≤ t := ht.1
          nlinarith [sq_nonneg (SI.C4 * SI.CU), pow_nonneg ht0 2, sq_nonneg t,
            mul_nonneg hC4CU ht0, mul_nonneg (sq_nonneg (SI.C4 * SI.CU)) (pow_nonneg ht0 3)]
  -- assemble Hilbert--Schmidt membership and norm bound
  have hsumH : Summable fun i => ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ^ 2 :=
    summable_of_sum_le (c := (SI.C4 * SI.CU * t ^ 2) ^ 2) (fun i => sq_nonneg _) hF
  have hH_HS : IsHilbertSchmidt (D.Ufam t 0 - 1 + w1VariantKop D t) := ⟨ι, b, hsumH⟩
  refine ⟨hH_HS, fun h => ?_⟩
  have htsum_le : (∑' i, ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ^ 2) ≤
      (SI.C4 * SI.CU * t ^ 2) ^ 2 :=
    Real.tsum_le_of_sum_le (f := fun i => ‖(D.Ufam t 0 - 1 + w1VariantKop D t) (b i)‖ ^ 2)
      (fun i => sq_nonneg _) hF
  have hsq : hsNorm (D.Ufam t 0 - 1 + w1VariantKop D t) h ^ 2 ≤
      (SI.C4 * SI.CU * t ^ 2) ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b h]
    exact htsum_le
  have hnn := hsNorm_nonneg (D.Ufam t 0 - 1 + w1VariantKop D t) h
  have hC4CU : 0 ≤ SI.C4 * SI.CU := mul_nonneg SI.hC4 SI.hCU
  have ht20 : 0 ≤ t ^ 2 := sq_nonneg t
  have hprod0 : 0 ≤ SI.C4 * SI.CU * t ^ 2 := mul_nonneg hC4CU ht20
  nlinarith


/-- Adjoint covariance remainder after the genuine integrated generator. -/
noncomputable def w1VariantAdjointRemainder (D : W1VariantOperatorData T μ) (t : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (D.Ufam t 0)† ∘L (D.Ufam t 0) - 1 + (w1VariantKop D t + (w1VariantKop D t)†)

theorem w1_variant_adjoint_remainder_eq (D : W1VariantOperatorData T μ) (t : ℝ) :
    w1VariantAdjointRemainder D t =
      (D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + w1VariantKop D t) + ((D.Ufam t 0 - 1) + w1VariantKop D t)† := by
  have hadj1 : (D.Ufam t 0 - 1)† = (D.Ufam t 0)† - 1 := by ext x; simp
  have hadj2 : ((D.Ufam t 0 - 1) + w1VariantKop D t)† =
      ((D.Ufam t 0)† - 1) + (w1VariantKop D t)† := by ext x; simp [hadj1]
  unfold w1VariantAdjointRemainder
  rw [hadj1,hadj2]
  refine ContinuousLinearMap.ext fun x=>?_
  simp
  abel

theorem w1_variant_adjoint_remainder_bound (D : W1VariantOperatorData T μ) (SI : W1VariantSchattenInputs D)
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) :
    IsHilbertSchmidt (w1VariantAdjointRemainder D t) ∧
      ∀ h, hsNorm (w1VariantAdjointRemainder D t) h ≤
        (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by
  classical
  have htp : t ∈ fixedTimeInterval T := ht
  have hCC_HS : IsHilbertSchmidt ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) :=
    SI.hU4 t ht
  have hH := w1_variant_H_isHilbertSchmidt D SI ht
  have hH_HS : IsHilbertSchmidt ((D.Ufam t 0 - 1) + w1VariantKop D t) := hH.1
  have hHadj_HS : IsHilbertSchmidt (((D.Ufam t 0 - 1) + w1VariantKop D t)†) :=
    ps_isHilbertSchmidt_adjoint _ hH_HS
  have hsum1 : IsHilbertSchmidt
      ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) + ((D.Ufam t 0 - 1) + w1VariantKop D t)) :=
    ps_isHilbertSchmidt_add _ _ hCC_HS hH_HS
  have hsum2 : IsHilbertSchmidt
      ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) + ((D.Ufam t 0 - 1) + w1VariantKop D t) +
        ((D.Ufam t 0 - 1) + w1VariantKop D t)†) :=
    ps_isHilbertSchmidt_add _ _ hsum1 hHadj_HS
  have hEq := w1_variant_adjoint_remainder_eq D t
  refine ⟨by rw [hEq]; exact hsum2, ?_⟩
  intro h
  have hnormeq : hsNorm (w1VariantAdjointRemainder D t) h =
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + w1VariantKop D t) + ((D.Ufam t 0 - 1) + w1VariantKop D t)†) hsum2 :=
    hsNorm_congr_op hEq h hsum2
  have hCCnorm : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS ≤
      SI.CU ^ 2 * t ^ 2 := by
    have hsq : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS =
        schatten4Norm (D.Ufam t 0 - 1) (SI.hU4 t ht) ^ 2 := by
      have h1 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS =
          hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) (SI.hU4 t ht) :=
        hsNorm_congr_proof hCC_HS (SI.hU4 t ht)
      rw [h1]
      unfold schatten4Norm
      exact (Real.sq_sqrt (hsNorm_nonneg _ _)).symm
    rw [hsq]
    calc schatten4Norm (D.Ufam t 0 - 1) (SI.hU4 t ht) ^ 2
        ≤ (SI.CU * t) ^ 2 :=
          pow_le_pow_left₀ (schatten4Norm_nonneg _ _) (SI.hU4_bound t ht) 2
      _ = SI.CU ^ 2 * t ^ 2 := by ring
  have hHnorm : hsNorm ((D.Ufam t 0 - 1) + w1VariantKop D t) hH_HS ≤ SI.C4 * SI.CU * t ^ 2 :=
    hH.2 hH_HS
  have hHadjnorm : hsNorm (((D.Ufam t 0 - 1) + w1VariantKop D t)†) hHadj_HS ≤
      SI.C4 * SI.CU * t ^ 2 := by
    rw [hsNorm_adjoint_eq ((D.Ufam t 0 - 1) + w1VariantKop D t) hH_HS]
    exact hH.2 hH_HS
  have hstep1 := hsNorm_add_le hsum1 hHadj_HS hsum2
  have hstep2 := hsNorm_add_le hCC_HS hH_HS hsum1
  have hpoly : SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2 + SI.C4 * SI.CU * t ^ 2 =
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 := by ring
  have H1 : hsNorm (w1VariantAdjointRemainder D t) h ≤
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + w1VariantKop D t) + ((D.Ufam t 0 - 1) + w1VariantKop D t)†) hsum2 :=
    le_of_eq hnormeq
  have H2 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + w1VariantKop D t) + ((D.Ufam t 0 - 1) + w1VariantKop D t)†) hsum2 ≤
      hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + w1VariantKop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + w1VariantKop D t)†) hHadj_HS := hstep1
  have H3 : hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1) +
        ((D.Ufam t 0 - 1) + w1VariantKop D t)) hsum1 +
        hsNorm (((D.Ufam t 0 - 1) + w1VariantKop D t)†) hHadj_HS ≤
      (hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + w1VariantKop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + w1VariantKop D t)†) hHadj_HS :=
    add_le_add hstep2 le_rfl
  have H4 : (hsNorm ((D.Ufam t 0 - 1)† ∘L (D.Ufam t 0 - 1)) hCC_HS +
        hsNorm ((D.Ufam t 0 - 1) + w1VariantKop D t) hH_HS) +
        hsNorm (((D.Ufam t 0 - 1) + w1VariantKop D t)†) hHadj_HS ≤
      (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 :=
    add_le_add (add_le_add hCCnorm hHnorm) hHadjnorm
  have H5 : (SI.CU ^ 2 * t ^ 2 + SI.C4 * SI.CU * t ^ 2) + SI.C4 * SI.CU * t ^ 2 ≤
      (SI.CU ^ 2 + 2 * SI.C4 * SI.CU) * t ^ 2 :=
    le_of_eq hpoly
  exact H1.trans (H2.trans (H3.trans (H4.trans H5)))



end RieszChaos.ProofsB
