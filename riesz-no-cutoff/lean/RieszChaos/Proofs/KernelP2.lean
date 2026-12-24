module

public import RieszChaos.Proofs.KernelP1
public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.ProofsB.InterfaceAudit

/-!
# Dyson propagator facts on `ℝ` (extension of the generator by clamping)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

set_option linter.unusedSectionVars false

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Clamp of a real parameter to `[a,b]`. -/
noncomputable def kpProj (a b r : ℝ) : ℝ := max a (min b r)

lemma kpProj_continuous (a b : ℝ) : Continuous (kpProj a b) := by
  unfold kpProj; fun_prop

lemma kpProj_mem {a b : ℝ} (hab : a ≤ b) (r : ℝ) : kpProj a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma kpProj_of_mem {a b r : ℝ} (hr : r ∈ Icc a b) : kpProj a b r = r := by
  unfold kpProj
  rw [min_eq_right hr.2, max_eq_right hr.1]

/-- Extension of a time-indexed family to `ℝ` by clamping the time. -/
noncomputable def kpExt (T : ℝ → 𝔸) (a b : ℝ) : ℝ → 𝔸 := fun r => T (kpProj a b r)

lemma kp_dyson_cont {T : ℝ → 𝔸} (hT : Continuous T) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => pr_dyson T p.2 n p.1) := by
  induction n with
  | zero => simpa [pr_dyson] using (continuous_const : Continuous fun _ : ℝ × ℝ => (1 : 𝔸))
  | succ n ih =>
    have hG : Continuous (fun q : (ℝ × ℝ) × ℝ => T q.2 * pr_dyson T q.1.2 n q.2) :=
      (hT.comp continuous_snd).mul
        (ih.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
    have hc : ∀ p : ℝ × ℝ, Continuous (fun r : ℝ => T r * pr_dyson T p.2 n r) :=
      fun p => hT.mul (ih.comp (continuous_id.prodMk continuous_const))
    have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := (0 : ℝ))
      (f := fun (p : ℝ × ℝ) (r : ℝ) => T r * pr_dyson T p.2 n r)
      (s := fun p : ℝ × ℝ => p.1) hG continuous_fst
    have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := (0 : ℝ))
      (f := fun (p : ℝ × ℝ) (r : ℝ) => T r * pr_dyson T p.2 n r)
      (s := fun p : ℝ × ℝ => p.2) hG continuous_snd
    have hfun : (fun p : ℝ × ℝ => pr_dyson T p.2 (n + 1) p.1) =
        fun p => -((∫ r in (0 : ℝ)..p.1, T r * pr_dyson T p.2 n r) -
          ∫ r in (0 : ℝ)..p.2, T r * pr_dyson T p.2 n r) := by
      funext p
      rw [intervalIntegral.integral_interval_sub_left
        ((hc p).intervalIntegrable 0 p.1) ((hc p).intervalIntegrable 0 p.2)]
      rfl
    rw [hfun]
    exact (h1.sub h2).neg

lemma kp_pr_U_contOn {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) (R : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => pr_U T p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine continuousOn_tsum
    (u := fun n : ℕ => ‖(1 : 𝔸)‖ * ((M * (2 * |R|)) ^ n / (n.factorial : ℝ)))
    (fun n => (kp_dyson_cont hT n).continuousOn) ?_ ?_
  · exact (Real.summable_pow_div_factorial _).mul_left _
  · intro n p hp
    have hA : |p.1| ≤ |R| := by
      rw [abs_le]; constructor <;> linarith [le_abs_self R, neg_le_abs R, hp.1.1, hp.1.2]
    have hB : |p.2| ≤ |R| := by
      rw [abs_le]; constructor <;> linarith [le_abs_self R, neg_le_abs R, hp.2.1, hp.2.2]
    have hb : |p.1 - p.2| ≤ 2 * |R| := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 hA, abs_le.1 hB]
    have hpow : (M * |p.1 - p.2|) ^ n ≤ (M * (2 * |R|)) ^ n :=
      pow_le_pow_left₀ (mul_nonneg hM0 (abs_nonneg _)) (mul_le_mul_of_nonneg_left hb hM0) n
    have h := pr_dyson_norm_le hT hM p.2 n p.1
    calc ‖pr_dyson T p.2 n p.1‖ ≤ ‖(1 : 𝔸)‖ * (M * |p.1 - p.2|) ^ n / (n.factorial : ℝ) := h
      _ ≤ ‖(1 : 𝔸)‖ * (M * (2 * |R|)) ^ n / (n.factorial : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = ‖(1 : 𝔸)‖ * ((M * (2 * |R|)) ^ n / (n.factorial : ℝ)) := mul_div_assoc _ _ _

/-- Joint continuity of the Dyson propagator `(t,s) ↦ U_{t,s}` on `ℝ²`. -/
lemma kp_pr_U_cont {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M) :
    Continuous (fun p : ℝ × ℝ => pr_U T p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hmem : Icc (-(|p.1| + |p.2| + 1)) (|p.1| + |p.2| + 1) ×ˢ
      Icc (-(|p.1| + |p.2| + 1)) (|p.1| + |p.2| + 1) ∈ 𝓝 p := by
    apply prod_mem_nhds
    · apply Icc_mem_nhds <;> linarith [le_abs_self p.1, neg_le_abs p.1, abs_nonneg p.2]
    · apply Icc_mem_nhds <;> linarith [le_abs_self p.2, neg_le_abs p.2, abs_nonneg p.1]
  exact (kp_pr_U_contOn hT hM _).continuousAt hmem

/-- Backward integral equation `U_{t,s} = 1 - ∫_s^t U_{t,r} T_r dr` for the Dyson propagator. -/
lemma kp_pr_U_back {T : ℝ → 𝔸} (hT : Continuous T) {M : ℝ} (hM : ∀ r, ‖T r‖ ≤ M)
    (t s : ℝ) :
    pr_U T t s = 1 - ∫ r in s..t, pr_U T t r * T r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun x => pr_U T t x) (pr_U T t σ * T σ) σ := by
    intro σ
    have hG : HasDerivWithinAt (fun x => pr_U T x σ) (-(T σ))
        (Icc (σ - 1) (σ + 1)) σ := by
      have h : HasDerivAt (fun x => pr_U T x σ) (-(T σ * pr_U T σ σ)) σ :=
        pr_W_hasDerivAt hT hM σ σ
      rw [pr_U_self, mul_one] at h
      exact h.hasDerivWithinAt
    have hGH : (fun x => pr_U T x σ) σ * (fun x => pr_U T σ x) σ = 1 := by
      simp only [pr_U_self, mul_one]
    have hHG : ∀ x ∈ Icc (σ - 1) (σ + 1),
        (fun x => pr_U T σ x) x * (fun x => pr_U T x σ) x = 1 := by
      intro x _
      simp only
      rw [pr_U_comp hT hM σ x σ, pr_U_self]
    have hHb : ∀ x ∈ Icc (σ - 1) (σ + 1), ‖(fun x => pr_U T σ x) x‖ ≤ ‖(1 : 𝔸)‖ * Real.exp M := by
      intro x hx
      have h1 : |σ - x| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      refine (RieszChaos.ProofsB.pr_U_norm_le hT hM x σ).trans ?_
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Real.exp_le_exp.2 (mul_le_of_le_one_right hM0 h1)
    have hH := rb_inv_hasDerivWithinAt hG hGH hHG hHb
    have hH' : HasDerivAt (fun x => pr_U T σ x) (T σ) σ := by
      have h := hH.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
      rw [pr_U_self] at h
      simpa using h
    have heq : (fun x => pr_U T t x) = fun x => pr_U T t σ * pr_U T σ x :=
      funext fun x => (pr_U_comp hT hM t σ x).symm
    rw [heq]
    exact hH'.const_mul (pr_U T t σ)
  have hcont : Continuous fun r => pr_U T t r * T r :=
    ((kp_pr_U_cont hT hM).comp (continuous_const.prodMk continuous_id)).mul hT
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => pr_U T t x) (f' := fun r => pr_U T t r * T r) (a := s) (b := t)
    (fun x _ => hderiv x) (hcont.intervalIntegrable s t)
  rw [pr_U_self] at hFTC
  rw [hFTC]
  simp

/-- The clamped Dyson propagator is a linearised propagator on `[a,b]`. -/
lemma kp_isProp {μ : Measure Phase} {a b : ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hrep : ∀ t ∈ Icc a b, RepresentsIntegralOperator (K t) (T t))
    (hcont : ContinuousOn T (Icc a b)) (hab : a ≤ b) :
    IsLinearisedPropagator (Icc a b) K T (fun t s => pr_U (kpExt T a b) t s) := by
  set Tt := kpExt T a b with hTt
  have hTc : Continuous Tt :=
    hcont.comp_continuous (kpProj_continuous a b) (fun x => kpProj_mem hab x)
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (kpProj_mem hab r)
  have hTeq : ∀ r ∈ Icc a b, Tt r = T r := fun r hr => by
    simp [hTt, kpExt, kpProj_of_mem hr]
  refine ⟨fun s _ => pr_U_self Tt s, fun t _ s _ r _ => ?_,
    fun s hs t ht f => ?_, fun s hs t ht f => ?_, fun t ht => hrep t ht⟩
  · exact pr_U_comp hTc hTb t s r
  · show pr_U Tt t s f = f - ∫ r in s..t, T r (pr_U Tt r s f)
    have hint : IntervalIntegrable (fun r => Tt r * pr_U Tt r s) volume s t :=
      (hTc.mul ((kp_pr_U_cont hTc hTb).comp (continuous_id.prodMk continuous_const))).intervalIntegrable s t
    have hL : (∫ r in s..t, Tt r * pr_U Tt r s) f = ∫ r in s..t, (Tt r * pr_U Tt r s) f :=
      ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f).intervalIntegral_comp_comm hint).symm
    have h1 : pr_U Tt t s f = (1 - ∫ r in s..t, Tt r * pr_U Tt r s) f := by
      rw [← pr_U_integral_eq hTc hTb s t]
    have h2 : (1 - ∫ r in s..t, Tt r * pr_U Tt r s) f =
        f - (∫ r in s..t, Tt r * pr_U Tt r s) f := rfl
    rw [h1, h2, hL]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    show Tt r (pr_U Tt r s f) = T r (pr_U Tt r s f)
    rw [hTeq r (Set.uIcc_subset_Icc hs ht hr)]
  · show IntervalIntegrable (fun r => T r (pr_U Tt r s f)) volume s t
    have hc : Continuous fun r => Tt r (pr_U Tt r s f) :=
      hTc.clm_apply (((kp_pr_U_cont hTc hTb).comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
    refine (hc.intervalIntegrable s t).congr_ae ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc (fun r hr => ?_)
    show Tt r (pr_U Tt r s f) = T r (pr_U Tt r s f)
    rw [hTeq r (Set.uIcc_subset_Icc hs ht (Set.uIoc_subset_uIcc hr))]

end RieszChaos.Proofs

end
