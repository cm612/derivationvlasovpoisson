module

public import RieszChaos.Proofs.KernelP13
public import RieszChaos.ProofsB.ECM1WeakChainDiff
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}
open scoped Interval in
/-- Triangular Fubini identity on `a ≤ b`. -/
lemma kp8_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ x in a..b, ∫ y in a..x, f x y = ∫ y in a..b, ∫ x in y..b, f x y := by
  set S := Ioc a b with hSdef
  set G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => f p.1 p.2) with hG
  have hS : MeasurableSet S := measurableSet_Ioc
  have hT : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hintG : Integrable G ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    have hK : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hfc : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc a b ×ˢ Icc a b) :=
      hf.continuousOn.integrableOn_compact hK
    have hsub : S ×ˢ S ⊆ Icc a b ×ˢ Icc a b :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (hfc.mono_set hsub).indicator hT
  have hinner1 : ∀ x ∈ S, ∫ y in S, G (x, y) = ∫ y in a..x, f x y := by
    intro x hx
    have hxb : x ≤ b := hx.2
    have hax : a < x := hx.1
    have e : ∀ y, G (x, y) = (Iic x).indicator (f x) y := by
      intro y
      by_cases h : y ≤ x
      · simp [hG, Set.indicator, h]
      · simp [hG, Set.indicator, h]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hax.le]
    rw [show S ∩ Iic x = Ioc a x from Set.ext fun y => ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, le_trans h.2 hxb⟩, h.2⟩⟩]
  have hinner2 : ∀ y ∈ S, ∫ x in S, G (x, y) = ∫ x in y..b, f x y := by
    intro y hy
    have hyb : y ≤ b := hy.2
    have hay : a < y := hy.1
    have e : ∀ x, G (x, y) = (Ici y).indicator (fun x => f x y) x := by
      intro x
      by_cases h : y ≤ x
      · simp [hG, Set.indicator, h]
      · simp [hG, Set.indicator, h]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ici]
    rw [show S ∩ Ici y = Icc y b from Set.ext fun x =>
      ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_lt_of_le hay h.1, h.2⟩, h.1⟩⟩]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hyb]
  have LHS : ∫ x in a..b, ∫ y in a..x, f x y = ∫ x in S, ∫ y in S, G (x, y) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun hS fun x hx => (hinner1 x hx).symm
  have RHS : ∫ y in a..b, ∫ x in y..b, f x y = ∫ y in S, ∫ x in S, G (x, y) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun hS fun y hy => (hinner2 y hy).symm
  rw [LHS, RHS]
  exact integral_integral_swap (f := fun x y => G (x, y)) hintG

/-- Second triangular Fubini identity on `a ≤ b`. -/
lemma kp8_swap2 {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ x in a..b, ∫ y in x..b, f x y = ∫ y in a..b, ∫ x in a..y, f x y := by
  have hf' : Continuous (fun p : ℝ × ℝ => (fun x y => f y x) p.1 p.2) :=
    hf.comp continuous_swap
  exact (kp8_swap hf' hab).symm

/-- Triangular Fubini identity for arbitrary orientation of the endpoints. -/
lemma kp8_swap_gen {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a b : ℝ) :
    ∫ x in a..b, ∫ y in a..x, f x y = ∫ y in a..b, ∫ x in y..b, f x y := by
  rcases le_total a b with hab | hab
  · exact kp8_swap hf hab
  · have h := kp8_swap2 hf hab
    have eA : ∫ x in a..b, ∫ y in a..x, f x y = ∫ x in b..a, ∫ y in x..a, f x y := by
      rw [intervalIntegral.integral_symm b a, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [intervalIntegral.integral_symm x a, neg_neg]
    have eR : ∫ y in a..b, ∫ x in y..b, f x y = ∫ y in b..a, ∫ x in b..y, f x y := by
      rw [intervalIntegral.integral_symm b a, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [intervalIntegral.integral_symm y b]
    rw [eA, eR]
    exact h

/-! ### Differentiability of `kpC` in `s` and `t` -/

lemma kp8_B_cont (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (z z' : Phase) :
    Continuous (fun q : ℝ × ℝ => kpB hK Tx q.1 q.2 z z') :=
  (kpB_continuous hK hTc hM).comp (f := fun q : ℝ × ℝ => (q.1, q.2, z, z')) (by fun_prop)

lemma kp8_K_cont (hK : WKernel μ Kx) (z z' : Phase) :
    Continuous (fun r : ℝ => Kx r z z') :=
  hK.cont.comp (f := fun r : ℝ => (r, z, z')) (by fun_prop)

/-- `kpC` is differentiable in the upper time `t`. -/
theorem kpC_hasDerivAt_t (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z z' : Phase) :
    HasDerivAt (fun τ => kpC hK Tx τ s z z')
      (-Kx t z z' + ∫ r' in s..t, kpB hK Tx t r' z z') t := by
  have hKc := kp8_K_cont hK z z'
  have hG : Continuous (fun r : ℝ => kpG hK Tx s r (z, z')) :=
    (kpG_cont hK hTc hM s).comp (f := fun r : ℝ => ((z, z'), r)) (by fun_prop)
  have h1 : HasDerivAt (fun τ => ∫ r in s..τ, Kx r z z') (Kx t z z') t :=
    intervalIntegral.integral_hasDerivAt_right (hKc.intervalIntegrable _ _)
      (hKc.stronglyMeasurableAtFilter volume _) hKc.continuousAt
  have h2 : HasDerivAt (fun τ => ∫ r in s..τ, kpG hK Tx s r (z, z')) (kpG hK Tx s t (z, z')) t :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      (hG.stronglyMeasurableAtFilter volume _) hG.continuousAt
  have e : (fun τ => kpC hK Tx τ s z z')
      = fun τ => -(∫ r in s..τ, Kx r z z') + ∫ r in s..τ, kpG hK Tx s r (z, z') := rfl
  rw [e]
  exact h1.neg.add h2

/-- `kpC` is differentiable in the lower time `s`. -/
theorem kpC_hasDerivAt_s (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z z' : Phase) :
    HasDerivAt (fun σ => kpC hK Tx t σ z z')
      (Kx s z z' - ∫ r in s..t, kpB hK Tx r s z z') s := by
  have hKc := kp8_K_cont hK z z'
  have hBc := kp8_B_cont hK hTc hM z z'
  have hF : Continuous (fun q : ℝ × ℝ => kpB hK Tx q.2 q.1 z z') := hBc.comp continuous_swap
  have hHc : Continuous (fun r' : ℝ => ∫ r in r'..t, kpB hK Tx r r' z z') :=
    kp7_cont_var (F := fun (r' : ℝ) (r : ℝ) => kpB hK Tx r r' z z') hF continuous_id
      continuous_const
  have hkey : ∀ σ, kpC hK Tx t σ z z'
      = -(∫ r in σ..t, Kx r z z') + ∫ r' in σ..t, ∫ r in r'..t, kpB hK Tx r r' z z' := by
    intro σ
    have hswap := kp8_swap_gen (f := fun r r' => kpB hK Tx r r' z z') hBc σ t
    unfold kpC
    congr 1
  have e : (fun σ => kpC hK Tx t σ z z')
      = fun σ => -(∫ r in σ..t, Kx r z z') + ∫ r' in σ..t, ∫ r in r'..t, kpB hK Tx r r' z z' :=
    funext hkey
  have hK1 : HasDerivAt (fun σ => ∫ r in σ..t, Kx r z z') (-Kx s z z') s :=
    intervalIntegral.integral_hasDerivAt_left (hKc.intervalIntegrable _ _)
      (hKc.stronglyMeasurableAtFilter volume _) hKc.continuousAt
  have hH1 : HasDerivAt (fun σ => ∫ r' in σ..t, ∫ r in r'..t, kpB hK Tx r r' z z')
      (-∫ r in s..t, kpB hK Tx r s z z') s :=
    intervalIntegral.integral_hasDerivAt_left (hHc.intervalIntegrable _ _)
      (hHc.stronglyMeasurableAtFilter volume _) hHc.continuousAt
  rw [e]
  convert hK1.neg.add hH1 using 1
  ring


/-! ==== KernelP9.lean ==== -/


variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

instance kp9_finite_uIoc (a b : ℝ) : IsFiniteMeasure (volume.restrict (uIoc a b)) := by
  unfold uIoc
  infer_instance

/-- Integrability on `S × Phase` of a dominated, a.e. strongly measurable integrand. -/
lemma kp9_integrable_prod {F : ℝ → Phase → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    [IsFiniteMeasure (volume.restrict S)]
    (hm : AEStronglyMeasurable (fun p : ℝ × Phase => F p.1 p.2)
      ((volume.restrict S).prod μ))
    {g0 : Phase → ℝ} (hg : Integrable g0 μ) (hb : ∀ x ∈ S, ∀ z, |F x z| ≤ g0 z) :
    Integrable (fun p : ℝ × Phase => F p.1 p.2) ((volume.restrict S).prod μ) := by
  have hs : MeasurableSet {p : ℝ × Phase | p.1 ∈ S} :=
    hS.preimage measurable_fst
  have hae : ∀ᵐ p ∂((volume.restrict S).prod μ), p.1 ∈ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      ((ae_restrict_mem hS).mono fun x hx => ae_of_all _ fun y => hx)
  have hg' : Integrable (fun p : ℝ × Phase => (1 : ℝ) * g0 p.2)
      ((volume.restrict S).prod μ) :=
    (integrable_const (1 : ℝ)).mul_prod hg
  refine Integrable.mono' hg' hm ?_
  filter_upwards [hae] with p hp
  rw [one_mul, Real.norm_eq_abs]
  exact hb p.1 hp p.2

/-- Fubini on an interval `a ≤ b` with a dominated integrand. -/
lemma kp9_fubini_le {F : ℝ → Phase → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm : AEStronglyMeasurable (fun p : ℝ × Phase => F p.1 p.2)
      ((volume.restrict (Ioc a b)).prod μ))
    {g0 : Phase → ℝ} (hg : Integrable g0 μ) (hb : ∀ x ∈ Ioc a b, ∀ z, |F x z| ≤ g0 z) :
    ∫ x in a..b, (∫ z, F x z ∂μ) = ∫ z, (∫ x in a..b, F x z) ∂μ := by
  have hint := kp9_integrable_prod measurableSet_Ioc hm hg hb
  rw [intervalIntegral.integral_of_le hab]
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_integral_swap hint

/-- Fubini on an oriented interval `a..b`. -/
lemma kp9_fubini {F : ℝ → Phase → ℝ} {a b : ℝ}
    [IsFiniteMeasure (volume.restrict (uIoc a b))]
    (hm : AEStronglyMeasurable (fun p : ℝ × Phase => F p.1 p.2)
      ((volume.restrict (uIoc a b)).prod μ))
    {g0 : Phase → ℝ} (hg : Integrable g0 μ) (hb : ∀ x ∈ uIoc a b, ∀ z, |F x z| ≤ g0 z) :
    ∫ x in a..b, (∫ z, F x z ∂μ) = ∫ z, (∫ x in a..b, F x z) ∂μ := by
  rcases le_total a b with hab | hab
  · rw [uIoc_of_le hab] at hm hb
    exact kp9_fubini_le hab hm hg hb
  · have hm' : AEStronglyMeasurable (fun p : ℝ × Phase => F p.1 p.2)
        ((volume.restrict (Ioc b a)).prod μ) := by
      rwa [uIoc_of_ge hab] at hm
    have hb' : ∀ x ∈ Ioc b a, ∀ z, |F x z| ≤ g0 z := by
      rw [uIoc_of_ge hab] at hb; exact hb
    have h := kp9_fubini_le hab hm' hg hb'
    simp only [intervalIntegral.integral_symm b a, MeasureTheory.integral_neg]
    rw [h]

/-- Integrability of the pairing integrand over an oriented interval. -/
lemma kp9_integrable_uIoc {F : ℝ → Phase → ℝ} {a b : ℝ}
    [IsFiniteMeasure (volume.restrict (uIoc a b))]
    (hm : AEStronglyMeasurable (fun p : ℝ × Phase => F p.1 p.2)
      ((volume.restrict (uIoc a b)).prod μ))
    {g0 : Phase → ℝ} (hg : Integrable g0 μ) (hb : ∀ x ∈ uIoc a b, ∀ z, |F x z| ≤ g0 z) :
    Integrable (fun p : ℝ × Phase => F p.1 p.2) ((volume.restrict (uIoc a b)).prod μ) :=
  kp9_integrable_prod measurableSet_uIoc hm hg hb

/-- Continuity of `(r,z) ↦ ⟪kpSec r z, g r⟫`. -/
lemma kp9_inner_cont {Kx : ℝ → Phase → Phase → ℝ} (hK : WKernel μ Kx)
    {g : ℝ → Lp ℝ 2 μ} (hg : Continuous g) :
    Continuous (fun p : ℝ × Phase => inner ℝ (kpSec hK p.1 p.2) (g p.1)) :=
  (kp_sec_cont hK).inner (hg.comp continuous_fst)

/-- The Lp-valued interval integral of a continuous family, paired with a kernel. -/
lemma kp9_pointwise_interval {Kx : ℝ → Phase → Phase → ℝ} (hK : WKernel μ Kx)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    {g : ℝ → Lp ℝ 2 μ} (hg : Continuous g) (a b : ℝ) :
    ∀ᵐ z ∂μ, ((∫ r in a..b, Tx r (g r) : Lp ℝ 2 μ) : Phase → ℝ) z
      = ∫ r in a..b, inner ℝ (kpSec hK r z) (g r) := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  obtain ⟨Cg, hCg⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hg.continuousOn
  have hbd : ∀ r ∈ uIcc a b, ∀ z, ‖inner ℝ (kpSec hK r z) (g r)‖ ≤ CK * Cg := by
    intro r hr z
    calc ‖inner ℝ (kpSec hK r z) (g r)‖ ≤ ‖kpSec hK r z‖ * ‖g r‖ :=
          norm_inner_le_norm _ _
      _ ≤ CK * Cg := mul_le_mul (kpSec_norm_le hK hCK0 hCK r z) (hCg r hr)
        (norm_nonneg _) hCK0
  set G : Phase → ℝ := fun z => ∫ r in a..b, inner ℝ (kpSec hK r z) (g r) with hGdef
  have hGc : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z r => inner ℝ (kpSec hK r z) (g r))
      ((kp9_inner_cont hK hg).comp (continuous_snd.prodMk continuous_fst)) a b
  have hGb : ∀ z, ‖G z‖ ≤ (CK * Cg) * |b - a| := fun z =>
    intervalIntegral.norm_integral_le_of_norm_le_const (fun r hr => hbd r (uIoc_subset_uIcc hr) z)
  have hGL : MemLp G 2 μ :=
    MemLp.of_bound hGc.aestronglyMeasurable _ (ae_of_all _ fun z => hGb z)
  have hYeq : (∫ r in a..b, Tx r (g r)) = hGL.toLp G := by
    apply ext_inner_left ℝ
    intro h
    have hint : IntervalIntegrable (fun r => Tx r (g r)) volume a b :=
      (hTc.clm_apply hg).intervalIntegrable a b
    have e1 : inner ℝ h (∫ r in a..b, Tx r (g r))
        = ∫ r in a..b, inner ℝ h (Tx r (g r)) := by
      have := (innerSL ℝ h).intervalIntegral_comp_comm hint
      simpa using this.symm
    have e2 : ∀ r, inner ℝ h (Tx r (g r))
        = ∫ z, inner ℝ (kpSec hK r z) (g r) * (h : Phase → ℝ) z ∂μ := fun r => by
      rw [real_inner_comm, kp_inner_T hK hR r (g r) h]
    have hm : AEStronglyMeasurable
        (fun p : ℝ × Phase => inner ℝ (kpSec hK p.1 p.2) (g p.1) * (h : Phase → ℝ) p.2)
        ((volume.restrict (uIoc a b)).prod μ) :=
      (kp9_inner_cont hK hg).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc a b)) (ν := μ)))
    have hg0 : Integrable (fun z => (CK * Cg) * |(h : Phase → ℝ) z|) μ :=
      ((Lp.memLp h).integrable one_le_two).abs.const_mul (CK * Cg)
    have hb : ∀ x ∈ uIoc a b, ∀ z,
        |inner ℝ (kpSec hK x z) (g x) * (h : Phase → ℝ) z| ≤ (CK * Cg) * |(h : Phase → ℝ) z| := by
      intro x hx z
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hbd x (uIoc_subset_uIcc hx) z) (abs_nonneg _)
    have hfub := kp9_fubini (μ := μ) (F := fun r z => inner ℝ (kpSec hK r z) (g r) * (h : Phase → ℝ) z)
      hm hg0 hb
    have e3 : ∫ r in a..b, inner ℝ h (Tx r (g r))
        = ∫ r in a..b, ∫ z, inner ℝ (kpSec hK r z) (g r) * (h : Phase → ℝ) z ∂μ :=
      intervalIntegral.integral_congr (fun r _ => e2 r)
    rw [e1, e3, hfub]
    rw [L2.inner_def]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hGL] with z hz
    simp only [intervalIntegral.integral_mul_const]
    rw [hz]
    simp only [RCLike.inner_apply, conj_trivial]
    rfl
  filter_upwards [MemLp.coeFn_toLp hGL] with z hz
  rw [hYeq]
  exact hz


/-! ### Integral equations for `pr_U` applied to a vector -/

lemma kp9_sub_apply (A B : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (φ : Lp ℝ 2 μ) :
    (A - B) φ = A φ - B φ := rfl

lemma kp9_one_apply (φ : Lp ℝ 2 μ) : (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) φ = φ := rfl

/-- `U t s φ = φ - ∫ₛᵗ T_r (U r s φ) dr`. -/
lemma kp9_integral_eq {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx) {M : ℝ}
    (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (φ : Lp ℝ 2 μ) :
    pr_U Tx t s φ = φ - ∫ r in s..t, Tx r (pr_U Tx r s φ) := by
  have hint : IntervalIntegrable (fun r => Tx r * pr_U Tx r s) volume s t :=
    (hTc.mul ((kp_pr_U_cont hTc hM).comp (continuous_id.prodMk continuous_const))).intervalIntegrable
      s t
  have hL : (∫ r in s..t, Tx r * pr_U Tx r s) φ = ∫ r in s..t, (Tx r * pr_U Tx r s) φ :=
    ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) φ).intervalIntegral_comp_comm hint).symm
  rw [pr_U_integral_eq hTc hM s t, kp9_sub_apply, kp9_one_apply, hL]
  congr 1

/-- `U t s φ = φ - ∫ₛᵗ U t r (T_r φ) dr`. -/
lemma kp9_back_apply {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx) {M : ℝ}
    (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (φ : Lp ℝ 2 μ) :
    pr_U Tx t s φ = φ - ∫ r in s..t, pr_U Tx t r (Tx r φ) := by
  have hint : IntervalIntegrable (fun r => pr_U Tx t r * Tx r) volume s t :=
    (((kp_pr_U_cont hTc hM).comp (continuous_const.prodMk continuous_id)).mul hTc).intervalIntegrable
      s t
  have hL : (∫ r in s..t, pr_U Tx t r * Tx r) φ = ∫ r in s..t, (pr_U Tx t r * Tx r) φ :=
    ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) φ).intervalIntegral_comp_comm hint).symm
  rw [kp_pr_U_back hTc hM t s, kp9_sub_apply, kp9_one_apply, hL]
  congr 1

/-- Pairing of a kernel section with `U r s φ`, by the backward equation. -/
lemma kp9_sec_pair (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (r s : ℝ) (z : Phase)
    (φ : Lp ℝ 2 μ) :
    inner ℝ (kpSec hK r z) (pr_U Tx r s φ)
      = (∫ w, Kx r z w * (φ : Phase → ℝ) w ∂μ)
        - ∫ r' in s..r, ∫ w, (φ : Phase → ℝ) w * kpB hK Tx r r' z w ∂μ := by
  have hint : IntervalIntegrable (fun r' => pr_U Tx r r' (Tx r' φ)) volume s r :=
    (((kp_pr_U_cont hTc hM).comp (continuous_const.prodMk continuous_id)).clm_apply
      (hTc.clm_apply continuous_const)).intervalIntegrable s r
  rw [kp9_back_apply hTc hM r s φ, inner_sub_right, kp_inner_sec hK r z φ]
  congr 1
  have e : (∫ r' in s..r, inner ℝ (kpSec hK r z) (pr_U Tx r r' (Tx r' φ)))
      = inner ℝ (kpSec hK r z) (∫ r' in s..r, pr_U Tx r r' (Tx r' φ)) :=
    (innerSL ℝ (kpSec hK r z)).intervalIntegral_comp_comm hint
  rw [← e]
  apply intervalIntegral.integral_congr
  intro r' _
  simp only
  rw [kp_inner_sec_comp hK hR (pr_U Tx r r') r r' φ (kpSec hK r z)]
  rfl

/-- The Dyson propagator is bounded on `uIcc s t` in the kernel-pairing sense. -/
lemma kp9_abs_sub_uIcc {s t r r' : ℝ} (hr : r ∈ uIcc s t) (hr' : r' ∈ uIcc s t) :
    |r - r'| ≤ |t - s| := by
  rw [Set.mem_uIcc] at hr hr'
  rw [abs_le]
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hr' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    constructor <;>
    linarith [le_abs_self (t - s), neg_abs_le (t - s), le_abs_self (s - t), neg_abs_le (s - t),
      abs_sub_comm t s]

lemma kp9_kpB_bound (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) :
    ∃ Bk : ℝ, 0 ≤ Bk ∧ ∀ r ∈ uIcc s t, ∀ r' ∈ uIcc s t, ∀ z w : Phase,
      |kpB hK Tx r r' z w| ≤ Bk := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hn1 : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ := norm_nonneg _
  have hexp : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |t - s|) :=
    mul_nonneg hn1 (Real.exp_pos _).le
  refine ⟨CK * ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |t - s|)) * CK),
    mul_nonneg hCK0 (mul_nonneg hexp hCK0), ?_⟩
  intro r hr r' hr' z w
  unfold kpB
  have h1 := abs_real_inner_le_norm (kpSec hK r z) (pr_U Tx r r' (kpSecL hK r' w))
  have h2 : ‖kpSec hK r z‖ ≤ CK := kpSec_norm_le hK hCK0 hCK r z
  have h3 : ‖pr_U Tx r r' (kpSecL hK r' w)‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |t - s|)) * CK := by
    calc ‖pr_U Tx r r' (kpSecL hK r' w)‖ ≤ ‖pr_U Tx r r'‖ * ‖kpSecL hK r' w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |r - r'|)) * CK :=
          mul_le_mul (RieszChaos.ProofsB.pr_U_norm_le hTc hM r' r)
            (kpSecL_norm_le hK hCK0 hCK r' w) (norm_nonneg _)
            (mul_nonneg hn1 (Real.exp_pos _).le)
      _ ≤ (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * |t - s|)) * CK :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (kp9_abs_sub_uIcc hr hr') hM0)) hn1)
            hCK0
  exact le_trans h1 (mul_le_mul h2 h3 (norm_nonneg _) hCK0)


/-! ==== KernelP9b.lean ==== -/


variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- The inner time integral `∫ r' in s..r, kpB r r' z w`. -/
noncomputable def kp9I (hK : WKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (s : ℝ) (z : Phase) (r : ℝ) (w : Phase) : ℝ :=
  ∫ r' in s..r, kpB hK Tx r r' z w

lemma kp9I_cont (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) (z : Phase) :
    Continuous (fun p : ℝ × Phase => kp9I hK Tx s z p.1 p.2) := by
  have hF : Continuous (fun q : (ℝ × Phase) × ℝ => kpB hK Tx q.1.1 q.2 z q.1.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : (ℝ × Phase) × ℝ => (q.1.1, q.2, z, q.1.2))
      (by fun_prop)
  exact kp7_cont_var (F := fun y x => kpB hK Tx y.1 x z y.2) hF continuous_const continuous_fst

lemma kp9I_bound (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {s t : ℝ} {Bk : ℝ} (hBk0 : 0 ≤ Bk)
    (hBk : ∀ r ∈ uIcc s t, ∀ r' ∈ uIcc s t, ∀ z w : Phase, |kpB hK Tx r r' z w| ≤ Bk)
    {r : ℝ} (hr : r ∈ uIcc s t) (z w : Phase) :
    |kp9I hK Tx s z r w| ≤ Bk * |t - s| := by
  have hs : s ∈ uIcc s t := left_mem_uIcc
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := r) (C := Bk) (f := fun r' => kpB hK Tx r r' z w)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact hBk r hr x (uIoc_subset_uIcc.trans (uIcc_subset_uIcc hs hr) hx) z w)
  rw [Real.norm_eq_abs] at h1
  unfold kp9I
  refine le_trans h1 ?_
  exact mul_le_mul_of_nonneg_left (kp9_abs_sub_uIcc hr hs) hBk0


/-- `B_φ(r) = ∫ r' in s..r, ∫ w, φ w * kpB r r' z w` equals `∫ w, φ w * kp9I s z r w`. -/
lemma kp9_B_eq (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (φ : Lp ℝ 2 μ) {s t r : ℝ}
    (z : Phase) (hr : r ∈ uIcc s t) :
    ∫ r' in s..r, ∫ w, (φ : Phase → ℝ) w * kpB hK Tx r r' z w ∂μ
      = ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hcont : Continuous (fun p : ℝ × Phase => kpB hK Tx r p.1 z p.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun p : ℝ × Phase => (r, p.1, z, p.2)) (by fun_prop)
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Phase => (φ : Phase → ℝ) p.2 * kpB hK Tx r p.1 z p.2)
      ((volume.restrict (uIoc s r)).prod μ) :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s r)) (ν := μ)) |>.mul
      hcont.aestronglyMeasurable
  have hg0 : Integrable (fun w => |(φ : Phase → ℝ) w| * Bk) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.mul_const Bk
  have hb : ∀ x ∈ uIoc s r, ∀ w,
      |(φ : Phase → ℝ) w * kpB hK Tx r x z w| ≤ |(φ : Phase → ℝ) w| * Bk := by
    intro x hx w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hBk r hr x (uIoc_subset_uIcc.trans (uIcc_subset_uIcc (left_mem_uIcc) hr) hx) z w)
      (abs_nonneg _)
  have hF := kp9_fubini (μ := μ) (a := s) (b := r)
    (F := fun x w => (φ : Phase → ℝ) w * kpB hK Tx r x z w) hm hg0 hb
  beta_reduce at hF
  rw [hF]
  simp only [kp9I, intervalIntegral.integral_const_mul]

/-! ### The Fubini identities and the representation theorem -/

lemma kp9_int_mul_left {X : Phase → ℝ} (hX : Continuous X) {C : ℝ} (hC : ∀ w, |X w| ≤ C)
    (φ : Lp ℝ 2 μ) : Integrable (fun w => (φ : Phase → ℝ) w * X w) μ := by
  refine Integrable.mono' (((Lp.memLp φ).integrable one_le_two).norm.mul_const C)
    ((Lp.aestronglyMeasurable φ).mul hX.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
  rw [norm_mul, Real.norm_eq_abs (X w)]
  exact mul_le_mul_of_nonneg_left (hC w) (norm_nonneg _)

/-- The pairing of `φ` with `r ↦ ∫ r' in s..r, kpB r r' z ·` is integrable in `r`
on `uIcc s t`, by Fubini. -/
lemma kp9_G_int (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) (z : Phase)
    (φ : Lp ℝ 2 μ) :
    IntervalIntegrable (fun r => ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ) volume s t := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hcont := kp9I_cont hK hTc hM s z
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Phase => (φ : Phase → ℝ) p.2 * kp9I hK Tx s z p.1 p.2)
      ((volume.restrict (uIoc s t)).prod μ) :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s t)) (ν := μ)) |>.mul
      hcont.aestronglyMeasurable
  have hg0 : Integrable (fun w => |(φ : Phase → ℝ) w| * (Bk * |t - s|)) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.mul_const _
  have hb : ∀ x ∈ uIoc s t, ∀ w,
      |(φ : Phase → ℝ) w * kp9I hK Tx s z x w| ≤ |(φ : Phase → ℝ) w| * (Bk * |t - s|) := by
    intro x hx w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (kp9I_bound hK hTc hM hBk0 hBk (uIoc_subset_uIcc hx) z w) (abs_nonneg _)
  have hi := kp9_integrable_uIoc (F := fun r w => (φ : Phase → ℝ) w * kp9I hK Tx s z r w)
    hm hg0 hb
  exact intervalIntegrable_iff.2 hi.integral_prod_left

lemma kp9_A_eq (hK : WKernel μ Kx) (z : Phase) (φ : Lp ℝ 2 μ) (s t : ℝ) :
    ∫ r in s..t, inner ℝ (kpSec hK r z) φ
      = ∫ w, (φ : Phase → ℝ) w * (∫ r in s..t, Kx r z w) ∂μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have e1 : ∫ r in s..t, inner ℝ (kpSec hK r z) φ
      = ∫ r in s..t, ∫ w, Kx r z w * (φ : Phase → ℝ) w ∂μ :=
    intervalIntegral.integral_congr (fun r _ => kp_inner_sec hK r z φ)
  have hcont : Continuous (fun p : ℝ × Phase => Kx p.1 z p.2) :=
    hK.cont.comp (f := fun p : ℝ × Phase => (p.1, z, p.2)) (by fun_prop)
  have hm : AEStronglyMeasurable (fun p : ℝ × Phase => Kx p.1 z p.2 * (φ : Phase → ℝ) p.2)
      ((volume.restrict (uIoc s t)).prod μ) :=
    hcont.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s t)) (ν := μ)))
  have hg0 : Integrable (fun w => CK * |(φ : Phase → ℝ) w|) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.const_mul CK
  have hb : ∀ x ∈ uIoc s t, ∀ w, |Kx x z w * (φ : Phase → ℝ) w| ≤ CK * |(φ : Phase → ℝ) w| := by
    intro x _ w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hCK x z w) (abs_nonneg _)
  have hF := kp9_fubini (μ := μ) (F := fun x w => Kx x z w * (φ : Phase → ℝ) w) hm hg0 hb
  beta_reduce at hF
  rw [e1, hF]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with w
  rw [intervalIntegral.integral_mul_const, mul_comm]

lemma kp9_G_eq (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) (z : Phase)
    (φ : Lp ℝ 2 μ) :
    ∫ r in s..t, ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ
      = ∫ w, (φ : Phase → ℝ) w * (∫ r in s..t, kp9I hK Tx s z r w) ∂μ := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hcont := kp9I_cont hK hTc hM s z
  have hm : AEStronglyMeasurable
      (fun p : ℝ × Phase => (φ : Phase → ℝ) p.2 * kp9I hK Tx s z p.1 p.2)
      ((volume.restrict (uIoc s t)).prod μ) :=
    (Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (uIoc s t)) (ν := μ)) |>.mul
      hcont.aestronglyMeasurable
  have hg0 : Integrable (fun w => |(φ : Phase → ℝ) w| * (Bk * |t - s|)) μ :=
    ((Lp.memLp φ).integrable one_le_two).abs.mul_const _
  have hb : ∀ x ∈ uIoc s t, ∀ w,
      |(φ : Phase → ℝ) w * kp9I hK Tx s z x w| ≤ |(φ : Phase → ℝ) w| * (Bk * |t - s|) := by
    intro x hx w
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (kp9I_bound hK hTc hM hBk0 hBk (uIoc_subset_uIcc hx) z w) (abs_nonneg _)
  have hF := kp9_fubini (μ := μ)
    (F := fun r w => (φ : Phase → ℝ) w * kp9I hK Tx s z r w) hm hg0 hb
  beta_reduce at hF
  rw [hF]
  simp only [intervalIntegral.integral_const_mul]

lemma kp9_int_X1 (hK : WKernel μ Kx) (z : Phase) (φ : Lp ℝ 2 μ) (s t : ℝ) :
    Integrable (fun w => (φ : Phase → ℝ) w * (∫ r in s..t, Kx r z w)) μ := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hc : Continuous (fun w => ∫ r in s..t, Kx r z w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w r => Kx r z w)
      (hK.cont.comp (f := fun p : Phase × ℝ => (p.2, z, p.1)) (by fun_prop)) s t
  refine kp9_int_mul_left hc (C := CK * |t - s|) (fun w => ?_) φ
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r _ => by rw [Real.norm_eq_abs]; exact hCK r z w)

lemma kp9_int_X2 (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (z : Phase) (φ : Lp ℝ 2 μ) (s t : ℝ) :
    Integrable (fun w => (φ : Phase → ℝ) w * (∫ r in s..t, kp9I hK Tx s z r w)) μ := by
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM s t
  have hc : Continuous (fun w => ∫ r in s..t, kp9I hK Tx s z r w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w r => kp9I hK Tx s z r w)
      ((kp9I_cont hK hTc hM s z).comp (continuous_snd.prodMk continuous_fst)) s t
  refine kp9_int_mul_left hc (C := (Bk * |t - s|) * |t - s|) (fun w => ?_) φ
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun r hr => by
      rw [Real.norm_eq_abs]
      exact kp9I_bound hK hTc hM hBk0 hBk (uIoc_subset_uIcc hr) z w)

/-- **Step 1.** The kernel `kpC` represents `U(t,s) - 1`. -/
theorem kpC_represents (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r)) (t s : ℝ) :
    RepresentsIntegralOperator (kpC hK Tx t s) (pr_U Tx t s - 1) := by
  intro φ
  have hgc : Continuous (fun r => pr_U Tx r s φ) :=
    ((kp_pr_U_cont hTc hM).comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hA : ∀ᵐ z ∂μ, ((∫ r in s..t, Tx r (pr_U Tx r s φ) : Lp ℝ 2 μ) : Phase → ℝ) z
      = ∫ r in s..t, inner ℝ (kpSec hK r z) (pr_U Tx r s φ) :=
    kp9_pointwise_interval hK hTc hR hgc s t
  have hB : (pr_U Tx t s - 1) φ = -(∫ r in s..t, Tx r (pr_U Tx r s φ)) := by
    rw [kp9_sub_apply, kp9_one_apply, kp9_integral_eq hTc hM t s φ]
    abel
  have hC : ∀ᵐ z ∂μ, (((pr_U Tx t s - 1) φ : Lp ℝ 2 μ) : Phase → ℝ) z
      = -(∫ r in s..t, inner ℝ (kpSec hK r z) (pr_U Tx r s φ)) := by
    filter_upwards [Lp.coeFn_neg (∫ r in s..t, Tx r (pr_U Tx r s φ)), hA] with z h1 h2
    rw [hB, h1, Pi.neg_apply, h2]
  filter_upwards [hC] with z hz
  rw [hz]
  have hsec : ∀ r ∈ uIcc s t, inner ℝ (kpSec hK r z) (pr_U Tx r s φ)
      = inner ℝ (kpSec hK r z) φ - ∫ w, (φ : Phase → ℝ) w * kp9I hK Tx s z r w ∂μ := by
    intro r hr
    rw [kp9_sec_pair hK hTc hM hR r s z φ, kp9_B_eq hK hTc hM φ z hr, kp_inner_sec hK r z φ]
  have hAint : IntervalIntegrable (fun r => inner ℝ (kpSec hK r z) φ) volume s t :=
    (((kp_sec_cont hK).comp (continuous_id.prodMk continuous_const)).inner
      continuous_const).intervalIntegrable s t
  rw [intervalIntegral.integral_congr hsec,
    intervalIntegral.integral_sub hAint (kp9_G_int hK hTc hM s t z φ), kp9_A_eq hK z φ s t,
    kp9_G_eq hK hTc hM s t z φ]
  have hpt : ∀ y, kpC hK Tx t s z y * (φ : Phase → ℝ) y
      = -((φ : Phase → ℝ) y * (∫ r in s..t, Kx r z y))
        + (φ : Phase → ℝ) y * (∫ r in s..t, kp9I hK Tx s z r y) := by
    intro y
    simp only [kpC, kp9I]
    ring
  have hI1 : Integrable (fun w => -((φ : Phase → ℝ) w * ∫ r in s..t, Kx r z w)) μ :=
    (kp9_int_X1 hK z φ s t).neg
  rw [MeasureTheory.integral_congr_ae (ae_of_all _ hpt),
    MeasureTheory.integral_add hI1 (kp9_int_X2 hK hTc hM z φ s t),
    MeasureTheory.integral_neg]
  ring


/-! ==== KernelP10.lean ==== -/



end RieszChaos.ProofsB.M6
