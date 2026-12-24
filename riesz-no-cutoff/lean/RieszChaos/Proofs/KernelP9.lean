module

public import RieszChaos.Proofs.KernelP8

/-!
# The kernel of `U(t,s) - 1` (step 1): `kpC_represents`

Fubini lemmas on oriented intervals, the pairing identities for the Lp-valued
integral, and the representation of `pr_U - 1` by `kpC`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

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
lemma kp9_inner_cont {Kx : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ Kx)
    {g : ℝ → Lp ℝ 2 μ} (hg : Continuous g) :
    Continuous (fun p : ℝ × Phase => inner ℝ (kpSec hK p.1 p.2) (g p.1)) :=
  (kp_sec_cont hK).inner (hg.comp continuous_fst)

/-- The Lp-valued interval integral of a continuous family, paired with a kernel. -/
lemma kp9_pointwise_interval {Kx : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ Kx)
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
lemma kp9_sec_pair (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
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

lemma kp9_kpB_bound (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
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

end RieszChaos.Proofs
