module

public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.ProofsB.KernelBridge
public import RieszChaos.Setting.Empirical
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Large-position tail and polynomial-moment control at `PathLossProfile` level

This file records the large-scale (spatial/phase) tail bounds available from
the finite-order decay hypothesis `PathLossProfile.rapid_decay_two`, together
with product-law moment bounds and the one-site domination of the mixture
reference measure.  It is independent of the small-scale singularity analysis.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-! ## Decay in arbitrary polynomial order -/

/-- Multiplying any fixed power `⟨z⟩^k` by `f_t(z)` still decays at least as
`⟨z⟩^{-8}`, uniformly on the profile interval.  This is the useful form of
`PathLossProfile.rapid_decay_two` for moment integrals. -/
theorem pl_value_decay_mul {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 0 (by norm_num) (k + 8)
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le zero_lt_one hb1
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 8)]
  calc
    japaneseBracket z ^ k * ‖f t z‖ * japaneseBracket z ^ 8
        = (japaneseBracket z ^ k * japaneseBracket z ^ 8) * ‖f t z‖ := by ring
    _ = japaneseBracket z ^ (k + 8) * ‖f t z‖ := by rw [← pow_add]
    _ ≤ C := hk

/-- Pointwise polynomial decay of `f_t` in arbitrary order, with the exponent
written in real powers. -/
theorem pl_value_decay_any {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |f t z| ≤ C * japaneseBracket z ^ (-(m + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 0 (by norm_num) (m + 1)
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le zero_lt_one (pr_jb_one_le z)
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hkb : japaneseBracket z ^ (m + 1) * ‖f t z‖ ≤ C := hk
  rw [show (-(m + 1 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) by norm_num,
    pr_rpow_neg_nat hb (m + 1), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb (m + 1))]
  simpa [Real.norm_eq_abs, mul_comm] using hkb

/-! ## One-particle polynomial moments and tail probabilities -/

/-- Every polynomial moment of the one-particle law `f_t dz` is finite, with a
bound uniform over `t ∈ profileTimeInterval T`. -/
theorem pl_jb_pow_moment {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      (∫ z : Phase, (japaneseBracket z) ^ k ∂(vlasovMeasure f t)) ≤ C := by
  obtain ⟨Cd, hCd0, hCd⟩ := pl_value_decay_mul h k
  have hI8 : Integrable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ))) :=
    pr_jb_rpow_integrable (r := 8) (by norm_num)
  let J : ℝ := ∫ z : Phase, japaneseBracket z ^ (-(8 : ℝ))
  have hJ0 : 0 ≤ J := by
    refine integral_nonneg fun z => ?_
    exact Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (pr_jb_one_le z)).le _
  refine ⟨Cd * J, mul_nonneg hCd0 hJ0, fun t ht => ?_⟩
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  have hfcont : Continuous (f t) := (h.contDiff_two t ht).continuous
  have hbound_int : Integrable (fun z : Phase => Cd * japaneseBracket z ^ (-(8 : ℝ))) :=
    hI8.const_mul Cd
  have hfg_int : Integrable (fun z : Phase => f t z * (japaneseBracket z) ^ k) := by
    refine hbound_int.mono' ((hfcont.measurable.mul hcont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have hfnn : 0 ≤ f t z := (h.positive t ht z).le
    have hgnn : 0 ≤ (japaneseBracket z) ^ k := pow_nonneg (by
      have := pr_jb_one_le z; linarith) k
    rw [Real.norm_of_nonneg (mul_nonneg hfnn hgnn)]
    have hd := hCd t ht z
    have hfnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hfnn
    rw [hfnorm] at hd
    calc f t z * japaneseBracket z ^ k
        = japaneseBracket z ^ k * f t z := by ring
      _ ≤ Cd * japaneseBracket z ^ (-(8 : ℝ)) := hd
  have h_eq : (∫ z : Phase, (japaneseBracket z) ^ k ∂(vlasovMeasure f t)) =
      ∫ z : Phase, f t z * (japaneseBracket z) ^ k := by
    simpa [smul_eq_mul] using
      (pl_vlasov_integral h ht (fun z : Phase => (japaneseBracket z) ^ k))
  rw [h_eq]
  calc
    (∫ z : Phase, f t z * japaneseBracket z ^ k)
        ≤ ∫ z : Phase, Cd * japaneseBracket z ^ (-(8 : ℝ)) := by
          refine integral_mono hfg_int hbound_int fun z => ?_
          have hfnn : 0 ≤ f t z := (h.positive t ht z).le
          have hgnn : 0 ≤ (japaneseBracket z) ^ k := pow_nonneg (by
            have := pr_jb_one_le z; linarith) k
          have hd := hCd t ht z
          have hfnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hfnn
          rw [hfnorm] at hd
          calc f t z * japaneseBracket z ^ k
              = japaneseBracket z ^ k * f t z := by ring
            _ ≤ Cd * japaneseBracket z ^ (-(8 : ℝ)) := hd
    _ = Cd * J := by rw [integral_const_mul]

/-- Integrability of every polynomial in the Japanese bracket under the
one-particle law. -/
theorem pl_jb_pow_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (k : ℕ) :
    Integrable (fun z : Phase => (japaneseBracket z) ^ k) (vlasovMeasure f t) := by
  obtain ⟨Cd, hCd0, hCd⟩ := pl_value_decay_mul h k
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  have hfg_int : Integrable (fun z : Phase => f t z * (japaneseBracket z) ^ k) := by
    refine ((pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul Cd).mono'
      (((h.contDiff_two t ht).continuous.measurable.mul hcont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have hfnn : 0 ≤ f t z := (h.positive t ht z).le
    have hgnn : 0 ≤ (japaneseBracket z) ^ k := pow_nonneg (by
      have := pr_jb_one_le z; linarith) k
    rw [Real.norm_of_nonneg (mul_nonneg hfnn hgnn)]
    have hd := hCd t ht z
    have hfnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hfnn
    rw [hfnorm] at hd
    calc f t z * japaneseBracket z ^ k
        = japaneseBracket z ^ k * f t z := by ring
      _ ≤ Cd * japaneseBracket z ^ (-(8 : ℝ)) := hd
  exact (pl_vlasov_integrable h ht (fun z : Phase => (japaneseBracket z) ^ k)).mpr (by
    simpa [smul_eq_mul] using hfg_int)

/-- Polynomial tail estimate for one-particle marginals, uniform in time. -/
theorem pl_jb_tail_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ R : ℝ, 0 < R →
      (vlasovMeasure f t) {z : Phase | R ≤ japaneseBracket z} ≤
        ENNReal.ofReal (C * R ^ (-(k : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := pl_jb_pow_moment h k
  refine ⟨C, hC0, fun t ht R hR => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f t) := by
    change IsProbabilityMeasure (oneParticleMeasure (f t))
    exact isProbabilityMeasure_oneParticleMeasure (h.classical.integrable t ht)
      (fun z => (h.positive t ht z).le) (pathLoss_integral_one_proof h ht)
  let g : Phase → ℝ := fun z => japaneseBracket z ^ k
  have hg_nonneg : ∀ z : Phase, 0 ≤ g z := fun z => pow_nonneg (by
    have := pr_jb_one_le z; linarith) k
  have hg_int : Integrable g (vlasovMeasure f t) := pl_jb_pow_integrable h ht k
  have hmarkov : ∀ ε : ℝ, ε * (vlasovMeasure f t).real {z : Phase | ε ≤ g z} ≤
      ∫ z : Phase, g z ∂(vlasovMeasure f t) := fun ε =>
    mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg_nonneg) hg_int ε
  have hset : {z : Phase | R ≤ japaneseBracket z} ⊆
      {z : Phase | R ^ k ≤ g z} := by
    intro z hz
    refine pow_le_pow_left₀ hR.le hz k
  have hRk_pos : 0 < R ^ k := pow_pos hR k
  have hμle : (vlasovMeasure f t) {z : Phase | R ≤ japaneseBracket z} ≤
      (vlasovMeasure f t) {z : Phase | R ^ k ≤ g z} := measure_mono hset
  have hreal : (vlasovMeasure f t).real {z : Phase | R ^ k ≤ g z} ≤ C * R ^ (-(k : ℝ)) := by
    have hm := hmarkov (R ^ k)
    have hpow_eq : (R ^ k)⁻¹ = R ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg hR.le, Real.rpow_natCast]
    calc (vlasovMeasure f t).real {z : Phase | R ^ k ≤ g z}
        = (R ^ k)⁻¹ * ((R ^ k) * (vlasovMeasure f t).real {z : Phase | R ^ k ≤ g z}) := by
          field_simp [hRk_pos.ne']
      _ ≤ (R ^ k)⁻¹ * ∫ z : Phase, g z ∂(vlasovMeasure f t) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hRk_pos.le)
      _ ≤ (R ^ k)⁻¹ * C := mul_le_mul_of_nonneg_left (hC t ht) (inv_nonneg.mpr hRk_pos.le)
      _ = C * R ^ (-(k : ℝ)) := by rw [hpow_eq]; ring
  haveI : IsFiniteMeasure (vlasovMeasure f t) := by infer_instance
  have hfin : (vlasovMeasure f t) {z : Phase | R ≤ japaneseBracket z} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← MeasureTheory.ofReal_measureReal (μ := vlasovMeasure f t) hfin]
  exact ENNReal.ofReal_le_ofReal ((measureReal_mono hset).trans hreal)

/-! ## Product-law polynomial moments -/

/-- The one-particle Vlasov measure is a probability measure at the
`PathLossProfile` level. -/
theorem pl_isProbabilityMeasure_vlasov {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f t) := by
  change IsProbabilityMeasure (oneParticleMeasure (f t))
  exact isProbabilityMeasure_oneParticleMeasure (h.classical.integrable t ht)
    (fun z => (h.positive t ht z).le) (pathLoss_integral_one_proof h ht)

/-- Marginal integration formula for a one-coordinate observable under the
product law. -/
theorem productLaw_integral_jb_pow_eval {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (N : ℕ) (i : Fin N) (k : ℕ) :
    (∫ Z : Config N, (japaneseBracket (Z i)) ^ k ∂(productLaw f t N)) =
      ∫ z : Phase, (japaneseBracket z) ^ k ∂(vlasovMeasure f t) := by
  have hprob : IsProbabilityMeasure (productLaw f t N) := by
    have hp := pl_isProbabilityMeasure_vlasov h ht
    haveI := hp
    exact isProbabilityMeasure_productLaw hp
  haveI := pl_isProbabilityMeasure_vlasov h ht
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  change (∫ Z : Config N, (japaneseBracket (Z i)) ^ k
      ∂(Measure.pi (fun _ : Fin N => vlasovMeasure f t))) = _
  exact integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure f t)
    (i := i) (f := fun z : Phase => (japaneseBracket z) ^ k)
    hcont.aestronglyMeasurable

/-- Integrability of one-coordinate polynomial observables under the product
law. -/
theorem productLaw_integrable_jb_pow_eval {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (N : ℕ) (i : Fin N) (k : ℕ) :
    Integrable (fun Z : Config N => (japaneseBracket (Z i)) ^ k) (productLaw f t N) := by
  haveI := pl_isProbabilityMeasure_vlasov h ht
  haveI : IsProbabilityMeasure (productLaw f t N) :=
    isProbabilityMeasure_productLaw (pl_isProbabilityMeasure_vlasov h ht)
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  change Integrable (fun Z : Config N => (japaneseBracket (Z i)) ^ k)
    (Measure.pi (fun _ : Fin N => vlasovMeasure f t))
  exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure f t)
    (f := fun z : Phase => (japaneseBracket z) ^ k)
    (pl_jb_pow_integrable h ht k)

/-- Polynomial moment bound for sums of Japanese brackets under the product
law, with the expected `N^k` scaling. -/
theorem productLaw_jb_sum_moment {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ N : ℕ,
      (∫ Z : Config N,
        (∑ i : Fin N, japaneseBracket (Z i)) ^ k ∂(productLaw f t N)) ≤
        C * (N : ℝ) ^ k := by
  obtain ⟨M, hM0, hM⟩ := pl_jb_pow_moment h k
  refine ⟨max M 1, le_trans zero_le_one (le_max_right _ _), fun t ht N => ?_⟩
  have hprob := pl_isProbabilityMeasure_vlasov h ht
  haveI := hprob
  haveI : IsProbabilityMeasure (productLaw f t N) :=
    isProbabilityMeasure_productLaw hprob
  rcases k with _ | n
  · simp [max_le_iff, hM0]
  · let a : Fin N → Config N → ℝ := fun i Z => japaneseBracket (Z i)
    have ha_nonneg : ∀ i Z, 0 ≤ a i Z := fun i Z => by
      have := pr_jb_one_le (Z i); linarith
    have hpoint : ∀ Z : Config N,
        (∑ i : Fin N, japaneseBracket (Z i)) ^ (n + 1) ≤
          (N : ℝ) ^ n * ∑ i : Fin N, (japaneseBracket (Z i)) ^ (n + 1) := by
      intro Z
      simpa [a] using (pow_sum_le_card_mul_sum_pow (s := Finset.univ)
        (f := fun i : Fin N => japaneseBracket (Z i))
        (fun i _ => ha_nonneg i Z) n)
    have hsum_int : Integrable (fun Z : Config N =>
        ∑ i : Fin N, (japaneseBracket (Z i)) ^ (n + 1)) (productLaw f t N) := by
      exact integrable_finsetSum Finset.univ (fun i _ => productLaw_integrable_jb_pow_eval h ht N i (n + 1))
    have hlhs_int : Integrable (fun Z : Config N =>
        (∑ i : Fin N, japaneseBracket (Z i)) ^ (n + 1)) (productLaw f t N) := by
      have hc : Continuous fun Z : Config N =>
          (∑ i : Fin N, japaneseBracket (Z i)) ^ (n + 1) := by
        have hc1 : Continuous fun Z : Config N => ∑ i : Fin N, japaneseBracket (Z i) := by
          refine continuous_finsetSum _ fun i _ => ?_
          have hcjb : Continuous fun z : Phase => japaneseBracket z := by
            unfold japaneseBracket phaseNormSq; fun_prop
          exact hcjb.comp (continuous_apply i)
        exact hc1.pow (n + 1)
      refine Integrable.mono' (hsum_int.const_mul ((N : ℝ) ^ n)) hc.measurable.aestronglyMeasurable
        (Eventually.of_forall fun Z => ?_)
      have hnn : 0 ≤ (N : ℝ) ^ n * ∑ i : Fin N, (japaneseBracket (Z i)) ^ (n + 1) := by
        refine mul_nonneg (pow_nonneg (Nat.cast_nonneg N) n) ?_
        exact Finset.sum_nonneg fun i _ => pow_nonneg (by have := pr_jb_one_le (Z i); linarith) _
      rw [Real.norm_of_nonneg (by
        have h1 : 0 ≤ ∑ i : Fin N, japaneseBracket (Z i) :=
          Finset.sum_nonneg fun i _ => by have := pr_jb_one_le (Z i); linarith
        exact pow_nonneg h1 _)]
      exact hpoint Z
    calc
      (∫ Z : Config N, (∑ i : Fin N, japaneseBracket (Z i)) ^ (n + 1)
          ∂(productLaw f t N))
          ≤ ∫ Z : Config N, (N : ℝ) ^ n *
              ∑ i : Fin N, (japaneseBracket (Z i)) ^ (n + 1) ∂(productLaw f t N) :=
            integral_mono hlhs_int (hsum_int.const_mul _) hpoint
      _ = (N : ℝ) ^ n * ∫ Z : Config N,
              ∑ i : Fin N, (japaneseBracket (Z i)) ^ (n + 1) ∂(productLaw f t N) := by
            rw [integral_const_mul]
      _ = (N : ℝ) ^ n * ∑ i : Fin N,
              ∫ Z : Config N, (japaneseBracket (Z i)) ^ (n + 1) ∂(productLaw f t N) := by
            rw [integral_finsetSum _ (fun i _ => productLaw_integrable_jb_pow_eval h ht N i (n + 1))]
      _ = (N : ℝ) ^ n * ∑ _i : Fin N,
              ∫ z : Phase, (japaneseBracket z) ^ (n + 1) ∂(vlasovMeasure f t) := by
            congr 1
            exact Finset.sum_congr rfl fun i _ =>
              productLaw_integral_jb_pow_eval h ht N i (n + 1)
      _ = (N : ℝ) ^ n * ((N : ℝ) *
              ∫ z : Phase, (japaneseBracket z) ^ (n + 1) ∂(vlasovMeasure f t)) := by
            simp [Finset.sum_const]
      _ ≤ (N : ℝ) ^ n * ((N : ℝ) * M) := by
            gcongr
            exact hM t ht
      _ = M * (N : ℝ) ^ (n + 1) := by ring
      _ ≤ max M 1 * (N : ℝ) ^ (n + 1) := by
            gcongr; exact le_max_left _ _

/-- Exact marginal measure of a one-coordinate event under the product law. -/
theorem productLaw_coord_measure {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (N : ℕ) (i : Fin N) {s : Set Phase} (hs : MeasurableSet s) :
    (productLaw f t N) {Z : Config N | Z i ∈ s} = (vlasovMeasure f t) s := by
  have hprob := pl_isProbabilityMeasure_vlasov h ht
  haveI := hprob
  haveI : IsProbabilityMeasure (productLaw f t N) := isProbabilityMeasure_productLaw hprob
  have hmeas : Measurable (fun Z : Config N => Z i) := measurable_pi_apply i
  have hmap : Measure.map (fun Z : Config N => Z i) (productLaw f t N) =
      vlasovMeasure f t := by
    change Measure.map (Function.eval i) (Measure.pi fun _ : Fin N => vlasovMeasure f t) =
      vlasovMeasure f t
    exact (measurePreserving_eval (fun _ : Fin N => vlasovMeasure f t) i).map_eq
  rw [← hmap, Measure.map_apply hmeas hs]
  rfl

/-- Uniform-in-`N` polynomial confinement estimate: outside a large Japanese
bracket ball, the probability that some coordinate escapes decays like
`N R^{-k}` for every `k`. -/
theorem productLaw_max_jb_tail {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ N : ℕ, ∀ R : ℝ, 0 < R →
      (productLaw f t N) {Z : Config N | ∃ i : Fin N, R ≤ japaneseBracket (Z i)} ≤
        ENNReal.ofReal ((N : ℝ) * (C * R ^ (-(k : ℝ)))) := by
  obtain ⟨C, hC0, hC⟩ := pl_jb_tail_bound h k
  refine ⟨C, hC0, fun t ht N R hR => ?_⟩
  have hmeasjb : Measurable fun z : Phase => japaneseBracket z := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.measurable
  have hset_meas : ∀ i : Fin N, MeasurableSet {Z : Config N | R ≤ japaneseBracket (Z i)} := by
    intro i
    exact measurableSet_le measurable_const (hmeasjb.comp (measurable_pi_apply i))
  have hsub : {Z : Config N | ∃ i : Fin N, R ≤ japaneseBracket (Z i)} =
      ⋃ i : Fin N, {Z : Config N | R ≤ japaneseBracket (Z i)} := by
    ext Z; simp
  rw [hsub]
  calc
    (productLaw f t N) (⋃ i : Fin N, {Z : Config N | R ≤ japaneseBracket (Z i)})
        ≤ ∑ i : Fin N, (productLaw f t N) {Z : Config N | R ≤ japaneseBracket (Z i)} :=
          measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin N, (vlasovMeasure f t) {z : Phase | R ≤ japaneseBracket z} := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact productLaw_coord_measure h ht N i
            (measurableSet_le measurable_const hmeasjb)
    _ = (N : ENNReal) * (vlasovMeasure f t) {z : Phase | R ≤ japaneseBracket z} := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ENNReal) * ENNReal.ofReal (C * R ^ (-(k : ℝ))) := by
          exact mul_le_mul_of_nonneg_left (hC t ht R hR) (by positivity)
    _ = ENNReal.ofReal ((N : ℝ) * (C * R ^ (-(k : ℝ)))) := by
          rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]

/-- Integrability of a polynomial in the sum of Japanese brackets under the
product law. -/
theorem productLaw_integrable_jb_sum_pow {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (N : ℕ) (k : ℕ) :
    Integrable (fun Z : Config N =>
      (∑ i : Fin N, japaneseBracket (Z i)) ^ k) (productLaw f t N) := by
  have hprob := pl_isProbabilityMeasure_vlasov h ht
  haveI := hprob
  haveI : IsProbabilityMeasure (productLaw f t N) := isProbabilityMeasure_productLaw hprob
  let S : Config N → ℝ := fun Z => ∑ i : Fin N, japaneseBracket (Z i)
  have hS_cont : Continuous S := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    have hcjb : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hcjb.comp (continuous_apply i)
  rcases k with _ | n
  · simpa [S] using (integrable_const (1 : ℝ) : Integrable (fun _ : Config N => (1 : ℝ)) (productLaw f t N))
  · have hsum_int : Integrable (fun Z : Config N =>
        ∑ i : Fin N, (japaneseBracket (Z i)) ^ (n + 1)) (productLaw f t N) :=
      integrable_finsetSum Finset.univ fun i _ =>
        productLaw_integrable_jb_pow_eval h ht N i (n + 1)
    refine (hsum_int.const_mul ((N : ℝ) ^ n)).mono'
      ((hS_cont.pow (n + 1)).measurable.aestronglyMeasurable)
      (Eventually.of_forall fun Z => ?_)
    have hnn : 0 ≤ S Z := Finset.sum_nonneg fun i _ => by
      have := pr_jb_one_le (Z i); linarith
    rw [Real.norm_of_nonneg (pow_nonneg hnn _)]
    have hpw := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun i : Fin N => japaneseBracket (Z i))
      (fun i _ => by have := pr_jb_one_le (Z i); linarith) n
    simpa [S] using hpw

/-- Any measurable configuration observable with at-most-polynomial growth in
the sum of Japanese brackets is integrable under every product law of the
profile. -/
theorem productLaw_integrable_of_poly_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (N : ℕ) {g : Config N → ℝ} (hg : Measurable g) {C : ℝ} (hC0 : 0 ≤ C) (k : ℕ)
    (hbound : ∀ Z : Config N, ‖g Z‖ ≤ C * (1 + (∑ i : Fin N, japaneseBracket (Z i)) ^ k)) :
    Integrable g (productLaw f t N) := by
  have hprob := pl_isProbabilityMeasure_vlasov h ht
  haveI := hprob
  haveI : IsProbabilityMeasure (productLaw f t N) := isProbabilityMeasure_productLaw hprob
  have h1 : Integrable (fun _ : Config N => (1 : ℝ)) (productLaw f t N) := integrable_const 1
  have hpow := productLaw_integrable_jb_sum_pow h ht N k
  have hdom : Integrable (fun Z : Config N =>
      C * (1 + (∑ i : Fin N, japaneseBracket (Z i)) ^ k)) (productLaw f t N) := by
    exact (h1.add hpow).const_mul C
  refine hdom.mono' hg.aestronglyMeasurable (Eventually.of_forall fun Z => ?_)
  have hinner : 0 ≤ 1 + (∑ i : Fin N, japaneseBracket (Z i)) ^ k := by
    have hnn : 0 ≤ ∑ i : Fin N, japaneseBracket (Z i) :=
      Finset.sum_nonneg fun i _ => by have := pr_jb_one_le (Z i); linarith
    positivity
  exact hbound Z

/-! ## Nullity of the collision set under product laws -/

/-- The collision set is measurable. -/
theorem m16T2_pl_measurableSet_collisionSet (N : ℕ) : MeasurableSet (collisionSet N) := by
  have hpos : ∀ i : Fin N, Continuous (fun Z : Config N => position (Z i)) := by
    intro i
    exact (ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp (continuous_apply i)
  have hset : collisionSet N = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
      {Z : Config N | position (Z i) = position (Z j)} := by
    ext Z
    simp [collisionSet]
  rw [hset]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun _ => (isClosed_eq (hpos i) (hpos j)).measurableSet

/-- The collision set is null under any measurable product density measure. -/
theorem productMeasure_collisionSet_eq_zero {g : Phase → ℝ} (hg : Measurable g) (N : ℕ) :
    productMeasure (oneParticleMeasure g) N (collisionSet N) = 0 := by
  rw [productMeasure_eq_withDensity hg,
    withDensity_apply _ (m16T2_pl_measurableSet_collisionSet N)]
  rw [Measure.restrict_zero_set (volume_collisionSet_eq_zero N), lintegral_zero_measure]

/-- The collision set is null under the time-`t` product law of a
`PathLossProfile`. -/
theorem d13_productLaw_collisionSet_eq_zero {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (N : ℕ) :
    productLaw f t N (collisionSet N) = 0 := by
  unfold productLaw
  exact productMeasure_collisionSet_eq_zero
    ((h.contDiff_two t ht).continuous.measurable) N

/-- Uniform-in-`N` confinement at radius `N`: the probability that any
particle has `⟨z⟩ ≥ N` is `O(1/N)`. -/
theorem productLaw_confinement {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ N : ℕ, 1 ≤ N →
      (productLaw f t N) {Z : Config N | ∃ i : Fin N, (N : ℝ) ≤ japaneseBracket (Z i)} ≤
        ENNReal.ofReal (C / (N : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := productLaw_max_jb_tail h 2
  refine ⟨C, hC0, fun t ht N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h := hC t ht N (N : ℝ) hNpos
  have heq : (N : ℝ) * (C * (N : ℝ) ^ (-(2 : ℝ))) = C / (N : ℝ) := by
    have hpow : (N : ℝ) ^ (-(2 : ℝ)) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hNpos 2]
    rw [hpow]
    field_simp [hNpos.ne']

  calc
    (productLaw f t N) {Z : Config N | ∃ i : Fin N, (N : ℝ) ≤ japaneseBracket (Z i)}
        ≤ ENNReal.ofReal ((N : ℝ) * (C * (N : ℝ) ^ (-(2 : ℝ)))) := h
    _ = ENNReal.ofReal (C / (N : ℝ)) := by rw [heq]

/-! ## Position marginal of a density measure and spatial truncation -/

/-- For a measurable phase density `q`, integrating a function of the position
coordinate against `oneParticleMeasure q` is the same as integrating it
against the velocity-integrated spatial marginal. -/
theorem lintegral_position_oneParticleMeasure {q : Phase → ℝ} (hq : Measurable q)
    {G : Pos → ENNReal} (hG : Measurable G) :
    (∫⁻ z : Phase, G (position z) ∂(oneParticleMeasure q)) =
      ∫⁻ x : Pos, G x * (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) := by
  have hq' : Measurable fun z : Phase => ENNReal.ofReal (q z) :=
    ENNReal.measurable_ofReal.comp hq
  have hGpos : Measurable fun z : Phase => G (position z) := hG.comp measurable_fst
  unfold oneParticleMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hq' hGpos]
  rw [Measure.volume_eq_prod]
  change (∫⁻ z : Phase, ENNReal.ofReal (q z) * G (position z) ∂(volume.prod volume)) = _
  rw [lintegral_prod (fun z : Phase => ENNReal.ofReal (q z) * G (position z))
    (hq'.mul hGpos).aemeasurable]
  congr 1
  funext x
  have hqslice : Measurable fun v : Pos => ENNReal.ofReal (q (x, v)) :=
    hq'.comp (measurable_const.prodMk measurable_id)
  have heq : (fun v : Pos => ENNReal.ofReal (q (x, v)) * G (position (x, v))) =
      fun v : Pos => ENNReal.ofReal (q (x, v)) * G x := by
    rfl
  rw [heq, lintegral_mul_const _ hqslice, mul_comm]

/-- The same marginal identity for `vlasovMeasure f t`, with the Bochner
spatial density `spatialDensity f t`. -/
theorem lintegral_position_vlasovMeasure {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {G : Pos → ENNReal} (hG : Measurable G) :
    (∫⁻ z : Phase, G (position z) ∂(vlasovMeasure f t)) =
      ∫⁻ x : Pos, G x * ENNReal.ofReal (spatialDensity f t x) := by
  have hq := (h.contDiff_two t ht).continuous.measurable
  change (∫⁻ z : Phase, G (position z) ∂(oneParticleMeasure (f t))) = _
  rw [lintegral_position_oneParticleMeasure hq hG]
  congr 1
  funext x
  have hint : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
    h.classical.spatialDensity_integrable t ht x
  have hnn : 0 ≤ᵐ[(volume : Measure Pos)] (fun v : Pos => f t (x, v)) :=
    Eventually.of_forall fun v => (h.positive t ht (x, v)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rfl

/-- Integrability on the unit ball of the `p`-th power of the Riesz kernel
`‖x‖^{-2}` for `p < 3/2` (the local singularity is integrable exactly below
the critical exponent `3/2`). -/
lemma integrableOn_riesz_component_ball {p : ℝ} (hp : p < (3 : ℝ) / 2) :
    IntegrableOn (fun x : Pos => (‖x‖ ^ (-(2 : ℝ))) ^ p) (Metric.ball (0 : Pos) 1) volume := by
  let f : ℝ → ℝ := fun y =>
    Set.indicator (Set.Iio (1 : ℝ)) (fun y => (y ^ (-(2 : ℝ))) ^ p) y
  have hiff := MeasureTheory.integrable_fun_norm_addHaar (E := Pos) (F := ℝ)
    (μ := (volume : Measure Pos)) (f := f)
  have hfin : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hEq : (Metric.ball (0 : Pos) 1).indicator
        (fun x : Pos => (‖x‖ ^ (-(2 : ℝ))) ^ p) = fun x : Pos => f ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ < 1
    · have hxb : x ∈ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
    · have hxb : x ∉ Metric.ball (0 : Pos) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
  rw [← integrable_indicator_iff measurableSet_ball, hEq, hiff]
  have hR : (fun y : ℝ => y ^ (Module.finrank ℝ Pos - 1) • f y)
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        Set.indicator (Set.Iio (1 : ℝ)) (fun y : ℝ => y ^ (2 - 2 * p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := hy
    rw [hfin]
    by_cases hylt : y < 1
    · simp only [f, Set.indicator_of_mem (show y ∈ Set.Iio (1 : ℝ) from hylt),
        smul_eq_mul]
      rw [show (3 - 1 : ℕ) = 2 by norm_num]
      rw [← Real.rpow_mul hypos.le (-(2 : ℝ)) p]
      rw [← Real.rpow_two, ← Real.rpow_add hypos]
      congr 1
      ring
    · have hnot : y ∉ Set.Iio (1 : ℝ) := hylt
      simp [f, hnot]
  rw [integrableOn_congr_fun_ae hR]
  rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet]
  have hinter : Set.Iio (1 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext y; constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  rw [hinter]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2 (by linarith)

/-- The norm of the Coulomb kernel `K(x)=|x|^{-2}x/|x|` is `|x|^{-2}` (with
the total convention at the origin). -/
lemma d13_norm_rieszKernel_two (x : Pos) : ‖rieszKernel 2 x‖ = ‖x‖ ^ (-(2 : ℝ)) := by
  by_cases hx : x = 0
  · subst hx
    simp [rieszKernel_zero]
  · exact norm_rieszKernel 2 hx

lemma norm_rpow_neg_two_pow {p : ℝ} (hp : 0 < p) (x : Pos) :
    (‖x‖ ^ (-(2 : ℝ))) ^ p = ‖x‖ ^ (-(2 * p)) := by
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    simp [Real.zero_rpow hp.ne', Real.zero_rpow (show -(2 * p) ≠ 0 by nlinarith)]
  · rw [← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring

lemma norm_rieszKernel_two_rpow {p : ℝ} (hp : 0 < p) (x : Pos) :
    ‖rieszKernel 2 x‖ ^ p = ‖x‖ ^ (-(2 * p)) := by
  rw [d13_norm_rieszKernel_two]
  exact norm_rpow_neg_two_pow hp x

/-- Weighted local `L^p` bound for the Riesz kernel: if a measurable phase
density `q` has spatial marginal `≤ M` and total mass `≤ 1`, then for every
centre `x0` and every `0 < p < 3/2`,
`∫ |K(x0 - x)|^p q(z) dz ≤ M * ∫_{|u|≤1}|u|^{-2p} du + 1`.
The unit ball supplies the local integrability (integrable exactly for
`p < 3/2`) and the complement uses `|x|^{-2p} ≤ 1`. -/
theorem lintegral_riesz_pow_oneParticleMeasure_le {q : Phase → ℝ} (hq : Measurable q)
    {p : ℝ} (hp0 : 0 < p) (hp32 : p < (3 : ℝ) / 2)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ 1)
    (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel 2 (x0 - position z)‖ ^ p)
          ∂(oneParticleMeasure q)) ≤ ENNReal.ofReal (M * C + 1) := by
  let rad : ℝ := ∫ u in Metric.ball (0 : Pos) 1, ‖u‖ ^ (-(2 * p))
  have hrad_int : IntegrableOn (fun u : Pos => ‖u‖ ^ (-(2 * p))) (Metric.ball (0 : Pos) 1) volume := by
    have hbase := integrableOn_riesz_component_ball (p := p) hp32
    refine hbase.congr_fun ?_ measurableSet_ball
    intro u _
    exact norm_rpow_neg_two_pow hp0 u
  have hrad0 : 0 ≤ rad := by
    refine integral_nonneg fun u => ?_
    exact Real.rpow_nonneg (norm_nonneg u) _
  let G : Pos → ENNReal := fun x => ENNReal.ofReal (‖rieszKernel 2 (x0 - x)‖ ^ p)
  have hG : Measurable G := by
    have hmeas : Measurable fun x : Pos => ‖x0 - x‖ ^ (-(2 * p)) :=
      ((continuous_const.sub continuous_id).norm.measurable).pow_const _
    refine ENNReal.measurable_ofReal.comp ?_
    convert hmeas using 1
    funext x
    exact norm_rieszKernel_two_rpow hp0 (x0 - x)
  have hG_eq_rpow : ∀ x : Pos, G x = ENNReal.ofReal (‖x0 - x‖ ^ (-(2 * p))) := by
    intro x; simp [G, norm_rieszKernel_two_rpow hp0]
  let rho : Pos → ENNReal := fun x => ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))
  have hmarg' : ∀ x, rho x ≤ ENNReal.ofReal M := hmarg
  have hsplit :
      (∫⁻ x : Pos, G x * rho x) =
        (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) +
        (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) := by
    rw [← lintegral_add_compl (fun x => G x * rho x) measurableSet_ball]
  rw [lintegral_position_oneParticleMeasure hq hG, hsplit]
  -- near ball bound
  have hnear : (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) ≤
      ENNReal.ofReal (M * rad) := by
    have h1 : (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) ≤
        ∫⁻ x : Pos in Metric.ball x0 1, G x * ENNReal.ofReal M := by
      refine lintegral_mono_ae ?_
      filter_upwards with x
      gcongr
      exact hmarg' x
    have h2 : (∫⁻ x : Pos in Metric.ball x0 1, G x * ENNReal.ofReal M) =
        (∫⁻ x : Pos in Metric.ball x0 1, G x) * ENNReal.ofReal M := by
      rw [lintegral_mul_const _ hG]
    have h3 : (∫⁻ x : Pos in Metric.ball x0 1, G x) = ENNReal.ofReal rad := by
      let B : Pos → ENNReal := fun u => ENNReal.ofReal (‖u‖ ^ (-(2 * p)))
      have hB : Measurable B := by
        exact ENNReal.measurable_ofReal.comp ((continuous_norm.measurable).pow_const _)
      have hG_shift : ∀ x : Pos, G x = B (x0 - x) := by
        intro x
        simp [G, B, hG_eq_rpow]
      have hind : (Metric.ball x0 1).indicator G =
          fun x : Pos => (Metric.ball (0 : Pos) 1).indicator B (x0 - x) := by
        funext x
        by_cases hx : x ∈ Metric.ball x0 1
        · have hux : x0 - x ∈ Metric.ball (0 : Pos) 1 := by
            have hx' : dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx'
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hux, hG_shift x]
        · have hux : x0 - x ∉ Metric.ball (0 : Pos) 1 := by
            have hx' : ¬ dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx'
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hux]
      have htrans : (∫⁻ x : Pos, (Metric.ball x0 1).indicator G x) =
          ∫⁻ x : Pos, (Metric.ball (0 : Pos) 1).indicator B x := by
        rw [hind]
        exact lintegral_sub_left_eq_self
          (fun u : Pos => (Metric.ball (0 : Pos) 1).indicator B u) x0
      have hballB : (∫⁻ u : Pos in Metric.ball (0 : Pos) 1, B u) = ENNReal.ofReal rad := by
        have hnn : 0 ≤ᵐ[(volume.restrict (Metric.ball (0 : Pos) 1))]
            (fun u : Pos => ‖u‖ ^ (-(2 * p))) :=
          Eventually.of_forall fun u => Real.rpow_nonneg (norm_nonneg u) _
        have h := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Metric.ball (0 : Pos) 1))
          hrad_int hnn
        simpa [B, rad] using h.symm
      calc
        (∫⁻ x : Pos in Metric.ball x0 1, G x)
            = ∫⁻ x : Pos, (Metric.ball x0 1).indicator G x := by
              rw [lintegral_indicator measurableSet_ball]
        _ = ∫⁻ x : Pos, (Metric.ball (0 : Pos) 1).indicator B x := htrans
        _ = ∫⁻ u : Pos in Metric.ball (0 : Pos) 1, B u := by
              rw [lintegral_indicator measurableSet_ball]
        _ = ENNReal.ofReal rad := hballB
    calc
      (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x)
          ≤ (∫⁻ x : Pos in Metric.ball x0 1, G x) * ENNReal.ofReal M := by
            rw [← h2]; exact h1
      _ = ENNReal.ofReal rad * ENNReal.ofReal M := by rw [h3]
      _ = ENNReal.ofReal (M * rad) := by
            rw [← ENNReal.ofReal_mul hrad0, mul_comm rad M]
  -- far complement bound
  have hfar : (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) ≤ 1 := by
    have h1 : (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) ≤
        ∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, rho x := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hdist : 1 ≤ ‖x0 - x‖ := by
        have hx' : ¬ dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
        have hge : 1 ≤ dist x x0 := le_of_not_gt hx'
        rwa [dist_eq_norm, norm_sub_rev] at hge
      have hKle : ‖rieszKernel 2 (x0 - x)‖ ≤ 1 := by
        rw [d13_norm_rieszKernel_two]
        exact Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
      have hGle : G x ≤ 1 := by
        refine ENNReal.ofReal_le_one.mpr ?_
        have hpow : ‖rieszKernel 2 (x0 - x)‖ ^ p ≤ 1 :=
          Real.rpow_le_one (norm_nonneg _) hKle hp0.le
        exact hpow
      calc G x * rho x ≤ 1 * rho x := by gcongr
        _ = rho x := one_mul _
    calc
      (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x)
          ≤ (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, rho x) := h1
      _ ≤ ∫⁻ x : Pos, rho x := by
            simpa using (lintegral_mono_set (μ := volume) (f := rho)
              (s := (Metric.ball x0 1)ᶜ) (t := Set.univ) (Set.subset_univ _))
      _ ≤ 1 := hmass
  refine ⟨rad, hrad0, ?_⟩
  calc
    (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) +
        (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x)
        ≤ ENNReal.ofReal (M * rad) + 1 := add_le_add hnear hfar
    _ = ENNReal.ofReal (M * rad + 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (mul_nonneg hM0 hrad0) zero_le_one]
    _ = ENNReal.ofReal (M * rad + 1) := rfl

/-- Uniform bound for the spatial marginal `∫ f_t(x,v) dv`, obtained from the
rapid decay in velocity only. -/
theorem pl_spatialDensity_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cρ := by
  obtain ⟨Cd, hCd0, hCd⟩ := pl_value_decay_mul h 0
  let Cv : ℝ := ∫ v : Pos, (1 + ‖v‖) ^ (-(8 : ℝ))
  have hfin : (Module.finrank ℝ Pos : ℝ) < 8 := by
    have hdim : Module.finrank ℝ Pos = 3 := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
      rw [finrank_euclideanSpace]
      simp
    rw [hdim]; norm_num
  have hIv : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(8 : ℝ))) (volume : Measure Pos) := by
    haveI : (volume : Measure Pos).IsAddHaarMeasure := by infer_instance
    exact integrable_one_add_norm (μ := (volume : Measure Pos)) hfin
  have hCv0 : 0 ≤ Cv := by
    refine integral_nonneg fun v => ?_
    exact Real.rpow_nonneg (by positivity) _
  refine ⟨Cd * 2 ^ 8 * Cv, mul_nonneg (mul_nonneg hCd0 (by positivity)) hCv0,
    fun t ht x => ?_⟩
  have hfcont : Continuous (f t) := (h.contDiff_two t ht).continuous
  have hnn : ∀ v : Pos, 0 ≤ f t (x, v) := fun v => (h.positive t ht (x, v)).le
  have h1 : 0 ≤ spatialDensity f t x := integral_nonneg hnn
  refine ⟨h1, ?_⟩
  have hint : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
    h.classical.spatialDensity_integrable t ht x
  have hbound : ∀ v : Pos, ‖f t (x, v)‖ ≤ Cd * 2 ^ 8 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
    intro v
    have hdv := hCd t ht (x, v)
    simp only [pow_zero, one_mul] at hdv
    have hvlb : (1 + ‖v‖) / 2 ≤ japaneseBracket (x, v) := by
      have h1 := pr_jb_ge (x, v)
      have hvn : ‖v‖ ≤ ‖(x, v)‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _
      linarith
    have hbpos : 0 < japaneseBracket (x, v) := lt_of_lt_of_le (by positivity) (pr_jb_ge (x, v))
    have hpos2 : 0 < (1 + ‖v‖) / 2 := by positivity
    have hpow : japaneseBracket (x, v) ^ (-(8 : ℝ)) ≤
        ((1 + ‖v‖) / 2) ^ (-(8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos2 hvlb (by norm_num)
    have hdiv : ((1 + ‖v‖) / 2) ^ (-(8 : ℝ)) =
        2 ^ 8 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)]
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [div_inv_eq_mul]
      ring
    calc
      ‖f t (x, v)‖ ≤ Cd * japaneseBracket (x, v) ^ (-(8 : ℝ)) := hdv
      _ ≤ Cd * ((1 + ‖v‖) / 2) ^ (-(8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hCd0
      _ = Cd * (2 ^ 8 * (1 + ‖v‖) ^ (-(8 : ℝ))) := by rw [hdiv]
      _ = Cd * 2 ^ 8 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by ring
  have hle : spatialDensity f t x ≤ ∫ v : Pos, Cd * 2 ^ 8 * (1 + ‖v‖) ^ (-(8 : ℝ)) := by
    have heq : spatialDensity f t x = ∫ v : Pos, f t (x, v) := rfl
    rw [heq]
    calc
      (∫ v : Pos, f t (x, v)) ≤ ∫ v : Pos, ‖f t (x, v)‖ :=
            integral_mono hint (hint.norm) (fun v => le_abs_self _)
      _ ≤ ∫ v : Pos, Cd * 2 ^ 8 * (1 + ‖v‖) ^ (-(8 : ℝ)) :=
            integral_mono hint.norm (hIv.const_mul _) hbound
  calc
    spatialDensity f t x ≤ ∫ v : Pos, Cd * 2 ^ 8 * (1 + ‖v‖) ^ (-(8 : ℝ)) := hle
    _ = Cd * 2 ^ 8 * Cv := by rw [integral_const_mul]

/-- Weighted local `L^p` moment bound for the Riesz kernel against
`vlasovMeasure f t`, uniform in `x0` and `t`, for `0 < p < 3/2`. -/
theorem lintegral_riesz_pow_vlasovMeasure_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {p : ℝ} (hp0 : 0 < p) (hp32 : p < (3 : ℝ) / 2) (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel 2 (x0 - position z)‖ ^ p)
          ∂(vlasovMeasure f t)) ≤ ENNReal.ofReal C := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := pl_spatialDensity_bound h
  have hq : Measurable (f t) := (h.contDiff_two t ht).continuous.measurable
  have hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (f t (x, v))) ≤ ENNReal.ofReal Cρ := by
    intro x
    have hint : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
      h.classical.spatialDensity_integrable t ht x
    have hnn : 0 ≤ᵐ[(volume : Measure Pos)] (fun v : Pos => f t (x, v)) :=
      Eventually.of_forall fun v => (h.positive t ht (x, v)).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_le_ofReal (hρ t ht x).2
  have hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v))) ≤ 1 := by
    have hmeas : Measurable fun z : Phase => ENNReal.ofReal (f t z) :=
      ENNReal.measurable_ofReal.comp hq
    have heq : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v))) =
        ∫⁻ z : Phase, ENNReal.ofReal (f t z) := by
      rw [← lintegral_prod (fun z : Phase => ENNReal.ofReal (f t z)) hmeas.aemeasurable]
      rw [← Measure.volume_eq_prod]
    rw [heq]
    have h1 : (∫⁻ z : Phase, ENNReal.ofReal (f t z)) = (vlasovMeasure f t) Set.univ := by
      unfold vlasovMeasure
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [h1]
    have huniv : (vlasovMeasure f t) Set.univ = 1 := (pl_isProbabilityMeasure_vlasov h ht).measure_univ
    exact le_of_eq huniv
  have hbound := lintegral_riesz_pow_oneParticleMeasure_le hq hp0 hp32 hCρ0 hmarg hmass x0
  obtain ⟨C, hC0, hC⟩ := hbound
  refine ⟨Cρ * C + 1, by nlinarith [mul_nonneg hCρ0 hC0], ?_⟩
  change (∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel 2 (x0 - position z)‖ ^ p)
      ∂(oneParticleMeasure (f t))) ≤ ENNReal.ofReal (Cρ * C + 1)
  exact hC

/-- The iterated velocity-then-position lintegral of a measurable density is
the total mass of its density measure. -/
theorem lintegral_spatialMarginal_eq_measure_univ {q : Phase → ℝ} (hq : Measurable q) :
    (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) =
      (oneParticleMeasure q) Set.univ := by
  have hmeas : Measurable fun z : Phase => ENNReal.ofReal (q z) :=
    ENNReal.measurable_ofReal.comp hq
  have heq : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) =
      ∫⁻ z : Phase, ENNReal.ofReal (q z) := by
    rw [← lintegral_prod (fun z : Phase => ENNReal.ofReal (q z)) hmeas.aemeasurable]
    rw [← Measure.volume_eq_prod]
  rw [heq]
  unfold oneParticleMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

/-- Weighted kernel moment bound for any probability density with spatial
marginal at most `M`, for `0 < p < 3/2`. -/
theorem lintegral_riesz_pow_of_marginal_le {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {p : ℝ} (hp0 : 0 < p) (hp32 : p < (3 : ℝ) / 2)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫⁻ z : Phase, ENNReal.ofReal (‖rieszKernel 2 (x0 - position z)‖ ^ p)
          ∂(oneParticleMeasure q)) ≤ ENNReal.ofReal C := by
  have hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ 1 := by
    rw [lintegral_spatialMarginal_eq_measure_univ hq]
    rw [IsProbabilityMeasure.measure_univ]
  obtain ⟨C, hC0, hC⟩ := lintegral_riesz_pow_oneParticleMeasure_le hq hp0 hp32 hM0 hmarg hmass x0
  refine ⟨M * C + 1, by nlinarith [mul_nonneg hM0 hC0], hC⟩

lemma pos_volume_ball_one :
    (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) = 4 * Real.pi / 3 := by
  unfold Measure.real
  rw [EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Exact logarithmic radial integral of `‖x‖^{-3}` on the annulus
`{ε ≤ ‖x‖ ≤ 1}` in `ℝ³`. -/
lemma radial_annulus_integral_inv_cube {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∫ x in {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ‖x‖ ^ (-(3 : ℝ))) =
      4 * Real.pi * Real.log (1 / ε) := by
  let f : ℝ → ℝ := fun y => Set.indicator (Set.Icc ε 1) (fun y => y ^ (-(3 : ℝ))) y
  have hrad := MeasureTheory.integral_fun_norm_addHaar (E := Pos) (F := ℝ)
    (μ := (volume : Measure Pos)) (f := f)
  have hmeas : MeasurableSet {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    have : {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} = (fun x : Pos => ‖x‖) ⁻¹' Set.Icc ε 1 := rfl
    rw [this]
    exact measurableSet_Icc.preimage continuous_norm.measurable
  have hL : (∫ x in {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ‖x‖ ^ (-(3 : ℝ))) =
      ∫ x : Pos, f ‖x‖ := by
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1
    · have hmem : ‖x‖ ∈ Set.Icc ε 1 := hx
      simp [f, hx, hmem]
    · have hnot : ‖x‖ ∉ Set.Icc ε 1 := hx
      simp [f, hx, hnot]
  rw [hL, hrad]
  have hfin : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hR : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos - 1) • f y) =
      ∫ y in Set.Ioo ε 1, y ^ (-1 : ℝ) := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos - 1) • f y) =
        ∫ y in Set.Ioi (0 : ℝ), Set.indicator (Set.Icc ε 1) (fun y => y ^ (-1 : ℝ)) y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hypos : 0 < y := hy
      rw [hfin]
      by_cases hyI : y ∈ Set.Icc ε 1
      · simp only [f, Set.indicator_of_mem hyI, smul_eq_mul]
        norm_num
        have hkey : y ^ (2 : ℕ) * (y ^ (3 : ℕ))⁻¹ = y ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast y 3, ← Real.rpow_neg hypos.le]
          rw [← Real.rpow_two, ← Real.rpow_add hypos]
          congr 1
          norm_num
        exact hkey
      · simp [f, hyI]
    rw [h1, setIntegral_indicator measurableSet_Icc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc ε 1 = Set.Icc ε 1 := by
      ext y
      constructor
      · intro h; exact h.2
      · intro h
        exact ⟨lt_of_lt_of_le hε0 h.1, h⟩
    rw [hsub, integral_Icc_eq_integral_Ioo]
  rw [hR]
  have hIoo : (∫ y in Set.Ioo ε 1, y ^ (-1 : ℝ)) = ∫ y in ε..1, y ^ (-1 : ℝ) := by
    rw [intervalIntegral.integral_of_le hε1.le]
    rw [integral_Ioc_eq_integral_Ioo]
  rw [hIoo]
  have hinv : (fun y : ℝ => y ^ (-1 : ℝ)) = fun y => y⁻¹ := by
    funext y; rw [Real.rpow_neg_one]
  rw [hinv, integral_inv_of_pos hε0 (by norm_num : (0 : ℝ) < 1)]
  have hvol := pos_volume_ball_one
  rw [hfin, hvol]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

lemma smoothCutoff_chi_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ χ r ∧ χ r ≤ 1 := by
  constructor
  · by_cases h2 : 2 ≤ r
    · rw [hχ.eq_zero r h2]
    · have hr2 : r ≤ 2 := le_of_not_ge h2
      have h := hχ.antitoneOn (show r ∈ Set.Ici 0 from hr)
        (show (2 : ℝ) ∈ Set.Ici 0 by norm_num) hr2
      simpa [hχ.eq_zero 2 (le_refl 2)] using h
  · have h := hχ.antitoneOn (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hr hr
    simpa [hχ.eq_one 0 le_rfl zero_le_one] using h

/-- The regularised kernel is pointwise bounded by the unregularised one. -/
lemma regularisedKernel_norm_le_riesz {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (x : Pos) :
    ‖regularisedKernel 2 χ R x‖ ≤ ‖rieszKernel 2 x‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [regularisedKernel_eq_zero_of_norm_le hχ hR hx]
    simpa using norm_nonneg (rieszKernel 2 x)
  · push Not at hx
    rw [regularisedKernel_of_pos hR x]
    have hr0 : 0 ≤ ‖x‖ / R := div_nonneg (norm_nonneg x) hR.le
    have hchi := smoothCutoff_chi_mem_Icc hχ hr0
    have hfac0 : 0 ≤ 1 - χ (‖x‖ / R) := by linarith [hchi.2]
    have hfac1 : 1 - χ (‖x‖ / R) ≤ 1 := by linarith [hchi.1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfac0]
    calc
      (1 - χ (‖x‖ / R)) * ‖rieszKernel 2 x‖ ≤ 1 * ‖rieszKernel 2 x‖ :=
        mul_le_mul_of_nonneg_right hfac1 (norm_nonneg _)
      _ = ‖rieszKernel 2 x‖ := one_mul _

lemma norm_rieszKernel_two_p32 (x : Pos) :
    ‖rieszKernel 2 x‖ ^ ((3 : ℝ) / 2) = ‖x‖ ^ (-(3 : ℝ)) := by
  rw [d13_norm_rieszKernel_two]
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0),
      Real.zero_rpow (by norm_num : (-(3 : ℝ)) ≠ 0)]
  · rw [← Real.rpow_mul (norm_nonneg x)]
    congr 1
    norm_num

lemma integrableOn_annulus_inv_cube {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IntegrableOn (fun x : Pos => ‖x‖ ^ (-(3 : ℝ)))
      {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} volume := by
  have hclosed : IsClosed {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    have : {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} = (fun x : Pos => ‖x‖) ⁻¹' Set.Icc ε 1 := rfl
    rw [this]
    exact isClosed_Icc.preimage continuous_norm
  have hsub : {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} ⊆ Metric.closedBall (0 : Pos) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.2
  have hcomp : IsCompact {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
    (isCompact_closedBall (0 : Pos) 1).of_isClosed_subset hclosed hsub
  refine ContinuousOn.integrableOn_compact hcomp ?_
  exact continuous_norm.continuousOn.rpow_const
    (fun x hx => Or.inl (ne_of_gt (lt_of_lt_of_le hε0 hx.1)))

lemma lintegral_annulus_inv_cube {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∫⁻ x : Pos in {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ENNReal.ofReal (‖x‖ ^ (-(3 : ℝ)))) =
      ENNReal.ofReal (4 * Real.pi * Real.log (1 / ε)) := by
  have hint := integrableOn_annulus_inv_cube hε0 hε1
  have hnn : 0 ≤ᵐ[(volume.restrict {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1})]
      (fun x : Pos => ‖x‖ ^ (-(3 : ℝ))) :=
    Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg x) _
  have h := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict {x : Pos | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1})
    hint hnn
  rw [radial_annulus_integral_inv_cube hε0 hε1] at h
  exact h.symm

/-- Critical local `L^{3/2}` moment of the regularised kernel on the unit ball:
it is at most `4π log(1/R)` times `(3/2)`-power, because `K^R` vanishes on
`|x| ≤ R` and `|K^R| ≤ |K|`. -/
lemma lintegral_regularisedKernel_p32_ball_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    (∫⁻ x : Pos in Metric.ball (0 : Pos) 1,
        ENNReal.ofReal (‖regularisedKernel 2 χ R x‖ ^ ((3 : ℝ) / 2))) ≤
      ENNReal.ofReal (4 * Real.pi * Real.log (1 / R)) := by
  let A : Set Pos := {x : Pos | R ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAmeas : MeasurableSet A := by
    have : A = (fun x : Pos => ‖x‖) ⁻¹' Set.Icc R 1 := rfl
    rw [this]
    exact measurableSet_Icc.preimage continuous_norm.measurable
  let F : Pos → ENNReal := fun x => ENNReal.ofReal (‖regularisedKernel 2 χ R x‖ ^ ((3 : ℝ) / 2))
  let G : Pos → ENNReal := fun x => ENNReal.ofReal (‖x‖ ^ (-(3 : ℝ)))
  have hpoint : ∀ x : Pos, (Metric.ball (0 : Pos) 1).indicator F x ≤ A.indicator G x := by
    intro x
    by_cases hxball : x ∈ Metric.ball (0 : Pos) 1
    · rw [Set.indicator_of_mem hxball]
      by_cases hxA : x ∈ A
      · rw [Set.indicator_of_mem hxA]
        have hKle := regularisedKernel_norm_le_riesz hχ hR x
        have hpowle : ‖regularisedKernel 2 χ R x‖ ^ ((3 : ℝ) / 2) ≤
            ‖rieszKernel 2 x‖ ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (norm_nonneg _) hKle (by norm_num)
        rw [norm_rieszKernel_two_p32 x] at hpowle
        exact ENNReal.ofReal_le_ofReal hpowle
      · have hxleR : ‖x‖ < R := by
          by_contra hle
          have hRle : R ≤ ‖x‖ := le_of_not_gt hle
          have hxle1 : ‖x‖ ≤ 1 := by
            have hx' := hxball
            rw [Metric.mem_ball, dist_zero_right] at hx'
            exact le_of_lt hx'
          exact hxA ⟨hRle, hxle1⟩
        rw [Set.indicator_of_notMem hxA]
        have hzero : regularisedKernel 2 χ R x = 0 :=
          regularisedKernel_eq_zero_of_norm_le hχ hR hxleR.le
        simp [F, hzero]
    · rw [Set.indicator_of_notMem hxball]
      positivity
  have hmono : (∫⁻ x : Pos, (Metric.ball (0 : Pos) 1).indicator F x) ≤
      ∫⁻ x : Pos, A.indicator G x := lintegral_mono hpoint
  rw [lintegral_indicator measurableSet_ball, lintegral_indicator hAmeas] at hmono
  calc
    (∫⁻ x : Pos in Metric.ball (0 : Pos) 1, ENNReal.ofReal (‖regularisedKernel 2 χ R x‖ ^ ((3 : ℝ) / 2)))
        ≤ ∫⁻ x : Pos in A, G x := by simpa [F, G] using hmono
    _ = ENNReal.ofReal (4 * Real.pi * Real.log (1 / R)) :=
          lintegral_annulus_inv_cube hR hR1

/-- Weighted critical `L^{3/2}` bound for the regularised Riesz kernel: if a
measurable phase density `q` has spatial marginal `≤ M` and total mass `≤ 1`,
and `0 < R ≤ 1/2`, then for every centre `x0`,
`∫ |K^R(x0 - x)|^{3/2} q(z) dz ≤ M * 4π log(1/R) + 1`.
The far part `|x0-x| ≥ 1` uses `|K^R| ≤ |x|^{-2} ≤ 1` (and `K^R=K` when
`2R ≤ 1`); the near part uses `|K^R| ≤ |K|` and the annular integral
`∫_{R≤|u|≤1}|u|^{-3} = 4π log(1/R)`. -/
theorem lintegral_regKernel_p32_oneParticleMeasure_le {q : Phase → ℝ} (hq : Measurable q)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (hR2 : 2 * R ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ 1)
    (x0 : Pos) :
    (∫⁻ z : Phase, ENNReal.ofReal
        (‖regularisedKernel 2 χ R (x0 - position z)‖ ^ ((3 : ℝ) / 2))
        ∂(oneParticleMeasure q)) ≤
      ENNReal.ofReal (M * (4 * Real.pi * Real.log (1 / R)) + 1) := by
  have hR1 : R < 1 := by linarith
  have hRpos : 0 < R := hR
  let radLog : ℝ := 4 * Real.pi * Real.log (1 / R)
  have hlog0 : 0 ≤ Real.log (1 / R) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hRpos]
    linarith
  have hradLog0 : 0 ≤ radLog := by
    have : 0 ≤ Real.pi := Real.pi_pos.le
    positivity
  let B : Pos → ENNReal := fun u =>
    ENNReal.ofReal (‖regularisedKernel 2 χ R u‖ ^ ((3 : ℝ) / 2))
  let G : Pos → ENNReal := fun x => B (x0 - x)
  have hG : Measurable G := by
    -- sign of the difference is irrelevant for measurability; use composition with
    -- the measurable map x ↦ x0 - x and the norm-power of the cutoff-kernel expression
    have hB : Measurable B := by
      by_cases hRpos' : 0 < R
      · have hcut : Continuous fun x : Pos => χ (‖x‖ / R) := by
          have hχc : ContinuousOn χ (Set.Ici 0) := hχ.contDiffOn.continuousOn
          have hcomp : Continuous fun x : Pos => ‖x‖ / R :=
            continuous_norm.div_const R
          exact hχc.comp_continuous hcomp (fun x => div_nonneg (norm_nonneg x) hR.le)
        have hmeas : Measurable fun x : Pos => regularisedKernel 2 χ R x := by
          rw [show (fun x : Pos => regularisedKernel 2 χ R x) =
              fun x => (1 - χ (‖x‖ / R)) • rieszKernel 2 x by
            funext x; exact regularisedKernel_of_pos hRpos' x]
          exact ((continuous_const.sub hcut).measurable).smul (pr_rieszKernel_measurable 2)
        have hpow : Measurable fun x : Pos => ‖regularisedKernel 2 χ R x‖ ^ ((3 : ℝ) / 2) :=
          (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)).measurable.comp
            (continuous_norm.measurable.comp hmeas)
        exact ENNReal.measurable_ofReal.comp hpow
      · have hzero : (fun x : Pos => regularisedKernel 2 χ R x) = fun _ => 0 := by
          funext x; exact regularisedKernel_of_nonpos hRpos' x
        simp [B, hzero]
    exact hB.comp (measurable_const.sub measurable_id)
  let rho : Pos → ENNReal := fun x => ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))
  rw [lintegral_position_oneParticleMeasure hq hG]
  have hsplit :
      (∫⁻ x : Pos, G x * rho x) =
        (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) +
        (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) := by
    rw [← lintegral_add_compl (fun x => G x * rho x) measurableSet_ball]
  rw [hsplit]
  have hnear : (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) ≤
      ENNReal.ofReal (M * radLog) := by
    have h1 : (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) ≤
        ∫⁻ x : Pos in Metric.ball x0 1, G x * ENNReal.ofReal M := by
      refine lintegral_mono_ae ?_
      filter_upwards with x
      gcongr
      exact hmarg x
    have h2 : (∫⁻ x : Pos in Metric.ball x0 1, G x * ENNReal.ofReal M) =
        (∫⁻ x : Pos in Metric.ball x0 1, G x) * ENNReal.ofReal M := by
      rw [lintegral_mul_const _ hG]
    have h3 : (∫⁻ x : Pos in Metric.ball x0 1, G x) ≤ ENNReal.ofReal radLog := by
      have hind : (Metric.ball x0 1).indicator G =
          fun x : Pos => (Metric.ball (0 : Pos) 1).indicator B (x0 - x) := by
        funext x
        by_cases hx : x ∈ Metric.ball x0 1
        · have hux : x0 - x ∈ Metric.ball (0 : Pos) 1 := by
            have hx' : dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx'
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hux]
        · have hux : x0 - x ∉ Metric.ball (0 : Pos) 1 := by
            have hx' : ¬ dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
            simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx'
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hux]
      calc
        (∫⁻ x : Pos in Metric.ball x0 1, G x)
            = ∫⁻ x : Pos, (Metric.ball x0 1).indicator G x := by
              rw [lintegral_indicator measurableSet_ball]
        _ = ∫⁻ x : Pos, (Metric.ball (0 : Pos) 1).indicator B x := by
              rw [hind]
              exact lintegral_sub_left_eq_self
                (fun u : Pos => (Metric.ball (0 : Pos) 1).indicator B u) x0
        _ = ∫⁻ u : Pos in Metric.ball (0 : Pos) 1, B u := by
              rw [lintegral_indicator measurableSet_ball]
        _ ≤ ENNReal.ofReal radLog := by
              simpa [B, radLog] using lintegral_regularisedKernel_p32_ball_le hχ hR hR1
    calc
      (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x)
          ≤ (∫⁻ x : Pos in Metric.ball x0 1, G x) * ENNReal.ofReal M := by
            rw [← h2]; exact h1
      _ ≤ ENNReal.ofReal radLog * ENNReal.ofReal M := by
            gcongr
      _ = ENNReal.ofReal (M * radLog) := by
            rw [← ENNReal.ofReal_mul hradLog0, mul_comm radLog M]
  have hfar : (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) ≤ 1 := by
    have h1 : (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x) ≤
        ∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, rho x := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      have hdist : 1 ≤ ‖x0 - x‖ := by
        have hx' : ¬ dist x x0 < 1 := by simpa [Metric.mem_ball] using hx
        have hge : 1 ≤ dist x x0 := le_of_not_gt hx'
        rwa [dist_eq_norm, norm_sub_rev] at hge
      have hKle : ‖regularisedKernel 2 χ R (x0 - x)‖ ≤ 1 := by
        have h2Rle : 2 * R ≤ ‖x0 - x‖ := by linarith
        rw [regularisedKernel_eq_rieszKernel_of_two_mul_le hχ hR h2Rle,
          d13_norm_rieszKernel_two]
        exact Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
      have hGle : G x ≤ 1 := by
        show ENNReal.ofReal (‖regularisedKernel 2 χ R (x0 - x)‖ ^ ((3 : ℝ) / 2)) ≤ 1
        rw [ENNReal.ofReal_le_one]
        exact Real.rpow_le_one (norm_nonneg _) hKle (by norm_num)
      calc G x * rho x ≤ 1 * rho x := by gcongr
        _ = rho x := one_mul _
    calc
      (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x)
          ≤ (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, rho x) := h1
      _ ≤ ∫⁻ x : Pos, rho x := by
            simpa using (lintegral_mono_set (μ := volume) (f := rho)
              (s := (Metric.ball x0 1)ᶜ) (t := Set.univ) (Set.subset_univ _))
      _ ≤ 1 := hmass
  calc
    (∫⁻ x : Pos in Metric.ball x0 1, G x * rho x) +
        (∫⁻ x : Pos in (Metric.ball x0 1)ᶜ, G x * rho x)
        ≤ ENNReal.ofReal (M * radLog) + 1 := add_le_add hnear hfar
    _ = ENNReal.ofReal (M * radLog + 1) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (mul_nonneg hM0 hradLog0) zero_le_one]

/-- Weighted critical `L^{3/2}` bound for the regularised kernel against
`vlasovMeasure f t`, uniform in `x0` and `t`. -/
theorem lintegral_regKernel_p32_vlasovMeasure_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (hR2 : 2 * R ≤ 1)
    (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫⁻ z : Phase, ENNReal.ofReal
          (‖regularisedKernel 2 χ R (x0 - position z)‖ ^ ((3 : ℝ) / 2))
          ∂(vlasovMeasure f t)) ≤ ENNReal.ofReal C := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := pl_spatialDensity_bound h
  have hq : Measurable (f t) := (h.contDiff_two t ht).continuous.measurable
  have hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (f t (x, v))) ≤ ENNReal.ofReal Cρ := by
    intro x
    have hint : Integrable (fun v : Pos => f t (x, v)) (volume : Measure Pos) :=
      h.classical.spatialDensity_integrable t ht x
    have hnn : 0 ≤ᵐ[(volume : Measure Pos)] (fun v : Pos => f t (x, v)) :=
      Eventually.of_forall fun v => (h.positive t ht (x, v)).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_le_ofReal (hρ t ht x).2
  have hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v))) ≤ 1 := by
    have hmeas : Measurable fun z : Phase => ENNReal.ofReal (f t z) :=
      ENNReal.measurable_ofReal.comp hq
    have heq : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f t (x, v))) =
        ∫⁻ z : Phase, ENNReal.ofReal (f t z) := by
      rw [← lintegral_prod (fun z : Phase => ENNReal.ofReal (f t z)) hmeas.aemeasurable]
      rw [← Measure.volume_eq_prod]
    rw [heq]
    have h1 : (∫⁻ z : Phase, ENNReal.ofReal (f t z)) = (vlasovMeasure f t) Set.univ := by
      unfold vlasovMeasure
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [h1]
    have huniv : (vlasovMeasure f t) Set.univ = 1 := (pl_isProbabilityMeasure_vlasov h ht).measure_univ
    exact le_of_eq huniv
  have hbound := lintegral_regKernel_p32_oneParticleMeasure_le hq hχ hR hR2 hCρ0 hmarg hmass x0
  refine ⟨Cρ * (4 * Real.pi * Real.log (1 / R)) + 1, ?_, ?_⟩
  · have hlog0 : 0 ≤ Real.log (1 / R) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hR]
      linarith
    have : 0 ≤ 4 * Real.pi * Real.log (1 / R) := by positivity
    nlinarith [mul_nonneg hCρ0 this]
  · change (∫⁻ z : Phase, ENNReal.ofReal
        (‖regularisedKernel 2 χ R (x0 - position z)‖ ^ ((3 : ℝ) / 2))
        ∂(oneParticleMeasure (f t))) ≤ _
    exact hbound

lemma add_rpow_le_two_pow {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hab : 0 ≤ a + b := add_nonneg ha hb
  let m : ℝ := max a b
  have hm0 : 0 ≤ m := le_trans ha (le_max_left a b)
  have hab_le : a + b ≤ 2 * m := by
    have h1 : a ≤ m := le_max_left a b
    have h2 : b ≤ m := le_max_right a b
    linarith
  have h2m : 0 ≤ 2 * m := by positivity
  have hpow_le : (a + b) ^ p ≤ (2 * m) ^ p := Real.rpow_le_rpow hab hab_le hp0
  have hmul : (2 * m) ^ p = (2 : ℝ) ^ p * m ^ p := Real.mul_rpow (by norm_num) hm0
  have hmp : m ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · have hmb : m = b := max_eq_right h
      rw [hmb]
      have hbpow : 0 ≤ b ^ p := Real.rpow_nonneg hb p
      have hapow : 0 ≤ a ^ p := Real.rpow_nonneg ha p
      linarith
    · have hma : m = a := max_eq_left h
      rw [hma]
      have hbpow : 0 ≤ b ^ p := Real.rpow_nonneg hb p
      have hapow : 0 ≤ a ^ p := Real.rpow_nonneg ha p
      linarith
  calc
    (a + b) ^ p ≤ (2 * m) ^ p := hpow_le
    _ = (2 : ℝ) ^ p * m ^ p := hmul
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) :=
          mul_le_mul_of_nonneg_left hmp (Real.rpow_nonneg (by norm_num) p)

/-- Row `L^p` moment of the linearised force kernel `K(x0-x') - E_s(x0)`
against `vlasovMeasure f s`, uniform in `x0` for `1 ≤ p < 3/2`. -/
theorem lintegral_linearisedForceKernel_pow_vlasovMeasure_le {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {p : ℝ} (hp1 : 1 ≤ p) (hp32 : p < (3 : ℝ) / 2) (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫⁻ z' : Phase, ENNReal.ofReal
          (‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p)
          ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal C := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded h
  obtain ⟨Ck, hCk0, hCk⟩ :=
    lintegral_riesz_pow_vlasovMeasure_le h hs hp0 hp32 x0
  have hEmeas : Measurable fun z' : Phase => rieszKernel 2 (x0 - position z') :=
    (pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_fst)
  have h2p : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
  let c : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ p)
  let F : Phase → ENNReal := fun z' =>
    ENNReal.ofReal (‖rieszKernel 2 (x0 - position z')‖ ^ p)
  let G : Phase → ENNReal := fun z' =>
    ENNReal.ofReal (‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p)
  have hFmeas : Measurable F := by
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const hp0.le).measurable.comp
        (continuous_norm.measurable.comp hEmeas))
  have hGmeas : Measurable G := by
    have hsub : Measurable fun z' : Phase =>
        rieszKernel 2 (x0 - position z') - rieszField 2 f s x0 :=
      hEmeas.sub measurable_const
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_rpow_const hp0.le).measurable.comp
        (continuous_norm.measurable.comp hsub))
  have hpt : ∀ z' : Phase, G z' ≤ c * F z' + c * ENNReal.ofReal (CE ^ p) := by
    intro z'
    have hEnorm : ‖rieszField 2 f s x0‖ ≤ CE := by
      have := hCE s hs x0
      simpa [position] using this
    have hle : ‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ≤
        ‖rieszKernel 2 (x0 - position z')‖ + CE :=
      (norm_sub_le _ _).trans (add_le_add_right hEnorm _)
    have hpowle : ‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p ≤
        (‖rieszKernel 2 (x0 - position z')‖ + CE) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hle hp0.le
    have h2 := add_rpow_le_two_pow hp1 (norm_nonneg (rieszKernel 2 (x0 - position z'))) hCE0
    have hfin : ‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p ≤
        (2 : ℝ) ^ p * (‖rieszKernel 2 (x0 - position z')‖ ^ p + CE ^ p) :=
      hpowle.trans h2
    calc
      G z' = ENNReal.ofReal
          (‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p) := rfl
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ p * (‖rieszKernel 2 (x0 - position z')‖ ^ p + CE ^ p)) :=
            ENNReal.ofReal_le_ofReal hfin
      _ = c * (F z' + ENNReal.ofReal (CE ^ p)) := by
            rw [ENNReal.ofReal_mul h2p, ENNReal.ofReal_add
              (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hCE0 p)]
      _ = c * F z' + c * ENNReal.ofReal (CE ^ p) := by rw [mul_add]
  have hstep : (∫⁻ z' : Phase, G z' ∂(vlasovMeasure f s)) ≤
      ∫⁻ z' : Phase, (c * F z' + c * ENNReal.ofReal (CE ^ p)) ∂(vlasovMeasure f s) :=
    lintegral_mono hpt
  have hcF_int : (∫⁻ z' : Phase, c * F z' ∂(vlasovMeasure f s)) =
      c * ∫⁻ z' : Phase, F z' ∂(vlasovMeasure f s) :=
    lintegral_const_mul c hFmeas
  have hconst_int : (∫⁻ z' : Phase, c * ENNReal.ofReal (CE ^ p) ∂(vlasovMeasure f s)) =
      c * ENNReal.ofReal (CE ^ p) * (vlasovMeasure f s) Set.univ := by
    simp [lintegral_const, mul_assoc]
  have hRHS : (∫⁻ z' : Phase, (c * F z' + c * ENNReal.ofReal (CE ^ p))
        ∂(vlasovMeasure f s)) =
      c * (∫⁻ z' : Phase, F z' ∂(vlasovMeasure f s)) +
        c * ENNReal.ofReal (CE ^ p) := by
    rw [lintegral_add_left (hFmeas.const_mul c) _, hcF_int, hconst_int]
    have huniv : (vlasovMeasure f s) Set.univ = 1 :=
      (pl_isProbabilityMeasure_vlasov h hs).measure_univ
    rw [huniv, mul_one]
  have hbound : (∫⁻ z' : Phase, G z' ∂(vlasovMeasure f s)) ≤
      c * ENNReal.ofReal Ck + c * ENNReal.ofReal (CE ^ p) := by
    calc
      (∫⁻ z' : Phase, G z' ∂(vlasovMeasure f s)) ≤ _ := hstep
      _ = c * (∫⁻ z' : Phase, F z' ∂(vlasovMeasure f s)) +
            c * ENNReal.ofReal (CE ^ p) := hRHS
      _ ≤ c * ENNReal.ofReal Ck + c * ENNReal.ofReal (CE ^ p) := by
            gcongr
  have hrhs : c * ENNReal.ofReal Ck + c * ENNReal.ofReal (CE ^ p) =
      ENNReal.ofReal ((2 : ℝ) ^ p * (Ck + CE ^ p)) := by
    rw [← mul_add, ← ENNReal.ofReal_add hCk0 (Real.rpow_nonneg hCE0 p),
      ← ENNReal.ofReal_mul h2p]
  refine ⟨(2 : ℝ) ^ p * (Ck + CE ^ p), ?_, ?_⟩
  · have hCEp : 0 ≤ CE ^ p := Real.rpow_nonneg hCE0 p
    positivity
  · rw [← hrhs]
    simpa [G] using hbound

/-- Probability-density form of the weighted critical `L^{3/2}` regularised
kernel bound: no total-mass hypothesis is needed. -/
theorem lintegral_regKernel_p32_of_marginal_le {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (hR2 : 2 * R ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M)
    (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∫⁻ z : Phase, ENNReal.ofReal
          (‖regularisedKernel 2 χ R (x0 - position z)‖ ^ ((3 : ℝ) / 2))
          ∂(oneParticleMeasure q)) ≤ ENNReal.ofReal C := by
  have hmass : (∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ 1 := by
    rw [lintegral_spatialMarginal_eq_measure_univ hq]
    rw [IsProbabilityMeasure.measure_univ]
  have hbound := lintegral_regKernel_p32_oneParticleMeasure_le hq hχ hR hR2 hM0 hmarg hmass x0
  refine ⟨M * (4 * Real.pi * Real.log (1 / R)) + 1, ?_, hbound⟩
  have hlog0 : 0 ≤ Real.log (1 / R) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hR]
    linarith
  have : 0 ≤ 4 * Real.pi * Real.log (1 / R) := by positivity
  nlinarith [mul_nonneg hM0 this]

/-- Convert an `ℝ≥0∞`-valued upper bound on `∫⁻ ofReal f` into Bochner
integrability and an ordinary integral bound. -/
lemma integrable_and_integral_le_of_lintegral_ofReal_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {f : α → ℝ}
    (hnn : 0 ≤ᵐ[μ] f) (hmeas : AEStronglyMeasurable f μ) {C : ℝ} (hC0 : 0 ≤ C)
    (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ C := by
  have htop : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ :=
    lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hfi : HasFiniteIntegral f μ := (hasFiniteIntegral_iff_ofReal hnn).mpr htop
  refine ⟨⟨hmeas, hfi⟩, ?_⟩
  have hto := ENNReal.toReal_mono (ne_of_lt ENNReal.ofReal_lt_top) h
  rw [ENNReal.toReal_ofReal hC0] at hto
  calc
    (∫ x, f x ∂μ) = (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal :=
      integral_eq_lintegral_of_nonneg_ae hnn hmeas
    _ ≤ C := hto

/-- Bochner-integral form of the weighted Riesz row bound: the `p`-th power of
`|K(x0-x)|` is integrable against `vlasovMeasure f s` with an integral bound
uniform in `x0,s`. -/
theorem integrable_riesz_pow_vlasovMeasure_row {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {p : ℝ} (hp0 : 0 < p) (hp32 : p < (3 : ℝ) / 2) (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      Integrable (fun z' : Phase => ‖rieszKernel 2 (x0 - position z')‖ ^ p)
        (vlasovMeasure f s) ∧
      (∫ z' : Phase, ‖rieszKernel 2 (x0 - position z')‖ ^ p ∂(vlasovMeasure f s)) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := lintegral_riesz_pow_vlasovMeasure_le h hs hp0 hp32 x0
  have hmeasK : Measurable fun z' : Phase => rieszKernel 2 (x0 - position z') :=
    (pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_fst)
  have hmeas : AEStronglyMeasurable
      (fun z' : Phase => ‖rieszKernel 2 (x0 - position z')‖ ^ p) (vlasovMeasure f s) :=
    ((Real.continuous_rpow_const hp0.le).measurable.comp
      (continuous_norm.measurable.comp hmeasK)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[vlasovMeasure f s]
      (fun z' : Phase => ‖rieszKernel 2 (x0 - position z')‖ ^ p) :=
    Eventually.of_forall fun z' => Real.rpow_nonneg (norm_nonneg _) p
  obtain ⟨hint, hle⟩ := integrable_and_integral_le_of_lintegral_ofReal_le hnn hmeas hC0 hC
  exact ⟨C, hC0, hint, hle⟩

/-- Bochner-integral form of the force-kernel row bound. -/
theorem integrable_linearisedForceKernel_pow_vlasovMeasure_row {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {p : ℝ} (hp1 : 1 ≤ p) (hp32 : p < (3 : ℝ) / 2) (x0 : Pos) :
    ∃ C : ℝ, 0 ≤ C ∧
      Integrable (fun z' : Phase =>
          ‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p)
        (vlasovMeasure f s) ∧
      (∫ z' : Phase,
          ‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p
            ∂(vlasovMeasure f s)) ≤ C := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  obtain ⟨C, hC0, hC⟩ :=
    lintegral_linearisedForceKernel_pow_vlasovMeasure_le h hs hp1 hp32 x0
  have hmeasK : Measurable fun z' : Phase => rieszKernel 2 (x0 - position z') :=
    (pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_fst)
  have hmeasF : Measurable fun z' : Phase =>
      rieszKernel 2 (x0 - position z') - rieszField 2 f s x0 :=
    hmeasK.sub measurable_const
  have hmeas : AEStronglyMeasurable
      (fun z' : Phase => ‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p)
      (vlasovMeasure f s) :=
    ((Real.continuous_rpow_const hp0.le).measurable.comp
      (continuous_norm.measurable.comp hmeasF)).aestronglyMeasurable
  have hnn : 0 ≤ᵐ[vlasovMeasure f s]
      (fun z' : Phase => ‖rieszKernel 2 (x0 - position z') - rieszField 2 f s x0‖ ^ p) :=
    Eventually.of_forall fun z' => Real.rpow_nonneg (norm_nonneg _) p
  obtain ⟨hint, hle⟩ := integrable_and_integral_le_of_lintegral_ofReal_le hnn hmeas hC0 hC
  exact ⟨C, hC0, hint, hle⟩

end RieszChaos.ProofsB
