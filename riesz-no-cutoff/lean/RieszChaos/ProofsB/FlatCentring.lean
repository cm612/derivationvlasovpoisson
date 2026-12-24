module

public import RieszChaos.Variants.ZeroDensityDefs
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.Propagator
public import RieszChaos.ProofsB.RieszFlowPotential

/-!
# Flat-profile centring, constant/average action, and no-Schur
# average-killing for the linearised Vlasov operator

For a `FlatProfile α T f` with a Vlasov frame `Φ`, the physical and
pulled-back linearised kernels are separately centred with respect to
`f_t dz` and `f_0 dz`, and a bounded operator representing the pulled-back
kernel kills constants and kills the average of `L²(μ₀)`.

The proofs replace positivity of `BaseProfile` by nonnegativity plus the
flat-profile mass/frame identities; the velocity score vanishes at the
zeros of `f_t` and the pointwise identity `f_t ψ_t = ∇_v f_t` persists
there because a nonnegative smooth function has zero derivative at its
zeros.

`fc_Tfam_killsAverage` proves `∫ (T g) dμ₀ = 0` for any operator `T`
representing `pulledBackKernel α f Φ t`, without an unweighted Schur bound:
after pushing the outer integral to `μ_t` and the inner integral back to
`μ_t`, Fubini reduces it to the column centring of `linearisedKernel`.  The
needed product integrability follows from the uniform `L¹(μ_t)` estimate
`fc_linearisedKernel_lintegral_bound`, itself built from the
Schwartz-decay estimate `fc_f_mul_score_le` and the uniform weighted Riesz
bound `fc_jb_weighted_riesz_lintegral_bound`.

Consequently `flat_linearisedData_nonempty_of_operator_noSchur` and
`exists_linearisedData_zero_of_pulledBackOperator` reduce the frozen target
`exists_linearisedData_zero` to a flat Vlasov frame and a norm-continuous
operator family representing the pulled-back kernels (no `IsSchurKernel`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The initial time belongs to the profile interval. -/
lemma fc_zero_mem (hf : FlatProfile α T f) :
    (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_rfl, by linarith [hf.hT]⟩

/-- Under a Vlasov frame, a flat profile has mass one at every time of the
profile interval (pushforward of the initial probability measure). -/
lemma fc_mass_one_of_frame (hf : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ z : Phase, f t z = 1 := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) :=
    hf.isProbabilityMeasure_vlasovMeasure_zero
  have hmp := hframe.pushes_measure t ht
  have hmass : vlasovMeasure f t Set.univ = 1 := by
    have hmap := hmp.map_eq
    rw [← hmap, Measure.map_apply hmp.measurable MeasurableSet.univ]
    simp
  have hint : Integrable (f t) (volume : Measure Phase) := hf.classical.integrable t ht
  have hnn : 0 ≤ᵐ[volume] f t := Filter.Eventually.of_forall (hf.nonnegative t ht)
  unfold vlasovMeasure at hmass
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hmass
  exact ENNReal.ofReal_eq_one.mp hmass

/-- Measurability of the density `ofReal (f_t z)`. -/
lemma fc_density_measurable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((hf.schwartz.contDiff t ht).continuous.measurable).ennreal_ofReal

/-- Integrals against `vlasovMeasure f t` are integrals of `f_t • g` for a
flat profile (nonnegativity replaces strict positivity here). -/
lemma fc_vlasov_integral (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) =
      ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (fc_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.nonnegative t ht z)]

/-- Integrability against `vlasovMeasure f t` is integrability of `f_t • g`
for a flat profile. -/
lemma fc_vlasov_integrable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (fc_density_measurable hf ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) =
      fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (hf.nonnegative t ht z)]
  rw [e]

/-- The velocity score of a flat profile satisfies `f_t ψ_t = ∂_v f_t`
even at the zeros of `f_t`: there the score is set to zero and, since
`f_t` is smooth and nonnegative, its gradient vanishes. -/
lemma fc_score_inner (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  by_cases hz : f t z = 0
  · have hloc : IsLocalMin (f t) z :=
      Filter.Eventually.of_forall (fun z' => by
        rw [hz]
        exact hf.nonnegative t ht z')
    rw [hz, zero_mul, hloc.fderiv_eq_zero]
    simp
  · have hd : Differentiable ℝ (f t) :=
      (hf.schwartz.contDiff t ht).differentiable (by simp)
    have hφ : HasFDerivAt (fun u : Pos => (z.1, u))
        (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
        ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
      (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
    have hlog := hg.log (by simpa using hz)
    have hval : velocityScore f t z =
        (InnerProductSpace.toDual ℝ Pos).symm
          (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
      simp [velocityScore, gradient, hz]
    rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
    change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
    field_simp

/-- Decay of the value from `UniformSchwartz` alone. -/
lemma fc_schwartz_decay_value (hsch : UniformSchwartz T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hsch.bound 0 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hD : 0 ≤ ‖f t z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖f t z‖ * japaneseBracket z ^ 8 ≤
      ‖f t z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- Decay of the phase derivative from `UniformSchwartz` alone. -/
lemma fc_schwartz_decay_fderiv (hsch : UniformSchwartz T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := hsch.bound 1 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_one] at hk
  have hD : 0 ≤ ‖fderiv ℝ (f t) z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 8 ≤
      ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

/-- Coordinate expansion of the flat score identity:
`f_t(z) ⟪ψ_t(z), G(x)⟫ = ∑_i G_i(x) ∂_{v_i} f_t(z)`. -/
lemma fc_velocity_pointwise (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (G : Pos → Pos) (z : Phase) :
    f t z * ⟪velocityScore f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1) := by
  rw [fc_score_inner hf ht z (G z.1)]
  exact pr_clm_expand
    ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)

/-- Velocity centring for a flat profile: for a position-dependent
coefficient `G(x)` with the weighted integrability of `G`,
`∫ ⟪ψ_t(z), G(x)⟫ f_t dz = 0`. -/
lemma fc_velocity_centring (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫ z : Phase, ⟪velocityScore f t z, G z.1⟫_ℝ ∂(vlasovMeasure f t) = 0 := by
  rw [fc_vlasov_integral hf ht]
  simp_rw [smul_eq_mul]
  have hD : Differentiable ℝ (f t) :=
    (hf.schwartz.contDiff t ht).differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (f t)) :=
    (hf.schwartz.contDiff t ht).continuous_fderiv (by simp)
  obtain ⟨C, hC0, hCf⟩ := fc_schwartz_decay_value hf.schwartz
  obtain ⟨C1, hC10, hC1⟩ := fc_schwartz_decay_fderiv hf.schwartz
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * f t z) := by
    intro i
    refine pr_integrable_of_G_bound (M := C) hG ?_ hC0 ?_
    · exact ((hmG i).mul (hf.schwartz.contDiff t ht).continuous.measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * f t z‖ = ‖(G z.1) i‖ * ‖f t z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (C * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hCf t ht z) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C1 * K) hG ?_
      (mul_nonneg hC10 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ ≤
          (C1 * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hC1 t ht z) le_rfl (norm_nonneg _)
          (mul_nonneg hC10 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C1 * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C1 * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  simp_rw [fc_velocity_pointwise hf ht G]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := f t)
    (dir := (0, EuclideanSpace.single i 1)) hD (fun z s => by simp) (hint1 i) (hint2 i)

/-- Nonnegativity of the spatial density. -/
lemma fc_spatialDensity_nonneg (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (y : Pos) :
    0 ≤ spatialDensity f t y :=
  integral_nonneg fun v => hf.nonnegative t ht (y, v)

/-- Strong measurability of the spatial density. -/
lemma fc_spatialDensity_stronglyMeasurable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    StronglyMeasurable (fun y : Pos => spatialDensity f t y) :=
  (((hf.schwartz.contDiff t ht).continuous.stronglyMeasurable :
    StronglyMeasurable (f t)) : StronglyMeasurable (fun z : Pos × Pos => f t z)).integral_prod_right'

/-- Integrability of the spatial density. -/
lemma fc_spatialDensity_integrable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Integrable (spatialDensity f t) (volume : Measure Pos) := by
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hf.classical.integrable t ht
  have hF := ((integrable_prod_iff hint.aestronglyMeasurable).1 hint).2
  refine hF.congr (Filter.Eventually.of_forall fun y => ?_)
  show ∫ v : Pos, ‖f t (y, v)‖ = spatialDensity f t y
  exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
    Real.norm_of_nonneg (hf.nonnegative t ht (y, v)))

/-- `⟨z⟩^{-8} = (1 + phaseNormSq z)^{-4}`. -/
lemma fc_jb_rpow_neg_eight (z : Phase) :
    japaneseBracket z ^ (-(8 : ℝ)) = (1 + phaseNormSq z) ^ (-(4 : ℝ)) := by
  have hpos : 0 < japaneseBracket z := japaneseBracket_pos z
  have hpos4 : 0 < 1 + phaseNormSq z := by linarith [phaseNormSq_nonneg z]
  have h8 : (-(8 : ℝ)) = -((8 : ℕ) : ℝ) := by norm_num
  have h4 : (-(4 : ℝ)) = -((4 : ℕ) : ℝ) := by norm_num
  have h2 := japaneseBracket_sq z
  have hpow : japaneseBracket z ^ 8 = (1 + phaseNormSq z) ^ 4 := by
    calc japaneseBracket z ^ 8 = (japaneseBracket z ^ 2) ^ 4 := by ring
      _ = (1 + phaseNormSq z) ^ 4 := by rw [h2]
  rw [h8, h4, pr_rpow_neg_nat hpos 8, pr_rpow_neg_nat hpos4 4, hpow]

/-- Uniform bound on the spatial density, from `UniformSchwartz`. -/
lemma fc_spatialDensity_bound (hf : FlatProfile α T f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      |spatialDensity f t x| ≤ R := by
  obtain ⟨C, hC0, hbound⟩ := fc_schwartz_decay_value hf.schwartz
  have h4 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  set I4 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) with hI4
  have hI4_nonneg : 0 ≤ I4 := integral_nonneg fun v => by positivity
  refine ⟨C * I4, mul_nonneg hC0 hI4_nonneg, ?_⟩
  intro t ht x
  have hint := hf.classical.spatialDensity_integrable t ht x
  have hpt : ∀ v : Pos, ‖f t (x, v)‖ ≤ C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
    intro v
    have h := hbound t ht (x, v)
    rw [fc_jb_rpow_neg_eight] at h
    have hle := one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 4)
    calc ‖f t (x, v)‖ ≤ C * (1 + phaseNormSq ((x, v) : Phase)) ^ (-(4 : ℝ)) := h
      _ ≤ C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_left hle hC0
  have hmain : ‖spatialDensity f t x‖ ≤ ∫ v : Pos, C * (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
    unfold spatialDensity
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hint.norm (h4.const_mul C) hpt)
  rw [Real.norm_eq_abs] at hmain
  refine hmain.trans_eq ?_
  rw [integral_const_mul, hI4]

/-- Total mass of the spatial density is one, given mass one of `f_t`. -/
lemma fc_spatialDensity_integral_of_mass (hf : FlatProfile α T f)
    (hmass : ∀ t ∈ profileTimeInterval T, ∫ z : Phase, f t z = 1)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ y : Pos, spatialDensity f t y = 1 := by
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hf.classical.integrable t ht
  rw [← hmass t ht]
  unfold spatialDensity
  rw [Measure.volume_eq_prod, integral_prod _ hint]

/-- Total mass of the spatial density is one, using the frame pushforward. -/
lemma fc_spatialDensity_integral (hf : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ y : Pos, spatialDensity f t y = 1 :=
  fc_spatialDensity_integral_of_mass hf
    (fun s hs => fc_mass_one_of_frame (t := s) hf hframe hs) ht

/-- Splitting `rieszField` into the integrable near part and the bounded far
part, for a flat profile. -/
lemma fc_rieszField_eq_near_add_far (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    rieszField α f t x =
      (∫ z : Pos, spatialDensity f t (x - z) • rkNear α z) +
      (∫ y : Pos, spatialDensity f t y • rkFar α (x - y)) := by
  obtain ⟨R, hR0, hR⟩ := fc_spatialDensity_bound hf
  have hρint : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    (hf.classical.integrable t ht).integral_prod_left
  have hρsm := fc_spatialDensity_stronglyMeasurable hf ht
  have hN : Integrable (fun y : Pos => spatialDensity f t y • rkNear α (x - y)) := by
    have hboundN : Integrable (fun y : Pos => R * ‖rkNear α (x - y)‖)
        (volume : Measure Pos) :=
      ((integrable_rkNear hα.lt_three).comp_sub_left x).norm.const_mul R
    refine hboundN.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y)
          (volume : Measure Pos) := hρsm.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkNear α (x - y))
          (volume : Measure Pos) :=
        ((measurable_rkNear α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hR t ht y) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
  have hF : Integrable (fun y : Pos => spatialDensity f t y • rkFar α (x - y)) := by
    have hboundF : Integrable (fun y : Pos => ‖spatialDensity f t y‖ * B)
        (volume : Measure Pos) :=
      hρint.norm.mul_const B
    refine hboundF.mono' ?_ ?_
    · have hs : AEStronglyMeasurable (fun y : Pos => spatialDensity f t y)
          (volume : Measure Pos) := hρsm.aestronglyMeasurable
      have hv : AEStronglyMeasurable (fun y : Pos => rkFar α (x - y))
          (volume : Measure Pos) :=
        ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact hs.smul hv
    · filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hsplit : rieszField α f t x =
      (∫ y : Pos, spatialDensity f t y • rkNear α (x - y)) +
      (∫ y : Pos, spatialDensity f t y • rkFar α (x - y)) := by
    rw [← integral_add hN hF]
    unfold rieszField
    apply integral_congr_ae
    filter_upwards with y
    rw [← smul_add, rkNear_add_rkFar]
  rw [hsplit]
  have hsub : ∀ y : Pos, x - (x - y) = y := fun y => by abel
  have hEqN : (∫ y : Pos, spatialDensity f t y • rkNear α (x - y)) =
      ∫ z : Pos, spatialDensity f t (x - z) • rkNear α z := by
    simpa [hsub] using (integral_sub_left_eq_self
      (fun z : Pos => spatialDensity f t (x - z) • rkNear α z)
      (volume : Measure Pos) x)
  rw [hEqN]

/-- Measurability of the Riesz field `x ↦ E_t(x)` for a flat profile. -/
lemma fc_field_measurable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (fun x : Pos => rieszField α f t x) := by
  have hρsm := fc_spatialDensity_stronglyMeasurable hf ht
  have hF : StronglyMeasurable (fun p : Pos × Pos =>
      spatialDensity f t p.2 • rieszKernel α (p.1 - p.2)) :=
    (hρsm.comp_measurable measurable_snd).smul
      ((pr_rieszKernel_measurable α).comp
        (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact hF.integral_prod_right'.measurable

/-- Uniform bound on the Riesz field for a flat profile with mass one,
by splitting into the integrable near part and the bounded far part. -/
lemma fc_field_bounded_of_mass (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hmass : ∀ t ∈ profileTimeInterval T, ∫ z : Phase, f t z = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ C := by
  obtain ⟨R, hR0, hR⟩ := fc_spatialDensity_bound hf
  obtain ⟨B, hB0, hB⟩ := exists_bound_rkFar hα.one_lt
  have hnear_int : Integrable (fun z : Pos => ‖rkNear α z‖) (volume : Measure Pos) :=
    (integrable_rkNear hα.lt_three).norm
  let Cnear : ℝ := ∫ z : Pos, ‖rkNear α z‖
  have hCnear0 : 0 ≤ Cnear := integral_nonneg fun z => norm_nonneg _
  refine ⟨R * Cnear + B, by positivity, fun t ht x => ?_⟩
  rw [fc_rieszField_eq_near_add_far hf hα ht x]
  have hNearInt : Integrable (fun z : Pos => spatialDensity f t (x - z) • rkNear α z)
      (volume : Measure Pos) := by
    have hbnd : Integrable (fun z : Pos => R * ‖rkNear α z‖) (volume : Measure Pos) :=
      hnear_int.const_mul R
    refine hbnd.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : Pos => spatialDensity f t (x - z))
          (volume : Measure Pos) :=
        ((fc_spatialDensity_stronglyMeasurable hf ht).comp_measurable
          (measurable_const.sub measurable_id)).aestronglyMeasurable
      exact h1.smul (measurable_rkNear α).aestronglyMeasurable
    · filter_upwards with z
      rw [norm_smul]
      have hρ : ‖spatialDensity f t (x - z)‖ ≤ R := by
        rw [Real.norm_eq_abs]
        exact hR t ht (x - z)
      exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
  have hFarInt : Integrable (fun y : Pos => spatialDensity f t y • rkFar α (x - y))
      (volume : Measure Pos) := by
    have hbnd : Integrable (fun y : Pos => ‖spatialDensity f t y‖ * B)
        (volume : Measure Pos) :=
      (fc_spatialDensity_integrable hf ht).norm.mul_const B
    refine hbnd.mono' ?_ ?_
    · exact (fc_spatialDensity_stronglyMeasurable hf ht).aestronglyMeasurable.smul
        ((measurable_rkFar α).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards with y
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hB (x - y)) (norm_nonneg _)
  have hNearNorm : ‖∫ z : Pos, spatialDensity f t (x - z) • rkNear α z‖ ≤ R * Cnear := by
    calc ‖∫ z : Pos, spatialDensity f t (x - z) • rkNear α z‖
        ≤ ∫ z : Pos, ‖spatialDensity f t (x - z) • rkNear α z‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z : Pos, R * ‖rkNear α z‖ := by
          refine integral_mono hNearInt.norm (hnear_int.const_mul R) (fun z => ?_)
          rw [norm_smul]
          have hρ : ‖spatialDensity f t (x - z)‖ ≤ R := by
            rw [Real.norm_eq_abs]; exact hR t ht (x - z)
          exact mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
      _ = R * Cnear := by rw [integral_const_mul]
  have hFarNorm : ‖∫ y : Pos, spatialDensity f t y • rkFar α (x - y)‖ ≤ B := by
    calc ‖∫ y : Pos, spatialDensity f t y • rkFar α (x - y)‖
        ≤ ∫ y : Pos, ‖spatialDensity f t y • rkFar α (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : Pos, spatialDensity f t y * B := by
          refine integral_mono hFarInt.norm
            ((fc_spatialDensity_integrable hf ht).mul_const B) (fun y => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (fc_spatialDensity_nonneg hf ht y)]
          exact mul_le_mul_of_nonneg_left (hB (x - y)) (fc_spatialDensity_nonneg hf ht y)
      _ = (∫ y : Pos, spatialDensity f t y) * B := by rw [integral_mul_const]
      _ = 1 * B := by rw [fc_spatialDensity_integral_of_mass hf hmass ht]
      _ = B := one_mul B
  exact (norm_add_le _ _).trans (add_le_add hNearNorm hFarNorm)

/-- Uniform bound on the Riesz field for a flat profile with a Vlasov frame. -/
lemma fc_field_bounded (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖rieszField α f t x‖ ≤ C :=
  fc_field_bounded_of_mass hf hα (fun s hs => fc_mass_one_of_frame (t := s) hf hframe hs)

/-- Integrability of `z ↦ f_t(z) K(x - z_1)` for a flat profile. -/
lemma fc_riesz_integrable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => f t z • rieszKernel α (x - z.1)) (volume : Measure Phase) := by
  have hF : Measurable (fun z : Phase => f t z • rieszKernel α (x - z.1)) :=
    ((hf.schwartz.contDiff t ht).continuous.measurable).smul
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst))
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun y =>
      (hf.classical.spatialDensity_integrable t ht y).smul_const (rieszKernel α (x - y))
  · have hfield := (hf.classical.field_integrable t ht x).norm
    refine hfield.congr (Filter.Eventually.of_forall fun y => ?_)
    have hρ := fc_spatialDensity_nonneg hf ht y
    calc ‖spatialDensity f t y • rieszKernel α (x - y)‖
        = spatialDensity f t y * ‖rieszKernel α (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
      _ = ∫ v : Pos, ‖f t (y, v) • rieszKernel α (x - y)‖ := by
          rw [spatialDensity, ← integral_mul_const]
          congr 1
          funext v
          rw [norm_smul, Real.norm_of_nonneg (hf.nonnegative t ht (y, v))]

/-- Fubini identity for a flat profile:
`∫ f_t(z) K(x - z_1) dz = E_t(x)`. -/
lemma fc_riesz_fubini (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ z : Phase, f t z • rieszKernel α (x - z.1) = rieszField α f t x := by
  have hint := fc_riesz_integrable hf ht x
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  unfold rieszField
  congr 1
  funext y
  show ∫ v : Pos, f t (y, v) • rieszKernel α (x - y) =
    spatialDensity f t y • rieszKernel α (x - y)
  rw [spatialDensity, integral_smul_const]

/-- Mean in the second variable of the physical linearised kernel vanishes
for a flat profile with mass one at time `t`. -/
lemma fc_linearised_mean_second_of_mass (hf : FlatProfile α T f)
    (hmass : ∀ s ∈ profileTimeInterval T, ∫ z : Phase, f s z = 1)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ z' : Phase, (rieszKernel α (x - z'.1) - rieszField α f t x)
      ∂(vlasovMeasure f t) = 0 := by
  have hK : Integrable (fun z' : Phase => rieszKernel α (x - z'.1) - rieszField α f t x)
      (vlasovMeasure f t) := by
    rw [fc_vlasov_integrable hf ht]
    have e : (fun z' : Phase => f t z' • (rieszKernel α (x - z'.1) - rieszField α f t x)) =
        fun z' => f t z' • rieszKernel α (x - z'.1) - f t z' • rieszField α f t x := by
      funext z'; rw [smul_sub]
    rw [e]
    exact (fc_riesz_integrable hf ht x).sub ((hf.classical.integrable t ht).smul_const _)
  rw [fc_vlasov_integral hf ht]
  have e : (fun z' : Phase => f t z' • (rieszKernel α (x - z'.1) - rieszField α f t x)) =
      fun z' => f t z' • rieszKernel α (x - z'.1) - f t z' • rieszField α f t x := by
    funext z'; rw [smul_sub]
  rw [e, integral_sub (fc_riesz_integrable hf ht x)
      ((hf.classical.integrable t ht).smul_const _),
    fc_riesz_fubini hf ht x, integral_smul_const,
    hmass t ht, one_smul, sub_self]

/-- Mean in the second variable of the physical linearised kernel vanishes
for a flat profile with a Vlasov frame. -/
lemma fc_linearised_mean_second (hf : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ z' : Phase, (rieszKernel α (x - z'.1) - rieszField α f t x)
      ∂(vlasovMeasure f t) = 0 :=
  fc_linearised_mean_second_of_mass hf
    (fun s hs => fc_mass_one_of_frame (t := s) hf hframe hs) ht x

/-- Integrability of `z' ↦ K(x - z'_1) - E_t(x)` against `f_t dz`. -/
lemma fc_force_integrable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z' : Phase => rieszKernel α (x - z'.1) - rieszField α f t x)
      (vlasovMeasure f t) := by
  rw [fc_vlasov_integrable hf ht]
  have e : (fun z' : Phase => f t z' • (rieszKernel α (x - z'.1) - rieszField α f t x)) =
      fun z' => f t z' • rieszKernel α (x - z'.1) - f t z' • rieszField α f t x := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (fc_riesz_integrable hf ht x).sub ((hf.classical.integrable t ht).smul_const _)

/-- Weighted integrability of `x ↦ ‖K(x - w) - E_t(x)‖ (1 + ‖x‖)^{-4}`
for a flat profile with mass one. -/
lemma fc_force_weight_integrable_of_mass (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    (hmass : ∀ s ∈ profileTimeInterval T, ∫ z : Phase, f s z = 1)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Pos) :
    Integrable (fun x : Pos =>
      ‖rieszKernel α (x - w) - rieszField α f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := fc_field_bounded_of_mass hf hα hmass
  have hv : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hI := (pr_kernel_weight_integrable hα w).add (hv.const_mul C)
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine ((((pr_rieszKernel_measurable α).comp (measurable_id.sub_const w)).sub
      (fc_field_measurable hf ht)).norm.mul ?_).aestronglyMeasurable
    exact (measurable_const.add measurable_norm).pow_const _
  · have hP0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hE := hC t ht x
    have hK := norm_sub_le (rieszKernel α (x - w)) (rieszField α f t x)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hP0)]
    show ‖rieszKernel α (x - w) - rieszField α f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) ≤
      ‖rieszKernel α (x - w)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) + C * (1 + ‖x‖) ^ (-(4 : ℝ))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hP0

/-- Weighted integrability of the force kernel for a flat profile with a
Vlasov frame. -/
lemma fc_force_weight_integrable (hf : FlatProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Pos) :
    Integrable (fun x : Pos =>
      ‖rieszKernel α (x - w) - rieszField α f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) :=
  fc_force_weight_integrable_of_mass hf hα
    (fun s hs => fc_mass_one_of_frame (t := s) hf hframe hs) ht w

/-- Physical centring for a flat profile with mass one at every time. -/
theorem fc_linearisedKernel_separatelyCentred_of_mass (hf : FlatProfile α T f)
    (hα : IsRieszExponent α)
    (hmass : ∀ s ∈ profileTimeInterval T, ∫ z : Phase, f s z = 1)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) := by
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z' : Phase, ⟪velocityScore f t z,
        rieszKernel α (z.1 - z'.1) - rieszField α f t z.1⟫_ℝ ∂(vlasovMeasure f t) = 0
    rw [integral_inner (fc_force_integrable hf ht z.1),
      fc_linearised_mean_second_of_mass hf hmass ht z.1, inner_zero_right]
  · show ∫ z : Phase, ⟪velocityScore f t z,
        rieszKernel α (z.1 - z'.1) - rieszField α f t z.1⟫_ℝ ∂(vlasovMeasure f t) = 0
    have hGm : Measurable (fun x : Pos => rieszKernel α (x - z'.1) - rieszField α f t x) :=
      ((pr_rieszKernel_measurable α).comp (measurable_id.sub_const _)).sub
        (fc_field_measurable hf ht)
    exact fc_velocity_centring hf ht hGm
      (fc_force_weight_integrable_of_mass hf hα hmass ht z'.1)

/-- Physical centring for a flat profile: the kernel `T_t` is separately
centred with respect to `f_t dz`. -/
theorem flat_linearisedKernel_separatelyCentred (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) :=
  fc_linearisedKernel_separatelyCentred_of_mass hf hα
    (fun s hs => fc_mass_one_of_frame (t := s) hf hframe hs) ht

/-- Fixed-frame centring for a flat profile: the pulled-back kernel is
separately centred with respect to `f_0 dz`. -/
theorem flat_pulledBackKernel_separatelyCentred (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) :=
  pulledBackKernel_separatelyCentred_proof hframe
    (fun s hs => flat_linearisedKernel_separatelyCentred (t := s) hf hα hframe hs) ht

/-! ## Constant and average action of the flat pulled-back operators -/

/-- A bounded operator representing the flat pulled-back kernel kills
constants. -/
theorem flat_killsConstants_of_represents (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {T : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hT : RepresentsIntegralOperator (pulledBackKernel α f Φ t) T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    KillsConstants T := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  exact RepresentsIntegralOperator.killsConstants
    (flat_pulledBackKernel_separatelyCentred hf hα hframe ht) hT

/-- A bounded operator representing the flat pulled-back kernel kills the
average, provided the finite Schur bounds are available. -/
theorem flat_integralCLM₂_eq_zero_of_represents (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hschur : IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t))
    {T : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hT : RepresentsIntegralOperator (pulledBackKernel α f Φ t) T)
    (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    integralCLM₂ (vlasovMeasure f 0) (T g) = 0 := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  exact integralCLM₂_eq_zero_of_represents_of_schur hschur
    (flat_pulledBackKernel_separatelyCentred hf hα hframe ht) hT g

/-- Package of `LinearisedPropagatorData` for a flat profile: all flat-specific
content of `kernel_centred` is supplied by
`flat_pulledBackKernel_separatelyCentred`; the remaining fields are the
propagator data, its time continuity, and the Schur bounds. -/
noncomputable def flatLinearisedPropagatorData (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hprop : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f Φ) Tfam Ufam)
    (hschur : ∀ t ∈ profileTimeInterval T,
      IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t)) :
    LinearisedPropagatorData α T f := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) :=
    hf.isProbabilityMeasure_vlasovMeasure_zero
  exact
    { Φ := Φ
      Tfam := Tfam
      Ufam := Ufam
      frame := hframe
      T_continuous := hTcont
      propagator := hprop
      kernel_centred := fun t ht =>
        flat_pulledBackKernel_separatelyCentred hf hα hframe ht
      kernel_schur := hschur }

/-- A flat profile admits `LinearisedData` as soon as a Vlasov frame, a
norm-continuous pulled-back propagator, and the finite Schur bounds are
provided.  The constant/average fields are then derived by
`LinearisedData.ofPropagatorData` from the kernel centring proved here. -/
theorem flat_linearisedData_nonempty_of (hf : FlatProfile α T f)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hprop : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f Φ) Tfam Ufam)
    (hschur : ∀ t ∈ profileTimeInterval T,
      IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t)) :
    Nonempty (LinearisedData α T f) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  exact ⟨LinearisedData.ofPropagatorData
    (flatLinearisedPropagatorData hf hα hframe Tfam Ufam hTcont hprop hschur)⟩

/-- The four constant/average action fields of `LinearisedData` for the flat
propagator: `U_t` fixes constants and preserves averages, and so does its
adjoint. -/
theorem flat_constant_average_action (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hprop : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f Φ) Tfam Ufam)
    (hschur : ∀ t ∈ profileTimeInterval T,
      IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    FixesConstants (Ufam t 0) ∧ FixesConstants ((Ufam t 0)†) ∧
      PreservesAverage (Ufam t 0) ∧ PreservesAverage ((Ufam t 0)†) := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  have hkill : ∀ r ∈ profileTimeInterval T, KillsConstants (Tfam r) :=
    fun r hr => flat_killsConstants_of_represents hf hα hframe hr
      (hprop.represents r hr)
  have hTint : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      integralCLM₂ (vlasovMeasure f 0) (Tfam r g) = 0 :=
    fun r hr g => flat_integralCLM₂_eq_zero_of_represents hf hα hframe hr
      (hschur r hr) (hprop.represents r hr) g
  have hfix : FixesConstants (Ufam t 0) :=
    fixesConstants_of_killsConstants (b := T + 1) hprop hTcont hkill ht
  have havg : PreservesAverage (Ufam t 0) :=
    preservesAverage_of_killsAverage (b := T + 1) hprop hTint ht
  exact ⟨hfix, fixesConstants_adjoint_of_preservesAverage havg, havg,
    adjoint_preservesAverage_of_fixesConstants hfix⟩

/-- An average-preserving bounded operator maps the centred `L²₀` subspace
into itself. -/
lemma fc_maps_centredL2 {μ : Measure Phase} [IsFiniteMeasure μ]
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hA : ∀ x : Lp ℝ 2 μ, integralCLM₂ μ (A x) = integralCLM₂ μ x)
    (x : centredL2 μ) :
    A (x : Lp ℝ 2 μ) ∈ centredL2 μ := by
  rw [mem_centredL2_iff, ← integralCLM₂_apply, hA, integralCLM₂_apply]
  exact (mem_centredL2_iff μ (x : Lp ℝ 2 μ)).1 x.2

/-- A flat profile admits `LinearisedData` from the pulled-back operator family
alone: representation, norm continuity, and finite Schur bounds are the only
inputs; the propagator is obtained from `exists_isLinearisedPropagator` and
the constant/average fields from the flat kernel centring. -/
theorem flat_linearisedData_nonempty_of_operator (hf : FlatProfile α T f)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam)
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hschur : ∀ t ∈ profileTimeInterval T,
      IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t)) :
    Nonempty (LinearisedData α T f) := by
  obtain ⟨Ufam, hprop⟩ :=
    exists_isLinearisedPropagator_proof (K := pulledBackKernel α f Φ) hrep hTcont
  exact flat_linearisedData_nonempty_of hf hα1 hαmax hframe Tfam Ufam hTcont hprop hschur

/-- A flat profile admits `LinearisedData` from operator representation,
norm continuity and the zero-average property of the generator alone (no
`IsSchurKernel` field is needed in this formulation). -/
theorem flat_linearisedData_nonempty_of_operator_avg (hf : FlatProfile α T f)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam)
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hTavg : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      ∫ z : Phase, (Tfam r g : Phase → ℝ) z ∂(vlasovMeasure f 0) = 0) :
    Nonempty (LinearisedData α T f) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  obtain ⟨Ufam, hprop⟩ :=
    exists_isLinearisedPropagator_proof (K := pulledBackKernel α f Φ) hrep hTcont
  have hkill : ∀ r ∈ profileTimeInterval T, KillsConstants (Tfam r) :=
    fun r hr => RepresentsIntegralOperator.killsConstants
      (flat_pulledBackKernel_separatelyCentred hf hα hframe hr) (hrep r hr)
  have hfix : ∀ t ∈ profileTimeInterval T, FixesConstants (Ufam t 0) :=
    fun t ht => fixesConstants_of_killsConstants (b := T + 1) hprop hTcont hkill ht
  have hTavg' : ∀ r ∈ profileTimeInterval T, ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
      integralCLM₂ (vlasovMeasure f 0) (Tfam r g) = 0 := by
    intro r hr g
    rw [integralCLM₂_apply]
    exact hTavg r hr g
  have havg : ∀ t ∈ profileTimeInterval T, PreservesAverage (Ufam t 0) :=
    fun t ht => preservesAverage_of_killsAverage (b := T + 1) hprop hTavg' ht
  refine ⟨{
    Φ := Φ
    Tfam := Tfam
    Ufam := Ufam
    frame := hframe
    T_continuous := hTcont
    propagator := hprop
    fixesConstants := hfix
    adjoint_fixesConstants := fun t ht =>
      fixesConstants_adjoint_of_preservesAverage (havg t ht)
    preserves_average := havg
    adjoint_preserves_average := fun t ht =>
      adjoint_preservesAverage_of_fixesConstants (hfix t ht) }⟩

/-- Convert uniform `ℝ≥0∞` row/column bounds for a measurable kernel into the
`IsSchurKernel` interface (finite `ℝ≥0` constants). -/
lemma fc_isSchurKernel_of_bounds {μ : Measure Phase} {K : Phase → Phase → ℝ}
    (hKm : Measurable (Function.uncurry K))
    {Cr Cc : ℝ≥0∞} (hCr : Cr ≠ ⊤) (hCc : Cc ≠ ⊤)
    (hrow : ∀ z : Phase, ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ Cr)
    (hcol : ∀ z' : Phase, ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ Cc) :
    IsSchurKernel μ K := by
  refine ⟨hKm, ⟨Cr.toNNReal, Filter.Eventually.of_forall fun z => ?_⟩,
    ⟨Cc.toNNReal, Filter.Eventually.of_forall fun z' => ?_⟩⟩
  · exact (hrow z).trans (by rw [ENNReal.coe_toNNReal hCr])
  · exact (hcol z').trans (by rw [ENNReal.coe_toNNReal hCc])

/-- The symmetrised kernel `b_s = T_s + T_s^*` of a separately centred kernel
with integrable sections is separately centred. -/
lemma fc_symmetrisedKernel_separatelyCentred {μ : Measure Phase}
    {K : Phase → Phase → ℝ} (hK : IsSeparatelyCentredKernel μ K)
    (hIntRow : ∀ z : Phase, Integrable (fun z' : Phase => K z z') μ)
    (hIntCol : ∀ z' : Phase, Integrable (fun z : Phase => K z z') μ) :
    IsSeparatelyCentredKernel μ (symmetrisedKernel K) := by
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · have h1 := hIntRow z
    have h2 : Integrable (fun z' : Phase => K z' z) μ := hIntCol z
    change ∫ z', (K z z' + K z' z) ∂μ = 0
    rw [integral_add h1 h2, hK.1 z, hK.2 z, add_zero]
  · have h1 : Integrable (fun z : Phase => K z z') μ := hIntCol z'
    have h2 : Integrable (fun z : Phase => K z' z) μ := hIntRow z'
    change ∫ z, (K z z' + K z' z) ∂μ = 0
    rw [integral_add h1 h2, hK.2 z', hK.1 z', add_zero]

/-- The kernel family `b_s` of `T_s + T_s^*` is separately centred at each
time when `K_s` is, with integrable sections. -/
lemma fc_bKernel_separatelyCentred {μ : Measure Phase}
    {K : ℝ → Phase → Phase → ℝ} {s : ℝ}
    (hK : IsSeparatelyCentredKernel μ (K s))
    (hIntRow : ∀ z : Phase, Integrable (fun z' : Phase => K s z z') μ)
    (hIntCol : ∀ z' : Phase, Integrable (fun z : Phase => K s z z') μ) :
    IsSeparatelyCentredKernel μ (bKernel K s) :=
  fc_symmetrisedKernel_separatelyCentred hK hIntRow hIntCol

/-- On the flat-profile propagator, the covariance defect `A_t = U_t^* U_t - I`
kills constants. -/
theorem flat_A_t_killsConstants (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ)
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    {Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hprop : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f Φ) Tfam Ufam)
    (hschur : ∀ t ∈ profileTimeInterval T,
      IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    KillsConstants (A_t Ufam t) := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  obtain ⟨hfix, hadj, -, -⟩ :=
    flat_constant_average_action hf hα hframe Tfam Ufam hTcont hprop hschur ht
  exact A_t_killsConstants (U := Ufam) t hfix hadj

/-- On the flat-profile propagator, `Σ_t = U_t U_t^*` fixes constants. -/
theorem flat_Sigma_t_fixesConstants (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ)
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    {Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hprop : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f Φ) Tfam Ufam)
    (hschur : ∀ t ∈ profileTimeInterval T,
      IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    FixesConstants (Sigma_t Ufam t) := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  obtain ⟨hfix, hadj, -, -⟩ :=
    flat_constant_average_action hf hα hframe Tfam Ufam hTcont hprop hschur ht
  exact Sigma_t_fixesConstants (U := Ufam) t hfix hadj

/-! ## Measurability and decay of the velocity score and linearised kernel -/

/-- The velocity score is the Riesz vector of the restricted velocity
derivative divided by `f_t` on `{f_t ≠ 0}` (and `0` on the zero set). -/
lemma fc_score_functional (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    velocityScore f t z =
      if f t z = 0 then 0 else
        (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  by_cases hz : f t z = 0
  · simp [velocityScore, hz]
  · simp only [hz, ite_false]
    apply ext_inner_right ℝ
    intro w
    have h := fc_score_inner hf ht z w
    have hL : ⟪(InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)), w⟫_ℝ =
        fderiv ℝ (f t) z (0, w) := by
      rw [InnerProductSpace.toDual_symm_apply]
      rfl
    rw [inner_smul_left, hL, ← h]
    simp [hz]

/-- Measurability of the velocity score for a flat profile. -/
lemma fc_score_measurable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => velocityScore f t z) := by
  have hfmeas : Measurable (fun z : Phase => f t z) :=
    (hf.schwartz.contDiff t ht).continuous.measurable
  have hLmeas : Measurable (fun z : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos))) := by
    have hDcont : Continuous (fderiv ℝ (f t)) :=
      (hf.schwartz.contDiff t ht).continuous_fderiv (by simp)
    have hcomp : Continuous (fun z : Phase =>
        (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
      Continuous.clm_comp (g := fun z : Phase => fderiv ℝ (f t) z)
        (f := fun _ : Phase => ContinuousLinearMap.inr ℝ Pos Pos)
        hDcont continuous_const
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hcomp |>.measurable
  have heq : (fun z : Phase => velocityScore f t z) =
      fun z => if f t z = 0 then (0 : Pos) else
        (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
          ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    funext fun z => fc_score_functional hf ht z
  rw [heq]
  exact Measurable.ite (hfmeas (measurableSet_singleton 0)) measurable_const
    (hfmeas.inv.smul hLmeas)

/-- `f_t` times the velocity score is bounded by the Schwartz decay of the
phase derivative: `f_t(z) ‖ψ_t(z)‖ ≤ C ⟨z⟩^{-8}`. -/
lemma fc_f_mul_score_le (hf : FlatProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * ‖velocityScore f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := fc_schwartz_decay_fderiv hf.schwartz
  have hjb0 : ∀ z : Phase, 0 ≤ japaneseBracket z ^ (-(8 : ℝ)) := fun z =>
    Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _
  refine ⟨C, hC0, fun t ht z => ?_⟩
  by_cases hz : f t z = 0
  · rw [hz, zero_mul]
    exact mul_nonneg hC0 (hjb0 z)
  · have hpos : 0 < f t z := lt_of_le_of_ne (hf.nonnegative t ht z) (Ne.symm hz)
    by_cases hψ : ‖velocityScore f t z‖ = 0
    · rw [hψ, mul_zero]
      exact mul_nonneg hC0 (hjb0 z)
    · have hψpos : 0 < ‖velocityScore f t z‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hψ)
      have hinner := fc_score_inner hf ht z (velocityScore f t z)
      rw [real_inner_self_eq_norm_sq] at hinner
      have hop := (fderiv ℝ (f t) z).le_opNorm (0, velocityScore f t z)
      have hnorm : ‖((0 : Pos), velocityScore f t z)‖ = ‖velocityScore f t z‖ := by
        simp [Prod.norm_def]
      have hL : |fderiv ℝ (f t) z (0, velocityScore f t z)| ≤
          ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := by
        have h := hop
        rw [hnorm] at h
        rwa [Real.norm_eq_abs] at h
      have hle : (f t z * ‖velocityScore f t z‖) * ‖velocityScore f t z‖ ≤
          ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := by
        calc (f t z * ‖velocityScore f t z‖) * ‖velocityScore f t z‖
            = f t z * ‖velocityScore f t z‖ ^ 2 := by ring
          _ = fderiv ℝ (f t) z (0, velocityScore f t z) := hinner
          _ ≤ |fderiv ℝ (f t) z (0, velocityScore f t z)| := le_abs_self _
          _ ≤ ‖fderiv ℝ (f t) z‖ * ‖velocityScore f t z‖ := hL
      have hcancel : f t z * ‖velocityScore f t z‖ ≤ ‖fderiv ℝ (f t) z‖ :=
        (mul_le_mul_iff_of_pos_right hψpos).mp hle
      exact hcancel.trans (hC t ht z)

/-- Integrability of the Riesz kernel on the unit ball (locally integrable at
the origin for `1 < α < 3`). -/
lemma fc_ball_kernel_integrable (hα : IsRieszExponent α) :
    IntegrableOn (fun u : Pos => ‖rieszKernel α u‖) (Metric.ball (0 : Pos) 1)
      (volume : Measure Pos) := by
  have hwK : Integrable (fun u : Pos => ‖rieszKernel α u‖ * (1 + ‖u‖) ^ (-(4 : ℝ)))
      (volume : Measure Pos) := by
    simpa using pr_kernel_weight_integrable hα (0 : Pos)
  have hbound : Integrable (fun u : Pos =>
      16 * (‖rieszKernel α u‖ * (1 + ‖u‖) ^ (-(4 : ℝ)))) (volume : Measure Pos) :=
    hwK.const_mul 16
  rw [← integrable_indicator_iff measurableSet_ball]
  refine hbound.mono' ?_ ?_
  · exact ((pr_rieszKernel_measurable α).norm.indicator measurableSet_ball).aestronglyMeasurable
  · filter_upwards with u
    by_cases hu : u ∈ Metric.ball (0 : Pos) 1
    · rw [Set.indicator_of_mem hu]
      have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hle : 1 + ‖u‖ ≤ 2 := by linarith
      have hpow : (2 : ℝ) ^ (-(4 : ℝ)) ≤ (1 + ‖u‖) ^ (-(4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
      have h2 : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
        norm_num [Real.rpow_neg]
      have h16 : (1 : ℝ) ≤ 16 * (1 + ‖u‖) ^ (-(4 : ℝ)) := by
        have : (1 / 16 : ℝ) ≤ (1 + ‖u‖) ^ (-(4 : ℝ)) := by rwa [← h2]
        linarith
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖rieszKernel α u‖ = ‖rieszKernel α u‖ * 1 := by ring
        _ ≤ ‖rieszKernel α u‖ * (16 * (1 + ‖u‖) ^ (-(4 : ℝ))) :=
            mul_le_mul_of_nonneg_left h16 (norm_nonneg _)
        _ = 16 * (‖rieszKernel α u‖ * (1 + ‖u‖) ^ (-(4 : ℝ))) := by ring
    · rw [Set.indicator_of_notMem hu]
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_nonneg (by norm_num)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by positivity) _))

/-- The Schwartz weight `⟨(x,v)⟩^{-8}` is dominated by the velocity weight
`(1 + ‖v‖^2)^{-4}`. -/
lemma fc_jb_le_velocity_weight (x v : Pos) :
    japaneseBracket ((x, v) : Phase) ^ (-(8 : ℝ)) ≤
      (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) := by
  rw [fc_jb_rpow_neg_eight]
  exact one_add_phaseNormSq_rpow_neg_le_velocity x v (p := 4)

/-- Uniform weighted `L¹` bound for the Riesz kernel against the Schwartz
weight `⟨(x,v)⟩^{-8}`:
`∫⁻ y, ofReal (⟨y⟩^{-8} ‖K(y_1 - w)‖) ≤ ofReal C` uniformly in `w`. -/
lemma fc_jb_weighted_riesz_lintegral_bound (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Pos,
      ∫⁻ y : Phase, ENNReal.ofReal
          (japaneseBracket y ^ (-(8 : ℝ)) * ‖rieszKernel α (y.1 - w)‖)
        ∂(volume : Measure Phase) ≤ ENNReal.ofReal C := by
  classical
  have hψI : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
      (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 4) (by norm_num)
  let Jψ : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))
  have hJψ0 : 0 ≤ Jψ := integral_nonneg fun v => Real.rpow_nonneg (by positivity) _
  have hKI := fc_ball_kernel_integrable hα
  let JK : ℝ := ∫ u in Metric.ball (0 : Pos) 1, ‖rieszKernel α u‖
  have hJK0 : 0 ≤ JK := integral_nonneg fun u => norm_nonneg _
  have hφI : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
      (volume : Measure Phase) := by
    simpa using pr_jb_rpow_integrable (r := 8) (by norm_num)
  let Jp : ℝ := ∫ y : Phase, japaneseBracket y ^ (-(8 : ℝ))
  have hJp0 : 0 ≤ Jp :=
    integral_nonneg fun y => Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le y)) _
  have hφm : Measurable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ))) := by
    have hc : Continuous fun y : Phase => japaneseBracket y := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact (hc.measurable.pow_const (-(8 : ℝ)))
  have hKE : Measurable (fun x : Pos => ENNReal.ofReal ‖rieszKernel α x‖) :=
    (pr_rieszKernel_measurable α).norm.ennreal_ofReal
  have hψE : Measurable (fun v : Pos =>
      ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))) := by
    have hc : Measurable fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) :=
      (measurable_const.add (measurable_norm.pow_const 2)).pow_const (-(4 : ℝ))
    exact hc.ennreal_ofReal
  -- real-to-lintegral identities
  have hJψE : ENNReal.ofReal Jψ =
      ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
    ofReal_integral_eq_lintegral_ofReal hψI
      (Filter.Eventually.of_forall fun v => Real.rpow_nonneg (by positivity) _)
  have hJpE : ENNReal.ofReal Jp =
      ∫⁻ y : Phase, ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)))
        ∂(volume : Measure Phase) :=
    ofReal_integral_eq_lintegral_ofReal hφI
      (Filter.Eventually.of_forall fun y =>
        Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le y)) _)
  have hJKE : ENNReal.ofReal JK =
      ∫⁻ u in Metric.ball (0 : Pos) 1, ENNReal.ofReal ‖rieszKernel α u‖
        ∂(volume : Measure Pos) := by
    simpa [JK] using (ofReal_integral_eq_lintegral_ofReal hKI
      (Filter.Eventually.of_forall fun u => norm_nonneg _
        : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : Pos) 1)] fun u => ‖rieszKernel α u‖))
  refine ⟨Jψ * JK + Jp, by positivity, fun w => ?_⟩
  set B : Set Pos := Metric.ball w 1 with hBdef
  have hB : MeasurableSet B := measurableSet_ball
  set N : Set Phase := (fun y : Phase => y.1) ⁻¹' B with hNdef
  have hN : MeasurableSet N := measurable_fst hB
  let fE : Phase → ENNReal := fun y =>
    ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)) * ‖rieszKernel α (y.1 - w)‖)
  have hsplit := lintegral_add_compl (μ := (volume : Measure Phase)) fE hN
  rw [← hsplit]
  have hnear : ∫⁻ y in N, fE y ≤ ENNReal.ofReal (Jψ * JK) := by
    let g : Phase → ENNReal := fun y =>
      ENNReal.ofReal ((1 + ‖y.2‖ ^ 2) ^ (-(4 : ℝ)) *
        ‖rieszKernel α (y.1 - w)‖)
    have hgm : Measurable g := by
      have h1 : Measurable (fun y : Phase => (1 + ‖y.2‖ ^ 2) ^ (-(4 : ℝ))) :=
        (measurable_const.add (measurable_norm.comp measurable_snd |>.pow_const 2)).pow_const
          (-(4 : ℝ))
      have h2 : Measurable (fun y : Phase => ‖rieszKernel α (y.1 - w)‖) :=
        ((pr_rieszKernel_measurable α).norm.comp
          (measurable_fst.sub measurable_const))
      exact (h1.mul h2).ennreal_ofReal
    have hstep1 : ∫⁻ y in N, fE y ≤ ∫⁻ y in N, g y := by
      refine setLIntegral_mono' hN (fun y hy => ?_)
      apply ENNReal.ofReal_le_ofReal
      have hφle : japaneseBracket y ^ (-(8 : ℝ)) ≤
          (1 + ‖y.2‖ ^ 2) ^ (-(4 : ℝ)) := by
        have h := fc_jb_le_velocity_weight y.1 y.2
        simpa using h
      exact mul_le_mul_of_nonneg_right hφle (norm_nonneg _)
    have hstep2 : ∫⁻ y in N, g y =
        ∫⁻ y : Phase, N.indicator g y ∂(volume : Measure Phase) :=
      (lintegral_indicator (μ := (volume : Measure Phase)) hN g).symm
    have hprod : ∫⁻ y : Phase, N.indicator g y ∂(volume : Measure Phase) =
        ∫⁻ x : Pos, ∫⁻ v : Pos, N.indicator g (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod _ (hgm.indicator hN).aemeasurable
    have hprod_inner : ∀ x : Pos,
        ∫⁻ v : Pos, N.indicator g (x, v) ∂(volume : Measure Pos) =
          if x ∈ B then ENNReal.ofReal ‖rieszKernel α (x - w)‖ *
            (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
              ∂(volume : Measure Pos))
          else 0 := by
      intro x
      by_cases hx : x ∈ B
      · have hfun : (fun v : Pos => N.indicator g (x, v)) =
            fun v => ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) *
              ‖rieszKernel α (x - w)‖) := by
          funext v
          have hmem : ((x, v) : Phase) ∈ N := hx
          rw [Set.indicator_of_mem hmem]
        rw [hfun]
        simp only [hx, ↓reduceIte]
        have hcongr : ∀ v : Pos,
            ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)) *
              ‖rieszKernel α (x - w)‖) =
            ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ))) *
              ENNReal.ofReal ‖rieszKernel α (x - w)‖ := by
          intro v
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        simp_rw [hcongr]
        rw [lintegral_mul_const'' (μ := (volume : Measure Pos)) _ hψE.aemeasurable]
        ring
      · have hzero : (fun v : Pos => N.indicator g (x, v)) = fun _ => 0 := by
          funext v
          have hmem : ((x, v) : Phase) ∉ N := hx
          rw [Set.indicator_of_notMem hmem]
        rw [hzero, lintegral_zero]
        simp only [hx, ↓reduceIte]
    have houter1 : ∫⁻ x : Pos, (∫⁻ v : Pos, N.indicator g (x, v)
          ∂(volume : Measure Pos)) ∂(volume : Measure Pos) =
        ∫⁻ x : Pos, if x ∈ B then ENNReal.ofReal ‖rieszKernel α (x - w)‖ *
            (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
              ∂(volume : Measure Pos))
          else 0 ∂(volume : Measure Pos) :=
      lintegral_congr (μ := (volume : Measure Pos)) hprod_inner
    have houter2 : ∫⁻ x : Pos,
        (if x ∈ B then ENNReal.ofReal ‖rieszKernel α (x - w)‖ *
            (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
              ∂(volume : Measure Pos))
          else 0) ∂(volume : Measure Pos) =
        (∫⁻ x in B, ENNReal.ofReal ‖rieszKernel α (x - w)‖
          ∂(volume : Measure Pos)) *
          (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
            ∂(volume : Measure Pos)) := by
      have hFmeas : Measurable (fun x : Pos => ENNReal.ofReal ‖rieszKernel α (x - w)‖) :=
        ((pr_rieszKernel_measurable α).norm.comp
          (measurable_id.sub_const w)).ennreal_ofReal
      have heq : (fun x : Pos =>
          if x ∈ B then ENNReal.ofReal ‖rieszKernel α (x - w)‖ *
            (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
              ∂(volume : Measure Pos))
          else 0) =
          fun x : Pos => (B.indicator
            (fun x : Pos => ENNReal.ofReal ‖rieszKernel α (x - w)‖) x) *
            (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
              ∂(volume : Measure Pos)) := by
        funext x
        by_cases hx : x ∈ B
        · simp only [hx, ↓reduceIte, Set.indicator_of_mem hx]
        · simp only [hx, ↓reduceIte, Set.indicator_of_notMem hx, zero_mul]
      rw [heq,
        lintegral_mul_const'' (μ := (volume : Measure Pos)) _
          (hFmeas.indicator hB).aemeasurable,
        lintegral_indicator (μ := (volume : Measure Pos)) hB]
    have htrans : ∫⁻ x in B, ENNReal.ofReal ‖rieszKernel α (x - w)‖
        ∂(volume : Measure Pos) = ENNReal.ofReal JK := by
      let gsub : Pos → Pos := fun x => w - x
      have hmp : MeasurePreserving gsub (volume : Measure Pos) (volume : Measure Pos) :=
        Measure.measurePreserving_sub_left (volume : Measure Pos) w
      have hemb : MeasurableEmbedding gsub := (Homeomorph.subLeft w).measurableEmbedding
      have hpre : gsub ⁻¹' Metric.ball (0 : Pos) 1 = B := by
        ext x
        simp [gsub, hBdef, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      have hlin := hmp.setLIntegral_comp_preimage_emb hemb
        (f := fun u : Pos => ENNReal.ofReal ‖rieszKernel α u‖)
        (s := Metric.ball (0 : Pos) 1)
      rw [hpre] at hlin
      calc ∫⁻ x in B, ENNReal.ofReal ‖rieszKernel α (x - w)‖
            ∂(volume : Measure Pos)
          = ∫⁻ x in B, ENNReal.ofReal ‖rieszKernel α (w - x)‖
              ∂(volume : Measure Pos) := by
            refine setLIntegral_congr_fun hB (fun x _ => ?_)
            have hneg : x - w = -(w - x) := by abel
            rw [hneg, rieszKernel_neg, norm_neg]
        _ = ∫⁻ x in B, ENNReal.ofReal ‖rieszKernel α (gsub x)‖
              ∂(volume : Measure Pos) := rfl
        _ = ENNReal.ofReal JK := hlin.trans hJKE.symm
    have hboundEq : ∫⁻ y in N, g y =
        ENNReal.ofReal Jψ * ENNReal.ofReal JK := by
      calc ∫⁻ y in N, g y
          = ∫⁻ y : Phase, N.indicator g y ∂(volume : Measure Phase) := hstep2
        _ = ∫⁻ x : Pos, ∫⁻ v : Pos, N.indicator g (x, v)
              ∂(volume : Measure Pos) ∂(volume : Measure Pos) := hprod
        _ = ∫⁻ x : Pos,
              (if x ∈ B then ENNReal.ofReal ‖rieszKernel α (x - w)‖ *
                  (∫⁻ v : Pos,
                    ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
                      ∂(volume : Measure Pos))
                else 0) ∂(volume : Measure Pos) := houter1
        _ = (∫⁻ x in B, ENNReal.ofReal ‖rieszKernel α (x - w)‖
              ∂(volume : Measure Pos)) *
              (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖ ^ 2) ^ (-(4 : ℝ)))
                ∂(volume : Measure Pos)) := houter2
        _ = ENNReal.ofReal Jψ * ENNReal.ofReal JK := by
            rw [htrans, ← hJψE]
            exact mul_comm _ _
    have hbound : ∫⁻ y in N, g y ≤ ENNReal.ofReal Jψ * ENNReal.ofReal JK :=
      le_of_eq hboundEq
    calc ∫⁻ y in N, fE y
        ≤ ∫⁻ y in N, g y := hstep1
      _ ≤ ENNReal.ofReal Jψ * ENNReal.ofReal JK := hbound
      _ = ENNReal.ofReal (Jψ * JK) :=
          (ENNReal.ofReal_mul hJψ0).symm
  have hfar : ∫⁻ y in Nᶜ, fE y ≤ ENNReal.ofReal Jp := by
    have hle : ∫⁻ y in Nᶜ, fE y ≤
        ∫⁻ y in Nᶜ, ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)))
          ∂(volume : Measure Phase) := by
      refine setLIntegral_mono' hN.compl (fun y hy => ?_)
      apply ENNReal.ofReal_le_ofReal
      have hyB : y.1 ∉ B := hy
      have hge : 1 ≤ ‖y.1 - w‖ := by
        by_contra hcon
        push Not at hcon
        exact hyB (by simpa [hBdef, Metric.mem_ball, dist_eq_norm] using hcon)
      have hK1 : ‖rieszKernel α (y.1 - w)‖ ≤ 1 := by
        calc ‖rieszKernel α (y.1 - w)‖ ≤ ‖y.1 - w‖ ^ (-α) := pr_norm_riesz_le hα _
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith [hα.1])
      have hφ0 : 0 ≤ japaneseBracket y ^ (-(8 : ℝ)) :=
        Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le y)) _
      calc japaneseBracket y ^ (-(8 : ℝ)) * ‖rieszKernel α (y.1 - w)‖
          ≤ japaneseBracket y ^ (-(8 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hK1 hφ0
        _ = japaneseBracket y ^ (-(8 : ℝ)) := mul_one _
    calc ∫⁻ y in Nᶜ, fE y
        ≤ ∫⁻ y in Nᶜ, ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)))
            ∂(volume : Measure Phase) := hle
      _ ≤ ∫⁻ y : Phase, ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)))
            ∂(volume : Measure Phase) :=
          setLIntegral_le_lintegral (μ := (volume : Measure Phase)) Nᶜ _
      _ = ENNReal.ofReal Jp := hJpE.symm
  calc (∫⁻ y in N, fE y) + (∫⁻ y in Nᶜ, fE y)
      ≤ ENNReal.ofReal (Jψ * JK) + ENNReal.ofReal Jp := add_le_add hnear hfar
    _ = ENNReal.ofReal (Jψ * JK + Jp) :=
        (ENNReal.ofReal_add (by positivity) hJp0).symm

/-- Measurability of the physical linearised kernel `(y,y') ↦ ⟪ψ_t(y), K(y_1-y'_1)-E_t(y_1)⟫`
for a flat profile. -/
lemma fc_linearisedKernel_measurable (hf : FlatProfile α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (linearisedKernel α f t)) := by
  have hψ := fc_score_measurable hf ht
  have hKfield : Measurable (fun p : Phase × Phase =>
      rieszKernel α (p.1.1 - p.2.1) - rieszField α f t p.1.1) := by
    have hK : Measurable (fun p : Phase × Phase =>
        rieszKernel α (p.1.1 - p.2.1)) :=
      (pr_rieszKernel_measurable α).comp
        ((measurable_fst.comp measurable_fst).sub
          (measurable_fst.comp measurable_snd))
    have hE : Measurable (fun p : Phase × Phase => rieszField α f t p.1.1) :=
      (fc_field_measurable hf ht).comp (measurable_fst.comp measurable_fst)
    exact hK.sub hE
  have hcomp : Measurable (fun p : Phase × Phase =>
      ⟪velocityScore f t p.1,
        rieszKernel α (p.1.1 - p.2.1) - rieszField α f t p.1.1⟫_ℝ) :=
    Measurable.inner (hψ.comp measurable_fst) hKfield
  unfold Function.uncurry linearisedKernel linearisedForceKernel position
  exact hcomp

/-- Uniform bound of the `L¹(μ_t)`-norm (in the first variable) of the
physical linearised kernel, uniformly in the second variable. -/
lemma fc_linearisedKernel_lintegral_bound (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ y' : Phase,
      ∫⁻ y : Phase, ‖linearisedKernel α f t y y'‖ₑ ∂(vlasovMeasure f t)
        ≤ ENNReal.ofReal C := by
  obtain ⟨CE, hCE0, hCE⟩ := fc_field_bounded hf hα hframe
  obtain ⟨Cψ, hCψ0, hCψ⟩ := fc_f_mul_score_le hf
  obtain ⟨CK, hCK0, hCK⟩ := fc_jb_weighted_riesz_lintegral_bound hα
  have hφI : Integrable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ)))
      (volume : Measure Phase) := by
    simpa using pr_jb_rpow_integrable (r := 8) (by norm_num)
  let Jp : ℝ := ∫ y : Phase, japaneseBracket y ^ (-(8 : ℝ))
  have hJp0 : 0 ≤ Jp :=
    integral_nonneg fun y => Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le y)) _
  have hJpE : ENNReal.ofReal Jp =
      ∫⁻ y : Phase, ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)))
        ∂(volume : Measure Phase) :=
    ofReal_integral_eq_lintegral_ofReal hφI
      (Filter.Eventually.of_forall fun y =>
        Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le y)) _)
  refine ⟨Cψ * (CK + CE * Jp), by positivity, fun t ht y' => ?_⟩
  classical
  have hlinm := fc_linearisedKernel_measurable hf ht
  have hmeasy : Measurable (fun y : Phase => ‖linearisedKernel α f t y y'‖ₑ) :=
    (hlinm.comp (measurable_id.prodMk measurable_const)).eNorm
  have hmeasL : Measurable (fun y : Phase => ENNReal.ofReal
      (japaneseBracket y ^ (-(8 : ℝ)) *
        (‖rieszKernel α (y.1 - y'.1)‖ + CE))) := by
    have hφ : Measurable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ))) := by
      have hc : Continuous fun y : Phase => japaneseBracket y := by
        unfold japaneseBracket phaseNormSq; fun_prop
      exact hc.measurable.pow_const (-(8 : ℝ))
    have hK : Measurable (fun y : Phase => ‖rieszKernel α (y.1 - y'.1)‖) :=
      (pr_rieszKernel_measurable α).norm.comp (measurable_fst.sub measurable_const)
    exact (hφ.mul (hK.add measurable_const)).ennreal_ofReal
  have hLin : ∀ y : Phase,
      ‖linearisedKernel α f t y y'‖ₑ =
        ENNReal.ofReal |linearisedKernel α f t y y'| := fun y =>
    Real.eNorm_eq_ofReal_abs _
  have hpt : ∀ y : Phase,
      ENNReal.ofReal (f t y) * ‖linearisedKernel α f t y y'‖ₑ ≤
        ENNReal.ofReal (Cψ * (japaneseBracket y ^ (-(8 : ℝ)) *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE))) := by
    intro y
    have hLb : |linearisedKernel α f t y y'| ≤
        ‖velocityScore f t y‖ * (‖rieszKernel α (y.1 - y'.1)‖ + CE) := by
      unfold linearisedKernel linearisedForceKernel
      have h1 := norm_inner_le_norm (𝕜 := ℝ) (velocityScore f t y)
        (rieszKernel α (position y - position y') - rieszField α f t (position y))
      have h2 : ‖rieszKernel α (position y - position y') -
            rieszField α f t (position y)‖ ≤
          ‖rieszKernel α (position y - position y')‖ + CE :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (hCE t ht (position y)))
      have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      simpa [Real.norm_eq_abs, position] using h3
    rw [hLin y]
    have hmul : ENNReal.ofReal (f t y) *
        ENNReal.ofReal |linearisedKernel α f t y y'| =
        ENNReal.ofReal (f t y * |linearisedKernel α f t y y'|) :=
      (ENNReal.ofReal_mul (hf.nonnegative t ht y)).symm
    rw [hmul]
    apply ENNReal.ofReal_le_ofReal
    have hA : 0 ≤ ‖rieszKernel α (y.1 - y'.1)‖ + CE :=
      add_nonneg (norm_nonneg _) hCE0
    have h2 : f t y * |linearisedKernel α f t y y'| ≤
        f t y * (‖velocityScore f t y‖ *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE)) :=
      mul_le_mul_of_nonneg_left hLb (hf.nonnegative t ht y)
    have h3 : f t y * (‖velocityScore f t y‖ *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE)) =
        (f t y * ‖velocityScore f t y‖) *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE) := by ring
    have h4 : (f t y * ‖velocityScore f t y‖) *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE) ≤
        (Cψ * japaneseBracket y ^ (-(8 : ℝ))) *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE) :=
      mul_le_mul_of_nonneg_right (hCψ t ht y) hA
    have h5 : (Cψ * japaneseBracket y ^ (-(8 : ℝ))) *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE) =
        Cψ * (japaneseBracket y ^ (-(8 : ℝ)) *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE)) := by ring
    exact h2.trans (h3 ▸ h4.trans (le_of_eq h5))
  have hcompare : ∀ y : Phase,
      ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)) *
        (‖rieszKernel α (y.1 - y'.1)‖ + CE)) =
      ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)) *
          ‖rieszKernel α (y.1 - y'.1)‖) +
        ENNReal.ofReal (CE * japaneseBracket y ^ (-(8 : ℝ))) := by
    intro y
    have hφ0 : 0 ≤ japaneseBracket y ^ (-(8 : ℝ)) :=
      Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le y)) _
    rw [← ENNReal.ofReal_add (mul_nonneg hφ0 (norm_nonneg _))
        (mul_nonneg hCE0 hφ0)]
    congr 1
    ring
  have hφm2 : Measurable (fun y : Phase => japaneseBracket y ^ (-(8 : ℝ))) := by
    have hc : Continuous fun y : Phase => japaneseBracket y := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.measurable.pow_const (-(8 : ℝ))
  have hKm2 : Measurable (fun y : Phase =>
      ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)) *
        ‖rieszKernel α (y.1 - y'.1)‖)) :=
    (hφm2.mul ((pr_rieszKernel_measurable α).norm.comp
      (measurable_fst.sub measurable_const))).ennreal_ofReal
  have hCEmeas : Measurable (fun y : Phase =>
      ENNReal.ofReal (CE * japaneseBracket y ^ (-(8 : ℝ)))) :=
    (measurable_const.mul hφm2).ennreal_ofReal
  have hInner : ∫⁻ y : Phase, ENNReal.ofReal
        (japaneseBracket y ^ (-(8 : ℝ)) *
          (‖rieszKernel α (y.1 - y'.1)‖ + CE)) ∂(volume : Measure Phase) ≤
      ENNReal.ofReal CK + ENNReal.ofReal (CE * Jp) := by
    calc ∫⁻ y : Phase, ENNReal.ofReal
          (japaneseBracket y ^ (-(8 : ℝ)) *
            (‖rieszKernel α (y.1 - y'.1)‖ + CE)) ∂(volume : Measure Phase)
        = ∫⁻ y : Phase,
            (ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)) *
              ‖rieszKernel α (y.1 - y'.1)‖) +
             ENNReal.ofReal (CE * japaneseBracket y ^ (-(8 : ℝ))))
            ∂(volume : Measure Phase) := lintegral_congr hcompare
      _ = (∫⁻ y : Phase, ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)) *
              ‖rieszKernel α (y.1 - y'.1)‖) ∂(volume : Measure Phase)) +
            (∫⁻ y : Phase,
              ENNReal.ofReal (CE * japaneseBracket y ^ (-(8 : ℝ)))
                ∂(volume : Measure Phase)) :=
          lintegral_add_left hKm2 _
      _ ≤ ENNReal.ofReal CK +
            ENNReal.ofReal (CE * Jp) := by
          refine add_le_add (hCK y'.1) ?_
          have hconst : ∫⁻ y : Phase,
              ENNReal.ofReal (CE * japaneseBracket y ^ (-(8 : ℝ)))
                ∂(volume : Measure Phase) =
              ENNReal.ofReal CE *
                ∫⁻ y : Phase,
                  ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)))
                    ∂(volume : Measure Phase) := by
            have hcongr : (fun y : Phase =>
                ENNReal.ofReal (CE * japaneseBracket y ^ (-(8 : ℝ)))) =
                fun y => ENNReal.ofReal CE *
                  ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ))) := by
              funext y
              rw [ENNReal.ofReal_mul hCE0]
            rw [hcongr, lintegral_const_mul _ (hφm2.ennreal_ofReal)]
          rw [hconst, ← hJpE, ← ENNReal.ofReal_mul hCE0]
  calc ∫⁻ y : Phase, ‖linearisedKernel α f t y y'‖ₑ
        ∂(vlasovMeasure f t)
      = ∫⁻ y : Phase, ENNReal.ofReal (f t y) *
          ‖linearisedKernel α f t y y'‖ₑ ∂(volume : Measure Phase) := by
          unfold vlasovMeasure
          rw [lintegral_withDensity_eq_lintegral_mul _ (fc_density_measurable hf ht) hmeasy]
          refine lintegral_congr fun y => ?_
          rw [Pi.mul_apply, mul_comm]
    _ ≤ ∫⁻ y : Phase, ENNReal.ofReal (Cψ *
          (japaneseBracket y ^ (-(8 : ℝ)) *
            (‖rieszKernel α (y.1 - y'.1)‖ + CE))) ∂(volume : Measure Phase) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal Cψ * ∫⁻ y : Phase, ENNReal.ofReal
          (japaneseBracket y ^ (-(8 : ℝ)) *
            (‖rieszKernel α (y.1 - y'.1)‖ + CE)) ∂(volume : Measure Phase) := by
        have hcongr : (fun y : Phase => ENNReal.ofReal (Cψ *
            (japaneseBracket y ^ (-(8 : ℝ)) *
              (‖rieszKernel α (y.1 - y'.1)‖ + CE)))) =
            fun y => ENNReal.ofReal Cψ *
              ENNReal.ofReal (japaneseBracket y ^ (-(8 : ℝ)) *
                (‖rieszKernel α (y.1 - y'.1)‖ + CE)) := by
          funext y; rw [ENNReal.ofReal_mul hCψ0]
        rw [hcongr, lintegral_const_mul _ hmeasL]
    _ ≤ ENNReal.ofReal Cψ * (ENNReal.ofReal CK +
          ENNReal.ofReal (CE * Jp)) := by
        gcongr
    _ = ENNReal.ofReal (Cψ * (CK + CE * Jp)) := by
        rw [← ENNReal.ofReal_add hCK0 (mul_nonneg hCE0 hJp0),
          ← ENNReal.ofReal_mul hCψ0]

/-- Product integrability of `linearisedKernel t y y' * g(Φ_{0,t} y')` with
respect to `μ_t ⊗ μ_t`, without any Schur bound: the `L¹(μ_t)` bound of the
kernel in the first variable is uniform in the second variable. -/
lemma fc_linKernel_prod_integrable (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    Integrable (fun p : Phase × Phase =>
      linearisedKernel α f t p.1 p.2 *
        (g : Phase → ℝ) (Φ 0 t p.2))
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
  classical
  let μt := vlasovMeasure f t
  let μ0 := vlasovMeasure f 0
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  have hmpb := hframe.pushes_measure_backward t ht
  have hK_aesm : AEStronglyMeasurable
      (Function.uncurry (linearisedKernel α f t)) (μt.prod μt) :=
    (fc_linearisedKernel_measurable hf ht).aestronglyMeasurable
  have hg_comp : AEStronglyMeasurable (fun y : Phase => (g : Phase → ℝ) (Φ 0 t y)) μt :=
    (Lp.aestronglyMeasurable g).comp_measurePreserving hmpb
  have hg_snd : AEStronglyMeasurable (fun p : Phase × Phase =>
      (g : Phase → ℝ) (Φ 0 t p.2)) (μt.prod μt) :=
    hg_comp.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hF_aesm : AEStronglyMeasurable (fun p : Phase × Phase =>
      linearisedKernel α f t p.1 p.2 *
        (g : Phase → ℝ) (Φ 0 t p.2)) (μt.prod μt) :=
    hK_aesm.mul hg_snd
  refine ⟨hF_aesm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  obtain ⟨C, hC0, hC⟩ := fc_linearisedKernel_lintegral_bound hf hα hframe
  have hF_norm : (fun p : Phase × Phase =>
      ‖linearisedKernel α f t p.1 p.2 *
        (g : Phase → ℝ) (Φ 0 t p.2)‖ₑ) =
      fun p => ‖linearisedKernel α f t p.1 p.2‖ₑ *
        ‖(g : Phase → ℝ) (Φ 0 t p.2)‖ₑ := by
    funext p
    exact eNorm_mul _ _
  rw [hF_norm]
  have hmeas_integrand : AEMeasurable
      (fun p : Phase × Phase =>
        ‖linearisedKernel α f t p.1 p.2‖ₑ *
          ‖(g : Phase → ℝ) (Φ 0 t p.2)‖ₑ) (μt.prod μt) :=
    (hK_aesm.eNorm).mul (hg_snd.eNorm)
  rw [lintegral_prod_symm _ hmeas_integrand]
  have hInnerEq : ∀ y' : Phase,
      ∫⁻ y : Phase, ‖linearisedKernel α f t y y'‖ₑ *
          ‖(g : Phase → ℝ) (Φ 0 t y')‖ₑ ∂μt =
      (∫⁻ y : Phase, ‖linearisedKernel α f t y y'‖ₑ ∂μt) *
          ‖(g : Phase → ℝ) (Φ 0 t y')‖ₑ := by
    intro y'
    have hmy : Measurable (fun y : Phase => ‖linearisedKernel α f t y y'‖ₑ) :=
      ((fc_linearisedKernel_measurable hf ht).comp
        (measurable_id.prodMk measurable_const)).eNorm
    exact lintegral_mul_const _ hmy
  calc ∫⁻ y' : Phase, ∫⁻ y : Phase,
          ‖linearisedKernel α f t y y'‖ₑ *
            ‖(g : Phase → ℝ) (Φ 0 t y')‖ₑ ∂μt ∂μt
      = ∫⁻ y' : Phase, (∫⁻ y : Phase,
          ‖linearisedKernel α f t y y'‖ₑ ∂μt) *
          ‖(g : Phase → ℝ) (Φ 0 t y')‖ₑ ∂μt :=
        lintegral_congr hInnerEq
    _ ≤ ∫⁻ y' : Phase, ENNReal.ofReal C *
          ‖(g : Phase → ℝ) (Φ 0 t y')‖ₑ ∂μt := by
        refine lintegral_mono fun y' => ?_
        gcongr
        exact hC t ht y'
    _ = ENNReal.ofReal C * ∫⁻ y' : Phase,
          ‖(g : Phase → ℝ) (Φ 0 t y')‖ₑ ∂μt := by
        rw [lintegral_const_mul'' _ hg_comp.eNorm]
    _ = ENNReal.ofReal C * ∫⁻ z : Phase,
          ‖(g : Phase → ℝ) z‖ₑ ∂μ0 := by
        rw [hmpb.lintegral_comp' (Lp.aestronglyMeasurable g).eNorm]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have hg_int : Integrable (g : Phase → ℝ) μ0 :=
          (Lp.memLp g).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        exact hg_int.hasFiniteIntegral

/-- The flat pulled-back generator kills averages, without any Schur bound:
if `T` represents `pulledBackKernel α f Φ t`, then `∫ (T g) dμ₀ = 0` for
every `g ∈ L²(μ₀)`.  The proof pushes the outer integral to `μ_t`, uses the
frame to rewrite the inner integral as `∫ linearisedKernel t y y' g(Φ_{0,t} y')`,
applies Fubini using `fc_linKernel_prod_integrable`, and uses the column
centring of `linearisedKernel`. -/
lemma fc_Tfam_killsAverage (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : RepresentsIntegralOperator (pulledBackKernel α f Φ t) (Tfam t))
    (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    ∫ z : Phase, (Tfam t g : Phase → ℝ) z ∂(vlasovMeasure f 0) = 0 := by
  classical
  let μ0 := vlasovMeasure f 0
  let μt := vlasovMeasure f t
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := fc_zero_mem hf
  have hmpb := hframe.pushes_measure_backward t ht
  have hmpf := hframe.pushes_measure t ht
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hframe.characteristics.composition 0 h0 t ht 0 h0 z,
      hframe.characteristics.identity 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hframe.characteristics.composition t ht 0 h0 t ht w,
      hframe.characteristics.identity t ht w]
  have hrange_f : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  have emb_f : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse hmpf.measurable
      (by rw [hrange_f]; exact MeasurableSet.univ)
      hmpb.measurable hleft
  have hrange_b : Set.range (Φ 0 t) = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨Φ t 0 z, hleft z⟩
  have emb_b : MeasurableEmbedding (Φ 0 t) :=
    MeasurableEmbedding.of_measurable_inverse hmpb.measurable
      (by rw [hrange_b]; exact MeasurableSet.univ)
      hmpf.measurable hright
  -- push the outer integral to μ_t
  have houter := hmpb.integral_comp emb_b
    (fun z : Phase => (Tfam t g : Phase → ℝ) z)
  rw [← houter]
  -- use the representation a.e.
  have hrep_ae := hrep g
  have hae : (fun y : Phase => (Tfam t g : Phase → ℝ) (Φ 0 t y)) =ᵐ[μt]
      fun y => ∫ w, pulledBackKernel α f Φ t (Φ 0 t y) w *
        (g : Phase → ℝ) w ∂(vlasovMeasure f 0) :=
    hmpb.quasiMeasurePreserving.ae_eq_comp hrep_ae
  rw [integral_congr_ae hae]
  -- push each inner integral forward to μ_t
  have hinner : ∀ y : Phase,
      ∫ w, pulledBackKernel α f Φ t (Φ 0 t y) w * (g : Phase → ℝ) w
          ∂(vlasovMeasure f 0) =
        ∫ y' : Phase, linearisedKernel α f t y y' *
          (g : Phase → ℝ) (Φ 0 t y') ∂(vlasovMeasure f t) := by
    intro y
    have hpush := hmpb.integral_comp emb_b
      (fun w : Phase => pulledBackKernel α f Φ t (Φ 0 t y) w *
        (g : Phase → ℝ) w)
    rw [← hpush]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
    unfold pulledBackKernel
    rw [hright y]
    change linearisedKernel α f t y (Φ t 0 (Φ 0 t y')) * (g : Phase → ℝ) (Φ 0 t y') =
      linearisedKernel α f t y y' * (g : Phase → ℝ) (Φ 0 t y')
    rw [hright y']
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  -- Fubini using product integrability
  have hF_int := fc_linKernel_prod_integrable hf hα hframe ht g
  have hswap := integral_integral_swap
    (f := fun y y' : Phase => linearisedKernel α f t y y' *
      (g : Phase → ℝ) (Φ 0 t y')) hF_int
  rw [hswap]
  have hzero : ∀ y' : Phase,
      ∫ y : Phase, linearisedKernel α f t y y' *
          (g : Phase → ℝ) (Φ 0 t y') ∂(vlasovMeasure f t) = 0 := by
    intro y'
    rw [integral_mul_const]
    rw [(flat_linearisedKernel_separatelyCentred hf hα hframe ht).2 y', zero_mul]
  simp_rw [hzero]
  simp

/-- The operator version of `fc_Tfam_killsAverage`: a representative of the
flat pulled-back kernel kills the average of `L²(μ₀)`. -/
theorem flat_integralCLM₂_of_represents (hf : FlatProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : RepresentsIntegralOperator (pulledBackKernel α f Φ t) (Tfam t))
    (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := by
      let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
      infer_instance
    integralCLM₂ (vlasovMeasure f 0) (Tfam t g) = 0 := by
  let _ : IsFiniteMeasure (vlasovMeasure f 0) := by
    let _ := hf.isProbabilityMeasure_vlasovMeasure_zero
    infer_instance
  rw [integralCLM₂_apply]
  exact fc_Tfam_killsAverage hf hα hframe ht hrep g

/-- Target (1) reduction without any Schur bound: a flat profile admits
`LinearisedData` from a Vlasov frame and a norm-continuous pulled-back
operator family represented by the pulled-back kernel.  The average-killing
input is proved here by `fc_Tfam_killsAverage`, and the propagator is
obtained from `exists_isLinearisedPropagator`. -/
theorem flat_linearisedData_nonempty_of_operator_noSchur (hf : FlatProfile α T f)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam)
    (hTcont : ContinuousOn Tfam (profileTimeInterval T)) :
    Nonempty (LinearisedData α T f) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hTavg : ∀ r ∈ profileTimeInterval T,
      ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
        ∫ z : Phase, (Tfam r g : Phase → ℝ) z ∂(vlasovMeasure f 0) = 0 :=
    fun r hr g => fc_Tfam_killsAverage hf hα hframe hr (hrep r hr) g
  exact flat_linearisedData_nonempty_of_operator_avg hf hα1 hαmax hframe
    Tfam hrep hTcont hTavg

/-- Target (1) reduction from an explicit propagator family, without Schur
bounds. -/
theorem flat_linearisedData_nonempty_of_propagator (hf : FlatProfile α T f)
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (Ufam : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTcont : ContinuousOn Tfam (profileTimeInterval T))
    (hprop : IsLinearisedPropagator (profileTimeInterval T)
      (pulledBackKernel α f Φ) Tfam Ufam) :
    Nonempty (LinearisedData α T f) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hTavg : ∀ r ∈ profileTimeInterval T,
      ∀ g : Lp ℝ 2 (vlasovMeasure f 0),
        ∫ z : Phase, (Tfam r g : Phase → ℝ) z ∂(vlasovMeasure f 0) = 0 :=
    fun r hr g => fc_Tfam_killsAverage hf hα hframe hr (hprop.represents r hr) g
  exact flat_linearisedData_nonempty_of_operator_avg hf hα1 hαmax hframe
    Tfam (fun r hr => hprop.represents r hr) hTcont hTavg

/-- Exact reduction of the frozen target `exists_linearisedData_zero`: it
suffices to exhibit a flat Vlasov frame, a bounded operator family
representing the pulled-back kernels, and its norm continuity in `t`. -/
theorem exists_linearisedData_zero_of_pulledBackOperator
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hf : FlatProfile α T f)
    (hpb : ∃ (Φ : ℝ → ℝ → Phase → Phase)
      (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))),
      IsVlasovFrame α T f Φ ∧
        RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam ∧
        ContinuousOn Tfam (profileTimeInterval T)) :
    Nonempty (LinearisedData α T f) := by
  obtain ⟨Φ, Tfam, hframe, hrep, hcont⟩ := hpb
  exact flat_linearisedData_nonempty_of_operator_noSchur hf hα1 hαmax hframe
    Tfam hrep hcont

end RieszChaos.ProofsB
