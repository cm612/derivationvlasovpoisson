module

public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.LogDerivativeCanon
public import CoulombCutoff.Short.S5Consequences.FluctIdentity
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Infra.VP.Transport

/-!
# Inputs of the derivative identity for the linearised fluctuation (rev3 §7)

Support for `fluct_derivative_identity_long` (rev3 L2208-2226; node B.7.2):

* `fluctDerivLong`, `hasDerivAt_adjoint_particle_long`, `hasDerivAt_integral_adjoint_long`,
  `hasDNDerivAt_fluctDerivLong` (C1 of B.7.3): the explicit derivative of `fluctSum` along every
  particle flow. Moved unchanged from `RepeatInputs.lean` (downstream of `Identity.lean`), so that
  B.7.2 can use them without an import cycle;
* `GoodRef.projSecond_hQ_vGrad`: `Π₂ h^Q(z) = ψ(z)·E^Q(x) + L^Q(x)` for `μ = g_t dz` (L2212-2214);
* `GoodRef.integral_adjointSourceQ_eq`: `∫ L^Q dμ = ∫ ψ·E^Q dμ` (Fubini; hence
  `∫ h^Q dμ = 2 ∫ L^Q dμ`, L2224);
* `cutoffField_ref_bounds`: `|E^{K_ε}_g| ≲ 1` and `|E^{K_ε}_g - E_f| ≲ N⁻¹ + ε²`
  (`field_bias_bound`);
* `adjointSourceQ_ref_sub_le` (leaf), `adjointSource_sub_cutoff_le_long` (leaf): the field errors
  of the source, `|L^{K_ε}_g - L^{K_ε}_f| ≲ N⁻¹` and `|L^{K_ε}_f - 𝓛_s b_s| ≲ ε²` ("oddness
  applied also to `J`", L2224-2226).

Differs from the paper: none in substance; the source error is split into the density part
(`g_t` vs `f_t`) and the cutoff part (`K_ε` vs `K`).

Main declarations: `fluctDerivLong`, `hasDNDerivAt_fluctDerivLong`, `GoodRef.projSecond_hQ_vGrad`,
`GoodRef.integral_adjointSourceQ_eq`, `cutoffField_ref_bounds`, `adjointSourceQ_ref_sub_le`,
`adjointSource_sub_cutoff_le_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- The explicit derivative `√N d/ds⟨𝒵_N(s), b_s⟩ = ∑_i (ψ(z_i)·ΔF_i - 𝓛_s b_s(x_i)) +
N ∫ 𝓛_s b_s dμ^f_s` (rev3 L2217-2220; `𝓛_s b_s = adjointSource`, `ΔF_i = F_i - E_s(x_i)`, `F_i`
the force of `K_ε`; B.7.3). -/
noncomputable def fluctDerivLong (ω : ℝ) (f b : ℝ → Phase → ℝ) {N : ℕ} (Kε : Pos → Pos) (s : ℝ)
    (Z : Config N) : ℝ :=
  ∑ i, (inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1) -
      adjointSource ω f b s (Z i).1) +
    (N : ℝ) * ∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s)

/-- One particle (B.7.3 helper; `hasDerivAt_adjoint_particle` for a general kernel): along the
particle flow `d/dr b_{s+r}(z_i(r))|_{r=0} = -A_s(x_i) + ∇_v b_s(z_i)·(F_i - E_s(x_i))`. -/
theorem hasDerivAt_adjoint_particle_long {ω T : ℝ} {f b : ℝ → Phase → ℝ}
    (hbe : IsAdjointEquation ω f T b) {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) (T + 1)) (Z : Config N)
    (i : Fin N) :
    HasDerivAt (fun r => b (s + r) (Φ r Z i))
      (-adjointSource ω f b s (Z i).1 +
        inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1)) 0 := by
  set B : ℝ × Phase → ℝ := fun p => b p.1 p.2 with hB
  have hs' : (s, Z i) ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) := ⟨hs, trivial⟩
  have hBd : HasFDerivAt B (fderiv ℝ B (s, Z i)) (s, Z i) :=
    ((hbe.contDiffOn.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hs')).hasFDerivAt
  set F := particleForce Kε Z i with hF
  set E := selfField ω f s (Z i).1 with hE
  have hγ : HasDerivAt (fun r : ℝ => (s + r, Φ r Z i)) ((1 : ℝ), ((Z i).2, F)) 0 := by
    have h1 := hasDerivAt_pi.1 (hΦ.deriv Z 0) i
    rw [hΦ.zero] at h1
    exact ((hasDerivAt_id (0 : ℝ)).const_add s).prodMk h1
  have hcomp := hBd.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [hΦ.zero])
  set L := fderiv ℝ B (s, Z i) with hL
  have hsplit : ((1 : ℝ), ((Z i).2, F)) =
      ((1 : ℝ), ((Z i).2, E)) + ((0 : ℝ), ((0 : Pos), F - E)) := by
    ext <;> simp
  have heq := hbe.equation s hs (Z i).1 (Z i).2
  simp only [Prod.mk.eta] at heq
  have hin : HasFDerivAt (fun w : Pos => (s, ((Z i).1, w)))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) (Z i).2 :=
    (hasFDerivAt_const s _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have hv : HasFDerivAt (fun w : Pos => b s ((Z i).1, w))
      (L.comp ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))))
      (Z i).2 := by
    have := hBd.comp (Z i).2 (hin.congr_fderiv rfl)
    simpa [Function.comp_def, hB] using this
  have hvg : inner ℝ (vGrad b s (Z i)) (F - E) = L (0, (0, F - E)) := by
    unfold vGrad gradient
    rw [hv.fderiv, InnerProductSpace.toDual_symm_apply]
    simp
  have hval : L ((1 : ℝ), ((Z i).2, F)) =
      -adjointSource ω f b s (Z i).1 + inner ℝ (vGrad b s (Z i)) (F - E) := by
    rw [hsplit, map_add, hL, heq, ← hL, hvg]
  rw [← hval]
  simpa [Function.comp_def, hB] using hcomp

/-- The mean term (B.7.3 helper; `hasDerivAt_integral_adjoint` for data of `eq:data`):
`d/dr ∫ b_{s+r} dμ_{s+r}|_{r=0} = -∫ A_s(x) dμ_s`, by transport of `μ` along the characteristics
and differentiation under the integral (`|A_u| ≤ C₀ Λ`, `AdjointInput.src_abs`). -/
theorem hasDerivAt_integral_adjoint_long {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ} {Λ : ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    HasDerivAt (fun r => ∫ z, b (s + r) z ∂(vlasovMeasure f (s + r)))
      (-∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s)) 0 := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CA, Cχ, C0, CE, hI⟩ := adjointInput_long ω hω T hT W n fin hD
  obtain ⟨Cv, α, hCv⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have H := hI f hf h0 χ hχ
  have hV := hCv f hf h0 χ hχ
  have hsI : s ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := isProbabilityMeasure_vlasovMeasure_of_nonneg (hf.nonneg s) (hf.integrable s)
    (vp_mass_eq_one_of_isLongDatum hω' hD hf h0 s)
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      LipschitzWith (Real.toNNReal Cv) (selfField ω f t) := by
    intro t ht
    refine lipschitzWith_of_nnNorm_fderiv_le
      ((hV.field_contDiff t ht).differentiable (by norm_num)) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm,
      Real.coe_toNNReal _ ((norm_nonneg _).trans (hV.fderiv_field_le t ht x))]
    exact hV.fderiv_field_le t ht x
  have hχc : ∀ a a', Continuous (χ a a') := fun a a' =>
    (IsVlasovCharacteristic.continuous hω' hf hχ).comp
      (by fun_prop : Continuous fun z : Phase => (a, a', z))
  have hmap : ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1),
      vlasovMeasure f u = (vlasovMeasure f s).map (χ u s) := fun u hu =>
    (map_characteristic_eq_of_lipschitzOn hω' hf hLip hχ hu hsI).symm
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hmemI : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), s + r ∈ Set.Ioo (-1 : ℝ) (T + 1) := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hr
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmemIcc : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), s + r ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun r hr => Set.Ioo_subset_Icc_self (hmemI r hr)
  set F : ℝ → Phase → ℝ := fun r z => b (s + r) (χ (s + r) s z) with hF
  set F' : ℝ → Phase → ℝ := fun r z => -adjointSource ω f b (s + r) (χ (s + r) s z).1 with hF'
  have heq : (fun r => ∫ z, b (s + r) z ∂(vlasovMeasure f (s + r))) =ᶠ[nhds 0]
      fun r => ∫ z, F r z ∂(vlasovMeasure f s) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
    rw [hmap (s + r) (hmemIcc r hr), integral_map (hχc _ _).aemeasurable
      (hbC.contDiff (s + r) (hmemIcc r hr)).continuous.aestronglyMeasurable]
  have hderiv : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ z,
      HasDerivAt (fun r' => F r' z) (F' r z) r := fun r hr z =>
    HasDerivAt.comp_const_add s r (f := fun u => b u (χ u s z))
      (H.hasDerivAt_along hbe s z (hmemI r hr))
  have hbound : ∀ r ∈ Metric.ball (0 : ℝ) (1 / 2), ∀ z, ‖F' r z‖ ≤ C0 * Λ := by
    intro r hr z
    rw [hF', norm_neg, Real.norm_eq_abs]
    refine H.src_abs (s + r) (hmemIcc r hr) b Λ Λ (hbC.isC2Bounded (hmemIcc r hr))
      (fun w => ?_) _
    have := hbC.bound (s + r) (hmemIcc r hr) 0 (by norm_num) w
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hψc := continuous_vGrad_of_contDiff_two (hbC.contDiff s hsI)
  have hAm : StronglyMeasurable (adjointSource ω f b s) :=
    stronglyMeasurable_adjointSourceQ (Q := coulombKernel ω) (measurable_coulombKernel ω) hψc
      (hf.continuous_slice s)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := vlasovMeasure f s)
    (F := F) (F' := F') (x₀ := 0) (bound := fun _ => C0 * Λ)
    (Metric.ball_mem_nhds (0 : ℝ) hδ)
    (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
      exact ((hbC.contDiff (s + r) (hmemIcc r hr)).continuous.comp
        (hχc _ _)).aestronglyMeasurable)
    (by
      refine Integrable.of_bound ((hbC.contDiff (s + 0) (by simpa using hsI)).continuous.comp
        (hχc _ _)).aestronglyMeasurable Λ (Filter.Eventually.of_forall fun z => ?_)
      have := hbC.bound (s + 0) (by simpa using hsI) 0 (by norm_num) (χ (s + 0) s z)
      rw [norm_iteratedFDeriv_zero] at this
      exact this)
    ((hAm.comp_measurable ((hχc (s + 0) s).measurable.fst)).aestronglyMeasurable.neg.congr
      (Filter.Eventually.of_forall fun z => by simp [hF', add_zero]))
    (Filter.Eventually.of_forall fun z r hr => hbound r hr z)
    (integrable_const _)
    (Filter.Eventually.of_forall fun z r hr => hderiv r hr z)
  refine (key.2.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [hF', add_zero, hχ.self]

/-- **C1**: `fluctDerivLong` is the derivative of `s ↦ fluctSum f b s Z(s)` along every particle
flow (rev3 L2208-2220; sum of `hasDerivAt_adjoint_particle_long` over `i`, minus `N` times
`hasDerivAt_integral_adjoint_long`; B.7.3). -/
theorem hasDNDerivAt_fluctDerivLong {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ} {Λ : ℝ}
    (hbe : IsAdjointEquation ω f T b) (hbC : AdjointC2b T Λ b) {N : ℕ} {Kε : Pos → Pos}
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    HasDNDerivAt Φ (fun s' Z' => fluctSum f b s' Z') s Z (fluctDerivLong ω f b Kε s Z) := by
  have hsI : s ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hI := hasDerivAt_integral_adjoint_long hω hT hD hf h0 hbe hbC hs
  unfold HasDNDerivAt fluctSum fluctDerivLong
  have hsum := HasDerivAt.sum (u := Finset.univ)
    (fun i _ => (hasDerivAt_adjoint_particle_long (Kε := Kε) hbe hΦ hsI Z i).sub hI)
  convert hsum using 1
  · funext r
    simp only [Finset.sum_apply, Pi.sub_apply]
  · rw [Finset.sum_congr rfl fun i _ => show
      -adjointSource ω f b s (Z i).1 +
          inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1) -
        -∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s) =
      (inner ℝ (vGrad b s (Z i)) (particleForce Kε Z i - selfField ω f s (Z i).1) -
          adjointSource ω f b s (Z i).1) +
        ∫ z, adjointSource ω f b s z.1 ∂(vlasovMeasure f s) by ring,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]


/-! ## Projections of `h^Q` for `ψ = ∇_v b` against a density -/

/-- `∫ G(x) dμ^h_t = ∫ ρ^h_t G` for a continuous probability-type density `h_t ≥ 0` and a bounded
strongly measurable `G` (B.7.2 helper). -/
theorem integral_vlasovMeasure_fst_smul {h : ℝ → Phase → ℝ} {t : ℝ} (hnn : ∀ z, 0 ≤ h t z)
    (hc : Continuous (h t)) (hI : Integrable (h t)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : Pos → E} (hGm : StronglyMeasurable G) {CG : ℝ}
    (hGb : ∀ x, ‖G x‖ ≤ CG) :
    ∫ z, G z.1 ∂(vlasovMeasure h t) = ∫ x, spatialDensity h t x • G x := by
  have hI' : Integrable (fun z : Phase => h t z • G z.1) := by
    refine (hI.mul_const CG).mono'
      (hc.aestronglyMeasurable.smul (hGm.comp_measurable measurable_fst).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnn z)]
    exact mul_le_mul_of_nonneg_left (hGb _) (hnn z)
  have e : ∫ z, G z.1 ∂(vlasovMeasure h t) = ∫ z, h t z • G z.1 := by
    unfold vlasovMeasure
    rw [integral_withDensity_eq_integral_toReal_smul]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [ENNReal.toReal_ofReal (hnn z)]
    · exact ENNReal.measurable_ofReal.comp hc.measurable
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [e, Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hI')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [spatialDensity]
  rw [integral_smul_const]

section Ref

variable {g b : ℝ → Phase → ℝ} {t B Λ : ℝ}

/-- `Π₂ h^Q(z) = ψ(z)·(Q ∗ ρ^g_t)(x) + L^Q(x)` for `μ = g_t dz`, `ψ = ∇_v b_t`, an odd bounded
kernel `Q` and `L^Q = adjointSourceQ Q g b t` (rev3 L2212-2214; B.7.2 helper). -/
theorem GoodRef.projSecond_hQ_vGrad (hG : GoodRef g t B) {Q : Pos → Pos} (hQm : Measurable Q)
    {CQ : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ CQ) (hQo : ∀ x, Q (-x) = -Q x)
    (hψc : Continuous (vGrad b t)) (hψb : ∀ z, ‖vGrad b t z‖ ≤ Λ) (z : Phase) :
    projSecond (vlasovMeasure g t) (hQ (vGrad b t) Q) z =
      inner ℝ (vGrad b t z) (∫ y, spatialDensity g t y • Q (z.1 - y)) +
        adjointSourceQ Q g b t z.1 := by
  have := hG.isProbabilityMeasure
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψb 0)
  have hQz : Measurable (fun w : Phase => Q (z.1 - w.1)) :=
    hQm.comp (measurable_const.sub measurable_fst)
  have hI1 : Integrable (fun w : Phase => Q (z.1 - w.1)) (vlasovMeasure g t) :=
    Integrable.of_bound hQz.aestronglyMeasurable CQ (Filter.Eventually.of_forall fun w => hQb _)
  have hI2 : Integrable (fun w : Phase => inner ℝ (vGrad b t w) (Q (z.1 - w.1)))
      (vlasovMeasure g t) := by
    refine Integrable.of_bound (hψc.measurable.inner hQz).aestronglyMeasurable (Λ * CQ)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hψb w) (hQb _) (norm_nonneg _) hΛ)
  unfold projSecond hQ
  simp only [inner_sub_left]
  rw [integral_sub (hI1.const_inner (vGrad b t z)) hI2, integral_inner hI1, sub_eq_add_neg]
  congr 1
  · congr 1
    exact integral_vlasovMeasure_fst_smul (fun w => (hG.pos w).le) hG.continuous_g hG.integrable
      (G := fun y => Q (z.1 - y)) (hQm.comp (measurable_const.sub measurable_id)).stronglyMeasurable
      (fun y => hQb _)
  · rw [← integral_neg, hG.integral_vlasovMeasure]
    unfold adjointSourceQ
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul]
    have h1 : Q (w.1 - z.1) = -Q (z.1 - w.1) := by rw [← hQo, neg_sub]
    have h2 : inner ℝ (Q (z.1 - w.1)) (vGrad b t w) = inner ℝ (vGrad b t w) (Q (z.1 - w.1)) :=
      real_inner_comm _ _
    rw [h1, inner_neg_left, h2]
    ring

/-- Fubini for the source against `μ = g_t dz` with a bounded kernel `Q`:
`∫ L^Q dμ = ∫ ψ·(Q ∗ ρ^g_t) dμ` (rev3 L2224, `∫ h^Q dμ_s = 2 ∫ L^Q dμ_s`; B.7.2 helper). -/
theorem GoodRef.integral_adjointSourceQ_eq (hG : GoodRef g t B) {Q : Pos → Pos}
    (hQm : Measurable Q) {CQ : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ CQ)
    (hψc : Continuous (vGrad b t)) (hψb : ∀ z, ‖vGrad b t z‖ ≤ Λ) :
    ∫ z, adjointSourceQ Q g b t z.1 ∂(vlasovMeasure g t) =
      ∫ z, inner ℝ (vGrad b t z) (∫ y, spatialDensity g t y • Q (z.1 - y))
        ∂(vlasovMeasure g t) := by
  set μ := vlasovMeasure g t with hμ
  have := hG.isProbabilityMeasure
  set ψ := vGrad b t with hψdef
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψb 0)
  have hCQ : 0 ≤ CQ := (norm_nonneg _).trans (hQb 0)
  have hQy : ∀ y : Pos, Measurable (fun x : Pos => Q (y - x)) := fun y =>
    hQm.comp (measurable_const.sub measurable_id)
  have hQμ : ∀ y : Pos, Integrable (fun z : Phase => Q (y - z.1)) μ := fun y =>
    Integrable.of_bound ((hQy y).comp measurable_fst).aestronglyMeasurable CQ
      (Filter.Eventually.of_forall fun z => hQb _)
  set F : Phase → Phase → ℝ := fun z z' => inner ℝ (Q (z'.1 - z.1)) (ψ z') * g t z' with hF
  have hFm : Measurable (Function.uncurry F) := by
    refine Measurable.mul (Measurable.inner ?_ ?_) ?_
    · exact hQm.comp ((measurable_fst.comp measurable_snd).sub
        (measurable_fst.comp measurable_fst))
    · exact hψc.measurable.comp measurable_snd
    · exact hG.continuous_g.measurable.comp measurable_snd
  have hFb : ∀ z z', ‖F z z'‖ ≤ Λ * CQ * g t z' := by
    intro z z'
    simp only [hF]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hG.pos z')]
    have h1 : |inner ℝ (Q (z'.1 - z.1)) (ψ z')| ≤ CQ * Λ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hQb _) (hψb z') (norm_nonneg _) hCQ)
    nlinarith [(hG.pos z').le]
  have hint : Integrable (Function.uncurry F) (μ.prod volume) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun z' => ?_
      exact (integrable_const (Λ * CQ * g t z')).mono'
        (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => hFb z z')
    · refine (hG.integrable.const_mul (Λ * CQ)).mono'
        (hFm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      calc ∫ z, ‖Function.uncurry F (z, z')‖ ∂μ ≤ ∫ z, Λ * CQ * g t z' ∂μ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun z => hFb z z')
        _ = Λ * CQ * g t z' := by simp
  calc ∫ z, adjointSourceQ Q g b t z.1 ∂μ = ∫ z, (∫ z', F z z') ∂μ := rfl
    _ = ∫ z', ∫ z, F z z' ∂μ := integral_integral_swap hint
    _ = ∫ z', g t z' • inner ℝ (ψ z') (∫ x, spatialDensity g t x • Q (z'.1 - x)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
        simp only [hF]
        rw [integral_mul_const, smul_eq_mul, mul_comm]
        congr 1
        rw [← integral_vlasovMeasure_fst_smul (fun w => (hG.pos w).le) hG.continuous_g
          hG.integrable (hQy z'.1).stronglyMeasurable (fun x => hQb _),
          ← integral_inner (hQμ z'.1)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => real_inner_comm _ _)
    _ = _ := (hG.integral_vlasovMeasure _).symm

end Ref

/-! ## Field errors -/

/-- `N ε² ≤ 1` for `ε = N^{-β}`, `β ≥ 1/2`, `N ≥ 1` (B.7.2 helper). -/
theorem natCast_mul_cutoffScale_sq_le {β : ℝ} (hβ : 1 / 2 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * cutoffScale β N ^ 2 ≤ 1 := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have he : cutoffScale β N ^ 2 = (N : ℝ) ^ (-(2 * β)) := by
    unfold cutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    ring_nf
  rw [he]
  calc (N : ℝ) * (N : ℝ) ^ (-(2 * β)) = (N : ℝ) ^ (1 + -(2 * β)) := by
        rw [Real.rpow_add hNpos, Real.rpow_one]
    _ ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
    _ = 1 := Real.rpow_zero _

/-- The cutoff field of the reference density (rev3 L2224-2226, `eq:canonical`; B.7.2 helper):
`|K_ε ∗ ρ^g_t| ≤ C` and `|K_ε ∗ ρ^g_t - E_t| ≤ C (N⁻¹ + ε²)` (`field_bias_bound`,
`norm_cutoffConv_le`). -/
theorem cutoffField_ref_bounds :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ, ∃ CE CEg : ℝ, 0 ≤ CE ∧ 0 ≤ CEg ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos,
      ‖∫ y, spatialDensity (referenceDensity ϕ Cg W fin φ N) t y • Kε (x - y)‖ ≤ CEg ∧
      ‖(∫ y, spatialDensity (referenceDensity ϕ Cg W fin φ N) t y • Kε (x - y)) -
          selfField ω f t x‖ ≤ CE * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀
  have hω1 : |ω| = 1 := by
    have := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl <;> simp
  obtain ⟨Cs, Cd, Cρ, L, hset⟩ := refDensity_setup hD
  obtain ⟨CF, hCF⟩ := field_bias_bound hD C₀
  set C₁ : ℝ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set CEg : ℝ := (1 + C₁) * (4 * Real.pi * (|Cρ| + |Cd|) + 1) with hCEg
  have hCEg0 : 0 ≤ CEg := by positivity
  refine ⟨|CF| + CEg, CEg, by positivity, hCEg0, ?_⟩
  intro f φ hS N hN Kε hK t ht x
  obtain ⟨hG, hdsup, -, -, hρf, -, -⟩ := hset f φ hS N hN t ht
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set ε := cutoffScale β N with hεdef
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNi0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hNi1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hε : 0 < ε := by rw [hεdef]; unfold cutoffScale; positivity
  have hK' : IsCutoffKernel ω ε C₁ Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y => (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  set ρg := spatialDensity g t with hρgdef
  have hgR : ∀ y, |ρg y| ≤ |Cρ| + |Cd| := fun y => by
    have h1 : ρg y = spatialDensity f t y + (ρg y - spatialDensity f t y) := by ring
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ((hρf y).trans (le_abs_self _)) ?_)
    refine (hdsup y).trans ?_
    calc Cd * (N : ℝ)⁻¹ ≤ |Cd| * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self _) hNi0
      _ ≤ |Cd| * 1 := mul_le_mul_of_nonneg_left hNi1 (abs_nonneg _)
      _ = |Cd| := mul_one _
  have hρg1 : ∫ y, |ρg y| = 1 := by
    rw [show (fun y => |ρg y|) = ρg from funext fun y => abs_of_nonneg (hG.rho_nonneg y)]
    exact hG.integral_rho
  have hb3 := norm_cutoffConv_le hω1 hε hC₁0 hK' hG.integrable_rho hgR x
  rw [hρg1] at hb3
  have hEg : ‖cutoffConv Kε ρg x‖ ≤ CEg := hb3
  refine ⟨hEg, ?_⟩
  have h1 := hCF f φ hS N hN Kε hK t ht x
  have e : cutoffConv Kε ρg x - selfField ω f t x =
      -(selfField ω f t x - (1 - (N : ℝ)⁻¹) • cutoffConv Kε ρg x) +
        (N : ℝ)⁻¹ • cutoffConv Kε ρg x := by
    simp only [sub_smul, one_smul]
    abel
  show ‖cutoffConv Kε ρg x - selfField ω f t x‖ ≤ _
  rw [e]
  have h2 : ‖(N : ℝ)⁻¹ • cutoffConv Kε ρg x‖ ≤ CEg * ((N : ℝ)⁻¹ + ε ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNi0]
    nlinarith [sq_nonneg ε, norm_nonneg (cutoffConv Kε ρg x)]
  have h1' : ‖selfField ω f t x - (1 - (N : ℝ)⁻¹) • cutoffConv Kε ρg x‖ ≤
      |CF| * ((N : ℝ)⁻¹ + ε ^ 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  calc ‖-(selfField ω f t x - (1 - (N : ℝ)⁻¹) • cutoffConv Kε ρg x) +
        (N : ℝ)⁻¹ • cutoffConv Kε ρg x‖
      ≤ ‖selfField ω f t x - (1 - (N : ℝ)⁻¹) • cutoffConv Kε ρg x‖ +
          ‖(N : ℝ)⁻¹ • cutoffConv Kε ρg x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg]
    _ ≤ (|CF| + CEg) * ((N : ℝ)⁻¹ + ε ^ 2) := by nlinarith

/-- **Source error, density part** (rev3 L2224-2226, "as in `eq:canonical`"; B.7.2 leaf, risk L):
`|L^{K_ε}_g(x) - L^{K_ε}_f(x)| ≤ C N⁻¹`, `L^Q_h(x) = ∫ Q(y - x)·∇_w b_t(y, w) h_t(y, w) dy dw`.

Informal proof: `|∇_w b_t| ≤ Λ`, `|g_t - f_t| ≤ C_b N⁻¹ W_t` (`referenceDensity_bounds`), so the
difference is `≤ Λ C_b N⁻¹ ∫ ‖K_ε(y - x)‖ W_t(y, w) dy dw`; `‖K_ε‖ ≤ (1 + C₀) ‖K_1‖`
(`cutoffKernel_norm_le_coulomb`) and `0 ≤ W_t ≤ K₀ ⟨w⟩^{-n}`, `∫ W_t = 1` (`vpLong_zeroth_order`)
give `∫ ‖K_1(y - x)‖ W_t ≤ 4π K₀ ∫⟨v⟩^{-n} + 1` (`integral_norm_coulombKernel_mul_le_of_decay`).
Both integrands are integrable (`K_ε` bounded, `ψ` bounded, `g_t, f_t ∈ L¹`). -/
theorem adjointSourceQ_ref_sub_le :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → Phase → ℝ, AdjointC2b T Λ b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos,
      |adjointSourceQ Kε (referenceDensity ϕ Cg W fin φ N) b t x - adjointSourceQ Kε f b t x| ≤
        C * (N : ℝ)⁻¹ := by
  intro ω T β c κ W n fin ϕ Cg hD C₀ Λ
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.sign
  have hω1 : |ω| = 1 := by rcases hω with rfl | rfl <;> simp
  obtain ⟨Cb, Cσb, Csα, hb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω T hD.datum
  obtain ⟨Cf, K₀, Cρ, -, hK₀0, -, hz⟩ := vpLong_zeroth_order hω hD.time_pos hD.datum CE
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  set C₁ : ℝ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  refine ⟨|Λ| * |Cb| * ((1 + C₁) * (4 * Real.pi * (K₀ * Iv) + 1)), ?_⟩
  intro f φ hS b hbC N hN Kε hK t ht x
  have htT : t ∈ Set.Icc (-(T + 1)) (T + 1) :=
    ⟨by linarith [ht.1, hD.time_pos], by linarith [ht.2]⟩
  have htT' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, -, hWdec, -, -, -, -, hWint, hW1⟩ :=
    hz f φ hS.solution hS.initial hS.characteristic (hCE f hS.solution hS.initial) t htT
  obtain ⟨-, -, h3⟩ := hb f hS.solution hS.initial φ hS.characteristic N hN
  obtain ⟨-, -, hone, -, -, hdiff, -, -, -⟩ := h3 t htT'
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set ε := cutoffScale β N with hεdef
  set ψ := vGrad b t with hψ
  set Wt : Phase → ℝ := fun z => W (φ 0 t z) with hWt
  have hNi0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hε : 0 < ε := by rw [hεdef]; unfold cutoffScale; positivity
  have hK' : IsCutoffKernel ω ε C₁ Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y => (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  have hgint : Integrable (g t) := by
    by_contra h
    rw [integral_undef h] at hone
    exact zero_ne_one hone
  have hfint : Integrable (f t) := hS.solution.integrable t
  have hΛ : 0 ≤ Λ := hbC.nonneg_of_mem htT'
  have hψc : Continuous ψ := continuous_vGrad_of_contDiff_two (hbC.contDiff t htT')
  have hψb : ∀ z, ‖ψ z‖ ≤ Λ := hbC.norm_vGrad_le_of_mem htT'
  have hKc : Continuous Kε := hK.continuous
  set CK : ℝ := (1 + |C₀|) * ε⁻¹ ^ 2 with hCK
  have hKb : ∀ y, ‖Kε y‖ ≤ CK := cutoffKernel_norm_le hD.sign hε hK
  have hKK : ∀ y, ‖Kε y‖ ≤ (1 + C₁) * ‖coulombKernel 1 y‖ :=
    cutoffKernel_norm_le_coulomb hω1 hε hC₁0 hK'
  set a : Phase → ℝ := fun z' => inner ℝ (Kε (z'.1 - x)) (ψ z') with ha
  have ham : Measurable a :=
    (hKc.measurable.comp (measurable_fst.sub_const x)).inner hψc.measurable
  have hab : ∀ z', |a z'| ≤ (1 + C₁) * ‖coulombKernel 1 (z'.1 - x)‖ * Λ := fun z' =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hKK _) (hψb z') (norm_nonneg _)
      (by positivity))
  have hab' : ∀ z', |a z'| ≤ CK * Λ := fun z' =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hKb _) (hψb z') (norm_nonneg _)
      ((norm_nonneg _).trans (hKb 0)))
  have hIi : ∀ h : Phase → ℝ, Integrable h → Integrable (fun z' => a z' * h z') :=
    fun h hi => (hi.norm.const_mul (CK * Λ)).mono'
      (ham.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z' => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hab' z') (norm_nonneg _))
  have hIg := hIi (g t) hgint
  have hIf := hIi (f t) hfint
  have hWt0 : ∀ z, 0 ≤ Wt z := fun z => (hD.datum.W_pos _).le
  have hWtle : ∀ z : Phase, Wt z ≤ K₀ * angleBr z.2 ^ (-n) := fun z => hWdec z.1 z.2
  have hKWi := integrable_norm_coulombKernel_mul_of_decay (ω := 1) hD.datum.n_gt hWt0 hWint
    hWtle x
  have hKWle := integral_norm_coulombKernel_mul_le_of_decay (ω := 1) hD.datum.n_gt hWt0 hWint
    hWtle x
  have hW1' : ∫ z, Wt z = 1 := hW1
  rw [hW1'] at hKWle
  simp only [abs_one, mul_one] at hKWle
  set M : ℝ := Λ * |Cb| * (N : ℝ)⁻¹ * (1 + C₁) with hM
  have hM0 : 0 ≤ M := by positivity
  have hpt : ∀ z', ‖a z' * g t z' - a z' * f t z'‖ ≤
      M * (‖coulombKernel 1 (z'.1 - x)‖ * Wt z') := by
    intro z'
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := hab z'
    have h2 : |g t z' - f t z'| ≤ |Cb| * (N : ℝ)⁻¹ * Wt z' :=
      (hdiff z').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) hNi0) (hWt0 z'))
    calc |a z'| * |g t z' - f t z'| ≤
        ((1 + C₁) * ‖coulombKernel 1 (z'.1 - x)‖ * Λ) * (|Cb| * (N : ℝ)⁻¹ * Wt z') :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = M * (‖coulombKernel 1 (z'.1 - x)‖ * Wt z') := by rw [hM]; ring
  have e : adjointSourceQ Kε g b t x - adjointSourceQ Kε f b t x =
      ∫ z', (a z' * g t z' - a z' * f t z') := by
    rw [integral_sub hIg hIf]
    rfl
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hKWi.const_mul M)
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  calc M * ∫ z', ‖coulombKernel 1 (z'.1 - x)‖ * Wt z' ≤
      M * (4 * Real.pi * (K₀ * Iv) + 1) := mul_le_mul_of_nonneg_left hKWle hM0
    _ = _ := by rw [hM, abs_of_nonneg hΛ]; ring

/-- The cutoff source in current form (port of `SourceWeight.source_eq` to a bounded cutoff
kernel; B.7.2 helper): `∫ ⟪K_ε(z'.1 - x), ∇_v g(z')⟫ F(z') dz' = -∑_k ⟪e_k, (K_ε ∗ j_k)(x)⟫`. -/
theorem SourceWeight.source_eq_cutoff {F G : Phase → ℝ} {C K₀ n α : ℝ}
    (hW : SourceWeight F G C K₀ n α) {ω ε C₀ : ℝ} (hω1 : |ω| = 1) (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε) {g : Phase → ℝ} (hg : ContDiff ℝ 2 g)
    {Λ : ℝ} (hg1 : ∀ z, ‖fderiv ℝ g z‖ ≤ Λ) (hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ Λ)
    (x : Pos) :
    ∫ z', inner ℝ (Kε (z'.1 - x)) (velGrad (fderiv ℝ g z')) * F z' =
      -∑ k, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ k) (cutoffConv Kε
        (fun y => ∫ w, fderiv ℝ g (y, w) (0, EuclideanSpace.basisFun (Fin 3) ℝ k) * F (y, w))
        x) := by
  have hω : ω ∈ ({1, -1} : Set ℝ) := by
    rcases (abs_eq zero_le_one).1 hω1 with h | h <;> simp [h]
  set b := EuclideanSpace.basisFun (Fin 3) ℝ with hbdef
  have hbn : ∀ k, ‖b k‖ ≤ 1 := fun k => (b.norm_eq_one k).le
  have hDgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hKm : Measurable (fun z' : Phase => Kε (z'.1 - x)) :=
    hK.continuous.measurable.comp (measurable_fst.sub_const x)
  set CK := (1 + |C₀|) * ε⁻¹ ^ 2 with hCK
  have hKb : ∀ y, ‖Kε y‖ ≤ CK := cutoffKernel_norm_le hω hε hK
  have e1 : ∀ z' : Phase, inner ℝ (Kε (z'.1 - x)) (velGrad (fderiv ℝ g z')) * F z' =
      ∑ k, inner ℝ (b k) (Kε (z'.1 - x)) * (fderiv ℝ g z' (0, b k) * F z') :=
    fun z' => by
      rw [inner_velGrad_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
  have hterm : ∀ k, Integrable (fun z' : Phase =>
      inner ℝ (b k) (Kε (z'.1 - x)) * (fderiv ℝ g z' (0, b k) * F z')) := by
    intro k
    refine Integrable.mono' (hW.F_int.const_mul (CK * Λ))
      ((measurable_const.inner hKm).aestronglyMeasurable.mul
        ((hDgc.clm_apply continuous_const).mul hW.contDiff.continuous).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z' => ?_)
    have h1 : |inner ℝ (b k) (Kε (z'.1 - x))| ≤ CK :=
      (abs_real_inner_le_norm _ _).trans
        (by nlinarith [hbn k, norm_nonneg (Kε (z'.1 - x)), hKb (z'.1 - x), norm_nonneg (b k)])
    have h2 : |fderiv ℝ g z' (0, b k) * F z'| ≤ Λ * F z' := by
      rw [abs_mul, abs_of_nonneg (hW.nonneg z')]
      refine mul_le_mul_of_nonneg_right ?_ (hW.nonneg z')
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have : ‖((0 : Pos), b k)‖ ≤ 1 := by simp [Prod.norm_def]
      nlinarith [hg1 z', norm_nonneg (fderiv ℝ g z'), norm_nonneg ((0 : Pos), b k)]
    rw [Real.norm_eq_abs]
    exact (abs_mul_le_of_abs_le h1 h2).trans (le_of_eq (by ring))
  simp_rw [e1]
  rw [integral_finsetSum _ fun k _ => hterm k, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨-, -, hjb, hjint, -⟩ := hW.current_C1 hg hg1 hg2 (hbn k)
  set j : Pos → ℝ := fun y => ∫ w, fderiv ℝ g (y, w) (0, b k) * F (y, w) with hj
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod _ (hterm k)]
  have e2 : ∀ y, ∫ w, inner ℝ (b k) (Kε ((y, w).1 - x)) *
      (fderiv ℝ g (y, w) (0, b k) * F (y, w)) = -inner ℝ (b k) (j y • Kε (x - y)) :=
    fun y => by
      simp only
      rw [integral_const_mul]
      have hK' : Kε (y - x) = -Kε (x - y) := by rw [← neg_sub x y, hK.odd]
      rw [hK', inner_neg_right, inner_smul_right]
      ring
  simp_rw [e2]
  rw [integral_neg, integral_inner (integrable_cutoffConv_integrand hω1 hε hC₀ hK hjint hjb x)]
  rfl

/-- **Source error, cutoff part** (rev3 L2224-2226, "oddness applied also to `J`"; B.7.2 leaf,
risk M): `|L^{K_ε}_f(x) - 𝓛_t b_t(x)| ≤ C ε²` for every cutoff kernel of the class `eq:core`.

Informal proof (as `adjointSource_sub_cutoff_le`, Stage A): with the currents
`j_k(y) = ∫ ∂_{(0,e_k)} b_t(y, w) f_t(y, w) dw`, `L^Q_f(x) = -∑_k ⟨e_k, ∫ j_k(y) Q(x - y) dy⟩`
for `Q = K` (`SourceWeight.source_eq`, with `F = f_t`, `G = W_t` as in `adjointSource_C2b_long`)
and for `Q = K_ε` (the same Fubini computation, `K_ε` bounded). By `SourceWeight.current_C1`,
`j_k` is integrable, `|j_k| ≤ Λ C K₀ ∫⟨v⟩^{-n}` and `‖∇j_k‖ ≤ 2 Λ C K₀ ∫⟨v⟩^{-n}`, hence
Lipschitz (mean value); `norm_kernelConv_sub_cutoffConv_le` gives
`|(K ∗ j_k - K_ε ∗ j_k)(x)| ≤ (2π + 4π C₀/5) Lip(j_k) ε²`; sum over `k`. -/
theorem adjointSource_sub_cutoff_le_long :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    IsLongDatum W n fin → ∀ C₀ Λ : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ b : ℝ → Phase → ℝ, AdjointC2b T Λ b → ∀ ε : ℝ, 0 < ε → ∀ Kε : Pos → Pos,
    IsCutoffKernel ω ε C₀ Kε → ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x : Pos,
      |adjointSourceQ Kε f b t x - adjointSource ω f b t x| ≤ C * ε ^ 2 := by
  intro ω hω T hT W n fin hD C₀ Λ
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hω1 : |ω| = 1 := by rcases hω' with rfl | rfl <;> simp
  obtain ⟨C, α, hC⟩ := vp_bounds_long ω hω T hT W n fin hD
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω' T hD
  obtain ⟨Cf, K₀, _, _, hK₀, _, hz⟩ := vpLong_zeroth_order hω' hT hD CE
  set C' : ℝ := max C 0 with hC'
  set C₁ : ℝ := max C₀ 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  have hIv0 : 0 ≤ Iv := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set Lj : ℝ := 2 * |Λ| * C' * (K₀ * Iv) with hLj
  refine ⟨3 * ((2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₁) * Lj), ?_⟩
  intro f hf h0 b hbC ε hε Kε hK t ht x
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have hB := hC f hf h0 χ hχ
  have hα := hB.alpha_mem
  have ht' : t ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨-, -, hW, -, -, -, -, hWi, hW1⟩ := hz f χ hf h0 hχ (hCE f hf h0) t ht'
  have hCC' : C ≤ C' := le_max_left _ _
  have hSW : SourceWeight (f t) (fun z => W (χ 0 t z)) C' K₀ n α :=
    { contDiff := hf.contDiff.comp (contDiff_const.prodMk contDiff_id)
      nonneg := hf.nonneg t
      G_nonneg := fun z => (hD.W_pos _).le
      G_cont := hD.W_contDiff.continuous.comp
        (hB.flow_bounds 0 ⟨by norm_num, by linarith⟩ t ht).1.continuous
      G_int := hWi
      G_integral := hW1
      G_le := fun z => hW z.1 z.2
      F_le := fun z => (hB.f_le t ht z).trans
        (mul_le_mul_of_nonneg_right hCC' (hD.W_pos _).le)
      grad_le := fun z => (hB.grad_f_le t ht z).trans
        (mul_le_mul_of_nonneg_right hCC' (hD.W_pos _).le)
      holder := fun x x' v hxx => (hB.grad_f_holder t ht x x' v hxx).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
      n_gt := hD.n_gt
      C_nonneg := le_max_right _ _ }
  have hK' : IsCutoffKernel ω ε C₁ Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y => (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  have hg := hbC.contDiff t ht
  have hΛ : 0 ≤ Λ := hbC.nonneg_of_mem ht
  have hg1 : ∀ z, ‖fderiv ℝ (b t) z‖ ≤ Λ := fun z => by
    simpa [norm_iteratedFDeriv_one] using hbC.bound t ht 1 (by norm_num) z
  have hg2 : ∀ z, ‖fderiv ℝ (fderiv ℝ (b t)) z‖ ≤ Λ := fun z => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hbC.bound t ht 2 le_rfl z
  have ev : ∀ z', vGrad b t z' = velGrad (fderiv ℝ (b t) z') := fun z' =>
    vGrad_eq_velGrad_of_differentiableAt (hg.differentiable (by norm_num) z')
  have e1 : adjointSourceQ Kε f b t x =
      ∫ z', inner ℝ (Kε (z'.1 - x)) (velGrad (fderiv ℝ (b t) z')) * f t z' := by
    unfold adjointSourceQ
    simp only [ev]
  have e2 : adjointSource ω f b t x =
      ∫ z', inner ℝ (coulombKernel ω (z'.1 - x)) (velGrad (fderiv ℝ (b t) z')) * f t z' := by
    unfold adjointSource
    simp only [ev]
  rw [e1, e2, hSW.source_eq_cutoff hω1 hε hC₁0 hK' hg hg1 hg2 x, hSW.source_eq ω hg hg1 hg2 x,
    neg_sub_neg, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set eb := EuclideanSpace.basisFun (Fin 3) ℝ with hebdef
  have hterm : ∀ k : Fin 3, |inner ℝ (eb k) (kernelConv ω (fun y => ∫ w, fderiv ℝ (b t) (y, w)
      (0, eb k) * f t (y, w)) x) - inner ℝ (eb k) (cutoffConv Kε (fun y => ∫ w,
      fderiv ℝ (b t) (y, w) (0, eb k) * f t (y, w)) x)| ≤
      (2 * Real.pi * |ω| + 4 * Real.pi / 5 * C₁) * Lj * ε ^ 2 := by
    intro k
    have hbk : ‖eb k‖ ≤ 1 := (eb.norm_eq_one k).le
    obtain ⟨hjC1, -, hjb, hjint, -, hjd, -⟩ := hSW.current_C1 hg hg1 hg2 hbk
    set j : Pos → ℝ := fun y => ∫ w, fderiv ℝ (b t) (y, w) (0, eb k) * f t (y, w) with hj
    have hjd' : ∀ y ∈ (Set.univ : Set Pos), ‖fderiv ℝ j y‖ ≤ Lj := fun y _ =>
      (hjd y).trans (le_of_eq (by rw [hLj, abs_of_nonneg hΛ]))
    have hjL : ∀ y y', |j y - j y'| ≤ Lj * ‖y - y'‖ := fun y y' => by
      rw [← Real.norm_eq_abs]
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => hjC1.differentiable (by norm_num) z) hjd' convex_univ (Set.mem_univ y')
        (Set.mem_univ y)
    have h1 := norm_kernelConv_sub_cutoffConv_le hε hC₁0 hK' hjint hjb hjL x
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans
      (by nlinarith [norm_nonneg (kernelConv ω j x - cutoffConv Kε j x)])
  refine (Finset.sum_le_sum fun k _ => hterm k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end CoulombCutoff
