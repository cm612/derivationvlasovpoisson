module

public import CoulombCutoff.Long.S3Shift.ExpLinear
public import CoulombCutoff.Infra.Flow.Density
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import CoulombCutoff.Long.S3Shift.Inverse
public import CoulombCutoff.Long.S2Law.DeductionAux4

/-!
# Pieces of the transfer through the change of variables (rev3 §3.3, B.3.10)

Decomposition of `transfer_through_change` (rev3 L1069-1071: "the area formula for `S` on this
image, followed by Cauchy-Schwarz in `eq:det`"). `S = shiftInverse` is only Lipschitz (`K_ε` is
Lipschitz, `IsCutoffKernel`), so the area formula is applied on the set `D` of new configurations
at which every pair map `(z, z') ↦ d_{ik}(z, z')` is differentiable; its complement is null
(Rademacher) and so is its image (Lipschitz maps send null sets to null sets).

Generic pieces:
* `s3Transfer_config_isAddHaar`: Lebesgue measure on `Config N` is add-Haar (proved);
* `s3Transfer_image_null_of_locallyLipschitz`: locally Lipschitz self-maps of a finite-dimensional
  space send null sets to null sets (proved; the proof of
  `measAuxAe_addHaar_image_null_of_locallyLipschitzOn`, S4Pair, which cannot be imported here);
* `s3Transfer_measurableSet_pairDiff`: `D` is measurable (proved);
* `s3Transfer_ae_pairDiff`: `D` has null complement for a locally Lipschitz pair map (proved);
* `s3Transfer_ratio_le`: from `|log(G(SZ) det / G(Z)) + H| ≤ a` to
  `G(SZ) |det| ≤ e^{a - H} G(Z)` (proved);
* `s3Transfer_refDensity_facts`: `g_t` is measurable and positive (proved);
* `s3Transfer_abstract`: the area formula and Cauchy-Schwarz for an abstract injective, locally
  Lipschitz `S` (proved).
Model pieces:
* `shiftImage_measurableSet` (proved), `dPair_pair_locallyLipschitz` (proved),
  `shiftInverse_locallyLipschitz_of` (proved), `shiftInverse_differentiableAt_of_pairDiff`
  (proved), `shiftInverse_injOn_shiftImage` (proved).

Main declarations: `s3Transfer_abstract`, `shiftInverse_injOn_shiftImage`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-! ### Generic pieces -/

/-- Lebesgue measure on `Config N` is an additive Haar measure. -/
theorem s3Transfer_config_isAddHaar (N : ℕ) : (volume : Measure (Config N)).IsAddHaarMeasure := by
  have : (volume : Measure Phase).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _

/-- **Locally Lipschitz images of null sets are null** in equal finite dimension (cover by
countably many open sets of Lipschitz continuity; `μ` and `μH[finrank]` are both add-Haar, hence
mutually absolutely continuous; `LipschitzOnWith.hausdorffMeasure_image_le`). -/
theorem s3Transfer_image_null_of_locallyLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {f : E → E} (hf : LocallyLipschitz f) {A : Set E} (hA : μ A = 0) :
    μ (f '' A) = 0 := by
  have hV : ∀ x : E, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∃ K, LipschitzOnWith K f V := by
    intro x
    obtain ⟨K, t, ht, hK⟩ := hf x
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    exact ⟨V, hVo, hxV, K, hK.mono hVt⟩
  choose V hVo hxV K hK using hV
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hcov : A ⊆ ⋃ x ∈ T, V x := by
    intro y _
    rw [hTU]
    exact mem_iUnion.2 ⟨y, hxV _⟩
  have hνμ : μH[(Module.finrank ℝ E : ℝ)] ≪ μ :=
    Measure.absolutelyContinuous_isAddHaarMeasure
      (μH[((Module.finrank ℝ E : ℕ) : ℝ)] : Measure E) μ
  have hμν : μ ≪ μH[(Module.finrank ℝ E : ℝ)] :=
    Measure.absolutelyContinuous_isAddHaarMeasure μ
      (μH[((Module.finrank ℝ E : ℕ) : ℝ)] : Measure E)
  have hsub : f '' A ⊆ ⋃ x ∈ T, f '' (A ∩ V x) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨x, hxT, y, ⟨hy, hyx⟩, rfl⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff hTc).2 fun x _ => ?_)
  apply hμν
  have h1 := ((hK x).mono (inter_subset_right (s := A))).hausdorffMeasure_image_le
    (d := (Module.finrank ℝ E : ℝ)) (Nat.cast_nonneg _)
  have h2 : μH[(Module.finrank ℝ E : ℝ)] (A ∩ V x) = 0 :=
    hνμ (measure_mono_null inter_subset_left hA)
  rw [h2, mul_zero] at h1
  exact le_antisymm h1 zero_le

/-- The set of configurations at which every pair map is differentiable is measurable
(`measurableSet_of_differentiableAt`, continuous projections). -/
theorem s3Transfer_measurableSet_pairDiff {N : ℕ} (F : Phase × Phase → Pos) :
    MeasurableSet {Z : Config N | ∀ i k, i ≠ k → DifferentiableAt ℝ F (Z i, Z k)} := by
  have h : {Z : Config N | ∀ i k, i ≠ k → DifferentiableAt ℝ F (Z i, Z k)} =
      ⋂ i, ⋂ k, {Z : Config N | i ≠ k → DifferentiableAt ℝ F (Z i, Z k)} := by
    ext Z; simp
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => ?_
  by_cases hik : i = k
  · simp [hik]
  · simp only [ne_eq, hik, not_false_eq_true, forall_const]
    exact (measurableSet_of_differentiableAt ℝ F).preimage
      ((measurable_pi_apply i).prodMk (measurable_pi_apply k))

/-- **Rademacher for the pair maps**: for a locally Lipschitz `F`, a.e. configuration has every
pair map differentiable at `(z_i, z_k)`, `i ≠ k`.  Informal proof: `F` is differentiable a.e. on
`Phase × Phase` (Rademacher on countably many open sets of Lipschitz continuity,
`LipschitzOnWith.ae_differentiableWithinAt_of_mem`, as `measAuxAe_ae_differentiableAt_of_
locallyLipschitzOn`); `Z ↦ (z_i, z_k)` is a surjective linear map, so preimages of null sets are
null (`ae_comp_linearMap_mem_iff`, as `measAuxAe_ae_pair_of_ae`); `ae_all_iff` over the finitely
many pairs.  Risk L. -/
theorem s3Transfer_ae_pairDiff {N : ℕ} {F : Phase × Phase → Pos} (hF : LocallyLipschitz F) :
    ∀ᵐ Z ∂(volume : Measure (Config N)), ∀ i k, i ≠ k → DifferentiableAt ℝ F (Z i, Z k) := by
  have hPP : (volume : Measure (Phase × Phase)).IsAddHaarMeasure := by
    have : (volume : Measure Phase).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  have := s3Transfer_config_isAddHaar N
  -- Rademacher on `Phase × Phase`
  have hV : ∀ x : Phase × Phase, ∃ V : Set (Phase × Phase), IsOpen V ∧ x ∈ V ∧
      ∃ K, LipschitzOnWith K F V := by
    intro x
    obtain ⟨K, t, ht, hK⟩ := hF x
    obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    exact ⟨V, hVo, hxV, K, hK.mono hVt⟩
  choose V hVo hxV K hK using hV
  obtain ⟨S, hSc, hSU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have h1 : ∀ x ∈ S, ∀ᵐ y ∂(volume : Measure (Phase × Phase)),
      y ∈ V x → DifferentiableAt ℝ F y := fun x _ => by
    filter_upwards [(hK x).ae_differentiableWithinAt_of_mem
      (μ := (volume : Measure (Phase × Phase)))] with y hy hyV
    exact (hy hyV).differentiableAt ((hVo x).mem_nhds hyV)
  have h2 := (ae_ball_iff hSc).2 h1
  have hae : ∀ᵐ y ∂(volume : Measure (Phase × Phase)), DifferentiableAt ℝ F y := by
    filter_upwards [h2] with y hy
    have : y ∈ ⋃ x ∈ S, V x := by
      rw [hSU]; exact mem_iUnion.2 ⟨y, hxV _⟩
    obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.1 this
    exact hy x hxS hyx
  -- pull back along the projections
  rw [ae_all_iff]; intro i
  rw [ae_all_iff]; intro k
  by_cases hik : i = k
  · exact Filter.Eventually.of_forall fun Z h => absurd hik h
  obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  let L : Config N →ₗ[ℝ] (Phase × Phase) :=
    (LinearMap.proj i : Config N →ₗ[ℝ] Phase).prod (LinearMap.proj k : Config N →ₗ[ℝ] Phase)
  have hL : Function.Surjective L := by
    rintro ⟨a, b⟩
    refine ⟨fun j => if j = i then a else if j = k then b else 0, ?_⟩
    simp [L, Ne.symm hik]
  have h1' : ∀ᵐ y ∂(volume : Measure (Phase × Phase)), y ∈ tᶜ := by
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using ht0
  have h2' := (ae_comp_linearMap_mem_iff L volume volume hL htm.compl).2 h1'
  filter_upwards [h2'] with Z hZ _
  by_contra hnP
  exact hZ (ht hnP)

/-- From the logarithmic form of `eq:det` to a pointwise bound on the Jacobian factor:
`|log(G(Y) d / G(X)) + H| ≤ a`, `d > 0`, `G > 0` give `G(Y) |d| ≤ e^{a - H} G(X)`. -/
theorem s3Transfer_ratio_le {N : ℕ} {G : Phase → ℝ} (hG : ∀ z, 0 < G z) (Y X : Config N)
    {d Hv a : ℝ} (hd : 0 < d)
    (h : |Real.log ((∏ i, G (Y i)) * d / ∏ i, G (X i)) + Hv| ≤ a) :
    (∏ i, ENNReal.ofReal (G (Y i))) * ENNReal.ofReal |d| ≤
      ENNReal.ofReal (Real.exp (a - Hv)) * ∏ i, ENNReal.ofReal (G (X i)) := by
  have hP : 0 < ∏ i, G (Y i) := Finset.prod_pos fun i _ => hG _
  have hQ : 0 < ∏ i, G (X i) := Finset.prod_pos fun i _ => hG _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hG _).le),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hG _).le), ← ENNReal.ofReal_mul hP.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < (∏ i, G (Y i)) * d / ∏ i, G (X i) := by positivity
  have h1 : Real.log ((∏ i, G (Y i)) * d / ∏ i, G (X i)) ≤ a - Hv := by
    have := le_abs_self (Real.log ((∏ i, G (Y i)) * d / ∏ i, G (X i)) + Hv)
    linarith
  have h2 := (Real.log_le_iff_le_exp hpos).1 h1
  rw [div_le_iff₀ hQ] at h2
  rw [abs_of_pos hd]
  exact h2

/-- The reference density at `t ∈ [0, T]` is measurable and positive (`referenceDensity_bounds`). -/
theorem s3Transfer_refDensity_facts {ω T β c κ : ℝ} {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ}
    {Cg : ℝ} (hD : LongData ω T β c κ W n fin ϕ Cg) {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hsol : LongSolution ω T β c fin f φ) {N : ℕ} (hN : 2 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Measurable (referenceDensity ϕ Cg W fin φ N t) ∧
      ∀ z, 0 < referenceDensity ϕ Cg W fin φ N t z := by
  obtain ⟨C, Cσ, Csα, hR⟩ :=
    referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier hD.mollifierConstant
  obtain ⟨-, -, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN
  obtain ⟨h2, hpos, -⟩ := hRt t ⟨by linarith [ht.1, hD.time_pos], by linarith [ht.2, hD.time_pos]⟩
  exact ⟨h2.continuous.measurable, hpos⟩

/-- **Abstract transfer** (rev3 L1069-1071): `G = μ.withDensity ρ`, `0 < ρ < ∞`; `S` injective on
the measurable set `I`, differentiable on `I ∩ D` (`D` measurable, `μ(I \ D) = 0`), sending null
subsets of `I` to null sets; on `I ∩ D`, `ρ(S x) |det DS(x)| ≤ e^{a - H(x)} ρ(x)`; and
`∫_I e^{-2H} dG ≤ e^b`.  Then `G(S(𝒮 ∩ I)) ≤ e^{a + b/2 - e/2}` whenever `G(𝒮) ≤ e^{-e}`.
Informal proof: let `𝒮' = toMeasurable G 𝒮` and `E = 𝒮' ∩ I ∩ D` (measurable);
`S(𝒮 ∩ I) ⊆ S(E) ∪ S(I \ D)` and `G(S(I \ D)) = 0` (`G ≪ μ`). By
`lintegral_image_eq_lintegral_abs_det_fderiv_mul` (with `f' = fderiv ℝ S`, `HasFDerivAt` on `E`)
and `withDensity_apply'`, `G(S(E)) = ∫_E |det DS| ρ∘S dμ = ∫_E r dG` with the measurable ratio
`r = ρ∘S |det DS| / ρ` (`measurable_fderiv`, `setLIntegral_withDensity_eq_setLIntegral_mul`).
Cauchy-Schwarz (`ENNReal.lintegral_mul_le_Lp_mul_Lq`, `p = q = 2`, on `G.restrict E`) gives
`∫_E r dG ≤ G(E)^{1/2} (∫_E r² dG)^{1/2}`; `r² ≤ e^{2a} e^{-2H}` on `E ⊆ I` (`setLIntegral_mono'`,
`lintegral_mono_set`), so `∫_E r² dG ≤ e^{2a + b}`; `G(E) ≤ G(𝒮) ≤ e^{-e}`; collect exponents
(`ENNReal.ofReal_rpow_of_nonneg`, `Real.exp_mul`).  Risk M (bookkeeping in `ℝ≥0∞`). -/
theorem s3Transfer_abstract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {ρ : E → ℝ≥0∞} (hρ : Measurable ρ) (hρ0 : ∀ x, ρ x ≠ 0)
    (hρt : ∀ x, ρ x ≠ ∞) {S : E → E} {I D : Set E} (hI : MeasurableSet I) (hD : MeasurableSet D)
    (hDnull : μ (I \ D) = 0) (hSnull : ∀ A ⊆ I, μ A = 0 → μ (S '' A) = 0)
    (hdiff : ∀ x ∈ I ∩ D, DifferentiableAt ℝ S x) (hinj : Set.InjOn S I)
    {H : E → ℝ} {a b e : ℝ}
    (hpt : ∀ x ∈ I ∩ D, ρ (S x) * ENNReal.ofReal |(fderiv ℝ S x).det| ≤
      ENNReal.ofReal (Real.exp (a - H x)) * ρ x)
    (hexp : ∫⁻ x in I, ENNReal.ofReal (Real.exp (-2 * H x)) ∂(μ.withDensity ρ) ≤
      ENNReal.ofReal (Real.exp b))
    {𝒮 : Set E} (h𝒮 : μ.withDensity ρ 𝒮 ≤ ENNReal.ofReal (Real.exp (-e))) :
    μ.withDensity ρ (S '' (𝒮 ∩ I)) ≤ ENNReal.ofReal (Real.exp (a + b / 2 - e / 2)) := by
  classical
  set G := μ.withDensity ρ with hG
  set 𝒮' := toMeasurable G 𝒮 with h𝒮'
  have h𝒮'm : MeasurableSet 𝒮' := measurableSet_toMeasurable _ _
  have h𝒮'G : G 𝒮' = G 𝒮 := measure_toMeasurable _
  set Es := 𝒮' ∩ I ∩ D with hEs
  have hEm : MeasurableSet Es := (h𝒮'm.inter hI).inter hD
  have hEI : Es ⊆ I ∩ D := fun x hx => ⟨hx.1.2, hx.2⟩
  have hsub : S '' (𝒮 ∩ I) ⊆ S '' Es ∪ S '' (I \ D) := by
    rintro _ ⟨x, ⟨hx𝒮, hxI⟩, rfl⟩
    by_cases hxD : x ∈ D
    · exact Or.inl ⟨x, ⟨⟨subset_toMeasurable _ _ hx𝒮, hxI⟩, hxD⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hxI, hxD⟩, rfl⟩
  have hnull : G (S '' (I \ D)) = 0 :=
    withDensity_absolutelyContinuous μ ρ (hSnull _ Set.sdiff_subset hDnull)
  have hGE : G (S '' Es) ≤ ENNReal.ofReal (Real.exp (a + b / 2 - e / 2)) := by
    have hdiffE : ∀ x ∈ Es, HasFDerivWithinAt S (fderiv ℝ S x) Es x := fun x hx =>
      (hdiff x (hEI hx)).hasFDerivAt.hasFDerivWithinAt
    have hinjE : Set.InjOn S Es := hinj.mono (fun x hx => hx.1.2)
    have harea := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hEm hdiffE hinjE ρ
    set R : E → ℝ≥0∞ := fun x => ρ (S x) * ENNReal.ofReal |(fderiv ℝ S x).det| with hR
    set r : E → ℝ≥0∞ := fun x => R x / ρ x with hr
    set B : E → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (a - H x)) with hB
    have hrB : ∀ x ∈ Es, r x ≤ B x := fun x hx =>
      ENNReal.div_le_of_le_mul (hpt x (hEI hx))
    have hcont : ContinuousOn S Es := fun x hx => (hdiff x (hEI hx)).continuousAt.continuousWithinAt
    have hRm : AEMeasurable R (μ.restrict Es) := by
      refine AEMeasurable.mul ?_ ?_
      · exact hρ.comp_aemeasurable (hcont.aemeasurable hEm)
      · exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
          (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ S)))).aemeasurable
    have hrm : AEMeasurable r (μ.restrict Es) := by
      simp only [hr, div_eq_mul_inv]
      exact hRm.mul hρ.inv.aemeasurable
    have h1 : G (S '' Es) = ∫⁻ x in Es, R x ∂μ := by
      rw [hG, withDensity_apply', harea]
      refine lintegral_congr fun x => ?_
      simp only [hR]; ring
    have h2 : ∫⁻ x in Es, R x ∂μ = ∫⁻ x, r x ∂(G.restrict Es) := by
      rw [hG, restrict_withDensity hEm, lintegral_withDensity_eq_lintegral_mul₀ hρ.aemeasurable hrm]
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply, hr]
      exact (ENNReal.mul_div_cancel (hρ0 x) (hρt x)).symm
    have hrm' : AEMeasurable r (G.restrict Es) := by
      rw [hG, restrict_withDensity hEm]
      exact hrm.mono_ac (withDensity_absolutelyContinuous _ _)
    have hCS := ENNReal.lintegral_mul_le_Lp_mul_Lq (G.restrict Es) Real.HolderConjugate.two_two
      hrm' (g := fun _ => (1 : ℝ≥0∞)) aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
      Measure.restrict_apply_univ] at hCS
    have h3 : ∫⁻ x, r x ^ (2 : ℝ) ∂(G.restrict Es) ≤
        ENNReal.ofReal (Real.exp (2 * a)) * ENNReal.ofReal (Real.exp b) := by
      calc ∫⁻ x in Es, r x ^ (2 : ℝ) ∂G ≤ ∫⁻ x in Es, ENNReal.ofReal (Real.exp (2 * a)) *
            ENNReal.ofReal (Real.exp (-2 * H x)) ∂G := by
            refine setLIntegral_mono' hEm fun x hx => ?_
            refine (ENNReal.rpow_le_rpow (hrB x hx) (by norm_num)).trans (le_of_eq ?_)
            simp only [hB]
            rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← Real.exp_add]
            congr 1
            rw [← Real.exp_mul]
            congr 1
            ring
        _ = ENNReal.ofReal (Real.exp (2 * a)) * ∫⁻ x in Es,
              ENNReal.ofReal (Real.exp (-2 * H x)) ∂G := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (2 * a)) * ∫⁻ x in I,
              ENNReal.ofReal (Real.exp (-2 * H x)) ∂G := by
            gcongr
            exact fun x hx => hEI hx |>.1
        _ ≤ _ := by gcongr
    have h4 : G Es ≤ ENNReal.ofReal (Real.exp (-e)) :=
      calc G Es ≤ G 𝒮' := measure_mono (fun x hx => hx.1.1)
        _ = G 𝒮 := h𝒮'G
        _ ≤ _ := h𝒮
    rw [h1, h2]
    refine hCS.trans ?_
    calc _ ≤ (ENNReal.ofReal (Real.exp (2 * a)) * ENNReal.ofReal (Real.exp b)) ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (Real.exp (-e)) ^ (1 / 2 : ℝ) :=
          mul_le_mul' (ENNReal.rpow_le_rpow h3 (by norm_num))
            (ENNReal.rpow_le_rpow h4 (by norm_num))
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
          ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_mul, ← Real.exp_mul,
          ← Real.exp_add]
        congr 2
        ring
  calc G (S '' (𝒮 ∩ I)) ≤ G (S '' Es ∪ S '' (I \ D)) := measure_mono hsub
    _ ≤ G (S '' Es) + G (S '' (I \ D)) := measure_union_le _ _
    _ ≤ _ := by rw [hnull, add_zero]; exact hGE

/-! ### Model pieces -/

/-- The occupation condition `eq:occ` defines a closed set of configurations (the count is lower
semicontinuous). -/
theorem s3Transfer_occ_isClosed (β C₁ C₂ : ℝ) (N : ℕ) :
    IsClosed {Z : Config N | OccupationCondition β C₁ C₂ Z} := by
  unfold OccupationCondition
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun v => isClosed_iInter fun r =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  rw [← isOpen_compl_iff]
  have : {Z : Config N | ((((Finset.univ : Finset (Fin N)).filter
        (fun i => ‖(Z i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Z i).2 - v‖ < r)).card : ℝ) ≤
      C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3))}ᶜ =
      ⋃ T : Finset (Fin N), ⋃ (_ : C₂ * (Real.log N + N * etaScale β N ^ 3 * r ^ 3) < (T.card : ℝ)),
        ⋂ i ∈ T, {Z : Config N | ‖(Z i).1 - x‖ < C₁ * etaScale β N ∧ ‖(Z i).2 - v‖ < r} := by
    ext Z
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro h
      exact ⟨_, h, fun i hi => (Finset.mem_filter.1 hi).2⟩
    · rintro ⟨T, hT, hT2⟩
      refine lt_of_lt_of_le hT ?_
      exact_mod_cast Finset.card_le_card (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hT2 i hi⟩)
  rw [this]
  refine isOpen_iUnion fun T => isOpen_iUnion fun _ => isOpen_biInter_finset fun i _ => ?_
  have hi : Continuous fun Z : Config N => Z i := continuous_apply i
  exact (isOpen_lt ((hi.fst.sub continuous_const).norm) continuous_const).inter
    (isOpen_lt ((hi.snd.sub continuous_const).norm) continuous_const)

/-- Parametric interval integral of a strongly measurable integrand is strongly measurable. -/
theorem s3Transfer_param_integral_sm {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : ℝ × X → V} (hF : StronglyMeasurable F) {m : ℝ} (hm : 0 ≤ m) :
    StronglyMeasurable fun x : X => ∫ s in (0 : ℝ)..m, F (s, x) := by
  simp_rw [intervalIntegral.integral_of_le hm]
  have : StronglyMeasurable fun q : X × ℝ => F (q.2, q.1) :=
    hF.comp_measurable measurable_swap
  exact this.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 m))

/-- Joint continuity of the relative path in `(s, z, z')`. -/
theorem s3Transfer_relPos_joint_continuous (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) :
    Continuous fun p : ℝ × Phase × Phase => c.relPos t (-p.1) p.2.1 p.2.2 := by
  unfold AvgCtx.relPos AvgCtx.pathAt
  have h1 : Continuous fun p : ℝ × Phase × Phase => c.φ (t + -p.1) t p.2.1 :=
    hφ.comp (by fun_prop : Continuous fun p : ℝ × Phase × Phase => (t + -p.1, t, p.2.1))
  have h2 : Continuous fun p : ℝ × Phase × Phase => c.φ (t + -p.1) t p.2.2 :=
    hφ.comp (by fun_prop : Continuous fun p : ℝ × Phase × Phase => (t + -p.1, t, p.2.2))
  exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)

/-- The truncated kernel integral is measurable in the pair of points. -/
theorem s3Transfer_measurable_ite_rpow_pair {R : ℝ → Phase × Phase → Pos}
    (hR : Continuous fun p : ℝ × Phase × Phase => R p.1 p.2) (ε K p m : ℝ) (hm : 0 ≤ m) :
    Measurable fun q : Phase × Phase =>
      ∫ s in (0 : ℝ)..m, (if ‖R s q‖ ≤ K then (ε + ‖R s q‖) ^ (-p) else 0) := by
  refine (s3Transfer_param_integral_sm (F := fun u : ℝ × (Phase × Phase) =>
      (if ‖R u.1 u.2‖ ≤ K then (ε + ‖R u.1 u.2‖) ^ (-p) else 0)) ?_ hm).measurable
  have hRc : Measurable fun u : ℝ × (Phase × Phase) => R u.1 u.2 := hR.measurable
  exact (Measurable.ite (measurableSet_le hRc.norm measurable_const)
      ((measurable_const.add hRc.norm).pow_const _) measurable_const).stronglyMeasurable

section pairs
variable (c : AvgCtx) (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ)
  {m : ℝ} (hm : 0 ≤ m)
include hφ hm

/-- `B_{ik}` is measurable in the pair of points. -/
theorem s3Transfer_measurable_bPair_pair (Cb ε : ℝ) (N : ℕ) :
    Measurable fun q : Phase × Phase => c.bPair Cb ε N m t q.1 q.2 := by
  unfold AvgCtx.bPair
  exact (s3Transfer_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
    (s3Transfer_relPos_joint_continuous c hφ t) ε (4 * m) 2 m hm).const_mul _

/-- `J_{ik}` is measurable in the pair of points. -/
theorem s3Transfer_measurable_jPair_pair (Cb ε : ℝ) (N : ℕ) :
    Measurable fun q : Phase × Phase => c.jPair Cb ε N m t q.1 q.2 := by
  unfold AvgCtx.jPair
  exact (s3Transfer_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
    (s3Transfer_relPos_joint_continuous c hφ t) ε (4 * m) 3 m hm).const_mul _

/-- `B^{enl}_{ik}` is measurable in the pair of points. -/
theorem s3Transfer_measurable_bPairEnl_pair (Cb ε : ℝ) (N : ℕ) :
    Measurable fun q : Phase × Phase => c.bPairEnl Cb ε N m t q.1 q.2 := by
  unfold AvgCtx.bPairEnl
  exact (s3Transfer_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
    (s3Transfer_relPos_joint_continuous c hφ t) ε (8 * m) 2 m hm).const_mul _

/-- `J^{enl}_{ik}` is measurable in the pair of points. -/
theorem s3Transfer_measurable_jPairEnl_pair (Cb ε : ℝ) (N : ℕ) :
    Measurable fun q : Phase × Phase => c.jPairEnl Cb ε N m t q.1 q.2 := by
  unfold AvgCtx.jPairEnl
  exact (s3Transfer_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
    (s3Transfer_relPos_joint_continuous c hφ t) ε (8 * m) 3 m hm).const_mul _

/-- `B^+_{ik}` is measurable in the pair of points. -/
theorem s3Transfer_measurable_bPlusPair_pair (hχ : Continuous c.χ) (Cb ε : ℝ) (N : ℕ) :
    Measurable fun q : Phase × Phase => c.bPlusPair Cb ε N m t q.1 q.2 := by
  unfold AvgCtx.bPlusPair
  refine Measurable.const_mul (s3Transfer_param_integral_sm (F := fun u : ℝ × (Phase × Phase) =>
    c.χ (‖c.relPos t (-u.1) u.2.1 u.2.2‖ / (4 * m)) *
      (ε ^ 2 + ‖c.relPos t (-u.1) u.2.1 u.2.2‖ ^ 2)⁻¹) ?_ hm).measurable _
  have hR := (s3Transfer_relPos_joint_continuous c hφ t).measurable
  exact ((hχ.measurable.comp (hR.norm.div_const _)).mul
    ((measurable_const.add (hR.norm.pow_const 2)).inv)).stronglyMeasurable

end pairs

/-- `d_{ik}` is measurable in the pair of points. -/
theorem s3Transfer_measurable_dPair_pair (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hχ : Continuous c.χ) {Kε : Pos → Pos} (hK : Continuous Kε) (N : ℕ) :
    Measurable fun q : Phase × Phase => c.dPair Kε N m t q.1 q.2 := by
  unfold AvgCtx.dPair
  refine Measurable.const_smul (s3Transfer_param_integral_sm (F := fun u : ℝ × (Phase × Phase) =>
    (1 - u.1 / m) • c.shiftK Kε m (c.relPos t (-u.1) u.2.1 u.2.2)) ?_ hm).measurable
    (-(N : ℝ)⁻¹)
  have hR := s3Transfer_relPos_joint_continuous c hφ t
  unfold AvgCtx.shiftK
  exact ((continuous_const.sub (continuous_fst.div_const m)).smul
    ((hχ.comp (hR.norm.div_const m)).smul (hK.comp hR))).stronglyMeasurable

/-- A row sum `Z ↦ ∑_{k ≠ i} g(z_i, z_k)` is measurable for a measurable pair function. -/
theorem s3Transfer_measurable_row {N : ℕ} {V : Type*} [AddCommMonoid V]
    [MeasurableSpace V] [MeasurableAdd₂ V] {g : Phase × Phase → V} (hg : Measurable g) (i : Fin N) :
    Measurable fun Z : Config N => ∑ k ∈ Finset.univ.erase i, g (Z i, Z k) :=
  Finset.measurable_sum _ fun k _ =>
    hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))

/-- `S = shiftInverse` is measurable. -/
theorem s3Transfer_measurable_shiftInverse (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) {m : ℝ}
    (hm : 0 ≤ m) (hχ : Continuous c.χ) {Kε : Pos → Pos} (hK : Continuous Kε) {N : ℕ} :
    Measurable (shiftInverse c Kε (N := N) m t) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun Z : Config N => (Z i) := measurable_pi_apply i
  refine h1.fst.prodMk (h1.snd.sub ?_)
  exact s3Transfer_measurable_row (g := fun q : Phase × Phase => c.dPair Kε N m t q.1 q.2)
    (s3Transfer_measurable_dPair_pair c hφ t hm hχ hK N) i

/-- The good set `ShiftGood` is measurable. -/
theorem s3Transfer_measurableSet_shiftGood (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ)
    (hχ : Continuous c.χ) (β κ Cb σ Cσ c₀ C₁ C₂ : ℝ) {N : ℕ} (hm : 0 ≤ mLong β κ N) :
    MeasurableSet {Z : Config N | ShiftGood c β κ Cb σ Cσ c₀ C₁ C₂ t Z} := by
  unfold ShiftGood
  simp only [Set.ofPred_and, Set.ofPred_forall]
  have hB : ∀ i : Fin N, Measurable fun Z : Config N =>
      c.bRow Cb (cutoffScale β N) (mLong β κ N) t Z i := fun i =>
    s3Transfer_measurable_row (g := fun q : Phase × Phase => c.bPair Cb (cutoffScale β N) N (mLong β κ N) t q.1 q.2)
      (s3Transfer_measurable_bPair_pair c hφ t hm Cb (cutoffScale β N) N) i
  have hBp : ∀ i : Fin N, Measurable fun Z : Config N =>
      c.bPlusRow Cb (cutoffScale β N) (mLong β κ N) t Z i := fun i =>
    s3Transfer_measurable_row (g := fun q : Phase × Phase => c.bPlusPair Cb (cutoffScale β N) N (mLong β κ N) t q.1 q.2)
      (s3Transfer_measurable_bPlusPair_pair c hφ t hm hχ Cb (cutoffScale β N) N) i
  have hJ : ∀ i : Fin N, Measurable fun Z : Config N =>
      c.jRow Cb (cutoffScale β N) (mLong β κ N) t Z i := fun i =>
    s3Transfer_measurable_row (g := fun q : Phase × Phase => c.jPair Cb (cutoffScale β N) N (mLong β κ N) t q.1 q.2)
      (s3Transfer_measurable_jPair_pair c hφ t hm Cb (cutoffScale β N) N) i
  have hBe : ∀ i : Fin N, Measurable fun Z : Config N =>
      c.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i := fun i =>
    s3Transfer_measurable_row (g := fun q : Phase × Phase => c.bPairEnl Cb (cutoffScale β N) N (mLong β κ N) t q.1 q.2)
      (s3Transfer_measurable_bPairEnl_pair c hφ t hm Cb (cutoffScale β N) N) i
  have hJe : ∀ i : Fin N, Measurable fun Z : Config N =>
      c.jRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i := fun i =>
    s3Transfer_measurable_row (g := fun q : Phase × Phase => c.jPairEnl Cb (cutoffScale β N) N (mLong β κ N) t q.1 q.2)
      (s3Transfer_measurable_jPairEnl_pair c hφ t hm Cb (cutoffScale β N) N) i
  refine (s3Transfer_occ_isClosed β C₁ C₂ N).measurableSet.inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))))
  · exact MeasurableSet.iInter fun i => measurableSet_le (hB i) measurable_const
  · exact MeasurableSet.iInter fun i => measurableSet_le (hBp i) measurable_const
  · exact MeasurableSet.iInter fun i => measurableSet_le (hJ i) measurable_const
  · exact MeasurableSet.iInter fun i => measurableSet_le (hJ i) measurable_const
  · exact measurableSet_le (Finset.measurable_sum _ fun i _ => ((hBe i).add (hJe i)).pow_const 2)
      measurable_const
  · exact measurableSet_le (Finset.measurable_sum _ fun i _ => (hBe i).pow_const 2) measurable_const

/-- `H` is a measurable function of the pair of points. -/
theorem s3Transfer_measurable_Hker_pair (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) {m : ℝ}
    (hm : 0 ≤ m) (μ : Measure Phase) [SFinite μ] (N : ℕ) (Cb ε Λ : ℝ) :
    Measurable fun q : Phase × Phase => Hker μ N (bHat c Cb ε Λ N m t) q.1 q.2 := by
  unfold Hker
  refine Measurable.const_mul ?_ _
  have hb : Measurable fun q : Phase × Phase => bHat c Cb ε Λ N m t q.1 q.2 := by
    unfold bHat
    exact ((s3Transfer_measurable_bPair_pair c hφ t hm Cb ε N).add
      (s3Transfer_measurable_jPair_pair c hφ t hm Cb ε N)).const_mul _
  have e0 : Measurable fun u : (Phase × Phase) × Phase => u.2 := measurable_snd
  have e1 : Measurable fun u : (Phase × Phase) × Phase => u.1.1 :=
    (measurable_fst (α := Phase) (β := Phase)).comp (measurable_fst (α := Phase × Phase) (β := Phase))
  have e2 : Measurable fun u : (Phase × Phase) × Phase => u.1.2 :=
    (measurable_snd (α := Phase) (β := Phase)).comp (measurable_fst (α := Phase × Phase) (β := Phase))
  have hb' : Measurable (Function.uncurry fun z y : Phase => bHat c Cb ε Λ N m t z y) := hb
  have h3a : Measurable fun u : (Phase × Phase) × Phase => bHat c Cb ε Λ N m t u.2 u.1.1 :=
    Measurable.comp (g := Function.uncurry fun z y : Phase => bHat c Cb ε Λ N m t z y)
      (f := fun u : (Phase × Phase) × Phase => (u.2, u.1.1)) hb' (e0.prodMk e1)
  have h3b : Measurable fun u : (Phase × Phase) × Phase => bHat c Cb ε Λ N m t u.2 u.1.2 :=
    Measurable.comp (g := Function.uncurry fun z y : Phase => bHat c Cb ε Λ N m t z y)
      (f := fun u : (Phase × Phase) × Phase => (u.2, u.1.2)) hb' (e0.prodMk e2)
  have h3 := h3a.mul h3b
  exact (h3.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- `ShiftImage` is measurable, for a context with jointly continuous characteristics, continuous
profile and continuous kernel, and an s-finite reference measure. -/
theorem s3Transfer_measurableSet_shiftImage_of (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (hχ : Continuous c.χ)
    {Kε : Pos → Pos} (hK : Continuous Kε) (μ : Measure Phase) [SFinite μ]
    (β κ Cb σ Cσ c₀ C₁ C₂ CΛ t : ℝ) {N : ℕ} (hm : 0 ≤ mLong β κ N) :
    MeasurableSet (ShiftImage c Kε μ β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N) := by
  have hS := s3Transfer_measurable_shiftInverse c hφ t hm hχ hK (N := N)
  unfold ShiftImage
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact hS (s3Transfer_measurableSet_shiftGood c hφ t hχ β κ Cb σ Cσ c₀ C₁ C₂ hm)
  · refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    have h1 : Measurable fun Z : Config N => Z i := measurable_pi_apply i
    have h2 : Measurable fun Z : Config N => shiftInverse c Kε (mLong β κ N) t Z i :=
      (measurable_pi_apply i).comp hS
    exact (h1.snd.sub h2.snd).norm
  · refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    exact s3Transfer_measurable_row (g := fun q : Phase × Phase => Hker μ N (bHat c Cb (cutoffScale β N)
      (CΛ * lScale N ^ σ) N (mLong β κ N) t) q.1 q.2)
      (s3Transfer_measurable_Hker_pair c hφ t hm μ N Cb _ _) i


/-- **The image is measurable**.  Informal proof: `S` is continuous (`velocityShift` is a finite
sum of `dPair`, continuous by `dPair_sub_le`/`flow_vel_lip`/`flow_pos_lip`); `eq:occ` defines a
closed set (for fixed `x, v, r` the count of `i` with `|x_i - x| < C₁η`, `|v_i - v| < r` is lower
semicontinuous in `Z`); the rows `B, B⁺, J, B^{enl}, J^{enl}` are measurable in `Z` (parametric
interval integrals of jointly measurable integrands, as `measurable_ite_rpow_integral`, with
`longSolution_phi_continuous`); the `H` rows are measurable (`Hker` is a parametric integral of a
jointly measurable bounded integrand, `StronglyMeasurable.integral_prod_right`).  Risk M. -/
theorem shiftImage_measurableSet :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Cb σ Cσ c₀ C₁ C₂ CΛ : ℝ,
      MeasurableSet (ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
        (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ f φ hsol N hN Kε hK t ht Cb σ Cσ c₀ C₁ C₂ CΛ
  have := referenceDensity_isProbability hD hsol hN ht
  have hNp : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (by norm_num) hN
    exact_mod_cast this
  have hm : 0 ≤ mLong β κ N := (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _).le
  have hKc : Continuous Kε := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (C₀ * (cutoffScale β N ^ 3)⁻¹))
      fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (hK.lipschitz x y).trans (mul_le_mul_of_nonneg_right
      (by simp) (norm_nonneg _))
  exact s3Transfer_measurableSet_shiftImage_of _ (longSolution_phi_continuous hD.sign hsol)
    hχ.contDiff.continuous hKc _ β κ Cb σ Cσ c₀ C₁ C₂ CΛ t hm

/-- A uniform bound for the `J_{ik}` with `C = 1`: the integrand is at most `ε^{-3}` on `[0, m]`. -/
theorem s3Transfer_jPair_one_le (c : AvgCtx) {ε m : ℝ} (hε : 0 < ε) (hm : 0 ≤ m) (N : ℕ)
    (t : ℝ) (P P' : Phase) : c.jPair 1 ε N m t P P' ≤ m / N * (m * (ε ^ 3)⁻¹) := by
  unfold AvgCtx.jPair
  rw [one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := m)
    (C := (ε ^ 3)⁻¹)
    (f := fun s : ℝ => if ‖c.relPos t (-s) P P'‖ ≤ 4 * m then
      (ε + ‖c.relPos t (-s) P P'‖) ^ (-(3 : ℝ)) else 0) (fun s _ => by
      have e3 : ∀ x : ℝ, 0 < x → x ^ (-(3 : ℝ)) = (x ^ 3)⁻¹ := fun x hx => by
        rw [Real.rpow_neg hx.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h3 : (ε + ‖c.relPos t (-s) P P'‖) ^ (-(3 : ℝ)) ≤ (ε ^ 3)⁻¹ := by
        rw [e3 _ (by positivity)]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le
          (le_add_of_nonneg_right (norm_nonneg _)) 3)
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]; exact h3
      · rw [norm_zero]; positivity)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm, mul_comm ((ε ^ 3)⁻¹) m] at h
  exact (le_abs_self _).trans h

/-- **`d_{ik}` is locally Lipschitz in both points** (B.3.3).  Informal proof: `dPair_sub_le`
(DominationDerivAux) bounds `|d(Q, Q') - d(z, z')|` by `(K/m) a J_{zz'}` when the relative paths
differ by `a ≤ ε/8` on `[0, m]`; `flow_vel_lip`, `flow_pos_lip` bound `a` by
`C (|x - x'| + m |v - v'|)` for each point; `J_{zz'} ≤ C m² ε^{-3}/N`.  The `S4Pair` analogue with
time is `PairEnv.measAuxAe_dik_locLip`.  Risk M. -/
theorem dPair_pair_locallyLipschitz :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      LocallyLipschitz (fun p : Phase × Phase =>
        (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).dPair Kε N (mLong β κ N) t p.1 p.2) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀
  obtain ⟨Lf, hLf0, N₁, hF⟩ := field_lip_long ω T β c κ W n fin ϕ Cg hD
  obtain ⟨Lχ, hLχ0, hLχ⟩ := profile_lipschitz hχ
  have hω : |ω| ≤ 1 := by
    have h0 := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0
    rcases h0 with h | h <;> simp [h]
  refine ⟨max N₁ 1, ?_⟩
  intro f φ hsol N hN Kε hK t ht
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN1' : 1 ≤ N := (le_max_right _ _).trans hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1'
  obtain ⟨hLm, hLip⟩ := hF f φ hsol N hN1 t ht
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  have hchar : IsVlasovCharacteristic cx.ω cx.f cx.φ := hsol.characteristic
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  have hεm : cutoffScale β N ≤ mLong β κ N := cutoffScale_le_mLong hD.beta_mem hD.kappa_mem hN1'
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set Kc : ℝ := (16 * Lχ + 27) * max 1 |C₀| with hKc
  have hCm0 : 0 < max 1 |C₀| := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKc0 : 0 < Kc := by positivity
  set Jb : ℝ := m / N * (m * (ε ^ 3)⁻¹) with hJb
  have hcont : ∀ Q Q' : Phase, Continuous fun s : ℝ => cx.relPos t (-s) Q Q' := fun Q Q' =>
    shiftCtx_relPos_neg_continuous hchar χ _ t Q Q'
  have step : ∀ (P P' Q Q' : Phase) (a : ℝ), a ≤ ε / 8 →
      (∀ s ∈ Set.Icc (0 : ℝ) m, ‖cx.relPos t (-s) Q Q' - cx.relPos t (-s) P P'‖ ≤ a) →
      ‖cx.dPair Kε N m t Q Q' - cx.dPair Kε N m t P P'‖ ≤ Kc / m * a * Jb := by
    intro P P' Q Q' a ha hd
    have h1 := dPair_sub_le (c := cx) hχ hLχ0 hLχ hK hω hε hm hεm N t P P' Q Q'
      (hcont P P') (hcont Q Q') ha hd
    have ha0 : 0 ≤ a := (norm_nonneg _).trans (hd 0 ⟨le_rfl, hm.le⟩)
    refine h1.trans ?_
    exact mul_le_mul_of_nonneg_left (s3Transfer_jPair_one_le cx hε hm.le N t P P')
      (by positivity)
  have hp : ∀ z w : Phase, ∀ s ∈ Set.Icc (0 : ℝ) m,
      ‖(cx.pathAt t (-s) z).1 - (cx.pathAt t (-s) w).1‖ ≤ 2 * ‖z.1 - w.1‖ + 2 * m * ‖z.2 - w.2‖ := by
    rintro ⟨x, v⟩ ⟨x0, v0⟩ s hs
    have h1 := flow_pos_lip hchar hLf0 hm.le hLm hLip hs x x0 v
    have h2 := flow_vel_lip hchar hLf0 hLm hLip hs x0 v v0
    have h3 : 2 * s * ‖v - v0‖ ≤ 2 * m * ‖v - v0‖ := by
      have := hs.2; have := norm_nonneg (v - v0); nlinarith
    calc _ ≤ ‖(cx.pathAt t (-s) (x, v)).1 - (cx.pathAt t (-s) (x0, v)).1‖ +
          ‖(cx.pathAt t (-s) (x0, v)).1 - (cx.pathAt t (-s) (x0, v0)).1‖ := by
          refine (norm_sub_le_norm_sub_add_norm_sub _ ((cx.pathAt t (-s) (x0, v)).1) _)
      _ ≤ _ := by simp only; linarith
  have hr : 0 < ε / (64 * (1 + m)) := by positivity
  intro p0
  refine ⟨(Kc / m * (4 * (1 + m)) * Jb).toNNReal, Metric.ball p0 (ε / (64 * (1 + m))),
    Metric.ball_mem_nhds _ hr, LipschitzOnWith.of_dist_le_mul fun p hp0 q hq0 => ?_⟩
  have hJb0 : 0 ≤ Jb := by positivity
  rw [Real.coe_toNNReal _ (by positivity)]
  have hpq : dist p q < 2 * (ε / (64 * (1 + m))) := by
    have := dist_triangle_right p q p0
    rw [Metric.mem_ball] at hp0 hq0; linarith
  have d1 : ‖p.1.1 - q.1.1‖ ≤ dist p q := by
    calc _ = dist p.1.1 q.1.1 := (dist_eq_norm _ _).symm
      _ ≤ dist p.1 q.1 := by rw [Prod.dist_eq]; exact le_max_left _ _
      _ ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have d2 : ‖p.1.2 - q.1.2‖ ≤ dist p q := by
    calc _ = dist p.1.2 q.1.2 := (dist_eq_norm _ _).symm
      _ ≤ dist p.1 q.1 := by rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have d3 : ‖p.2.1 - q.2.1‖ ≤ dist p q := by
    calc _ = dist p.2.1 q.2.1 := (dist_eq_norm _ _).symm
      _ ≤ dist p.2 q.2 := by rw [Prod.dist_eq]; exact le_max_left _ _
      _ ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have d4 : ‖p.2.2 - q.2.2‖ ≤ dist p q := by
    calc _ = dist p.2.2 q.2.2 := (dist_eq_norm _ _).symm
      _ ≤ dist p.2 q.2 := by rw [Prod.dist_eq]; exact le_max_right _ _
      _ ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hD0 := dist_nonneg (x := p) (y := q)
  set a : ℝ := 2 * (‖p.1.1 - q.1.1‖ + m * ‖p.1.2 - q.1.2‖) +
    2 * (‖p.2.1 - q.2.1‖ + m * ‖p.2.2 - q.2.2‖) with ha
  have ha1 : a ≤ 4 * (1 + m) * dist p q := by
    have e1 : m * ‖p.1.2 - q.1.2‖ ≤ m * dist p q := mul_le_mul_of_nonneg_left d2 hm.le
    have e2 : m * ‖p.2.2 - q.2.2‖ ≤ m * dist p q := mul_le_mul_of_nonneg_left d4 hm.le
    rw [ha]; nlinarith
  have ha2 : a ≤ ε / 8 := by
    refine ha1.trans ?_
    have : 4 * (1 + m) * dist p q ≤ 4 * (1 + m) * (2 * (ε / (64 * (1 + m)))) :=
      mul_le_mul_of_nonneg_left hpq.le (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have hst := step q.1 q.2 p.1 p.2 a ha2 (fun s hs => by
    have e : cx.relPos t (-s) p.1 p.2 - cx.relPos t (-s) q.1 q.2 =
        ((cx.pathAt t (-s) p.1).1 - (cx.pathAt t (-s) q.1).1) -
          ((cx.pathAt t (-s) p.2).1 - (cx.pathAt t (-s) q.2).1) := by
      simp only [AvgCtx.relPos]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hp p.1 q.1 s hs
    have h2 := hp p.2 q.2 s hs
    rw [ha]; nlinarith)
  rw [dist_eq_norm]
  refine hst.trans ?_
  have hKm : 0 ≤ Kc / m * Jb := by positivity
  calc Kc / m * a * Jb = (Kc / m * Jb) * a := by ring
    _ ≤ (Kc / m * Jb) * (4 * (1 + m) * dist p q) := mul_le_mul_of_nonneg_left ha1 hKm
    _ = _ := by ring

/-- A difference of locally Lipschitz maps is locally Lipschitz. -/
theorem s3Transfer_locLip_sub {α V : Type*} [PseudoEMetricSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f g : α → V} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x - g x) :=
  ((ContinuousLinearMap.fst ℝ V V - ContinuousLinearMap.snd ℝ V V).lipschitzWith
    |>.locallyLipschitz).comp (hf.prodMk hg)

/-- A sum of locally Lipschitz maps is locally Lipschitz. -/
theorem s3Transfer_locLip_add {α V : Type*} [PseudoEMetricSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f g : α → V} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x + g x) :=
  ((ContinuousLinearMap.fst ℝ V V + ContinuousLinearMap.snd ℝ V V).lipschitzWith
    |>.locallyLipschitz).comp (hf.prodMk hg)

/-- A finite sum of locally Lipschitz maps is locally Lipschitz. -/
theorem s3Transfer_locLip_sum {α V ι : Type*} [PseudoEMetricSpace α] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (s : Finset ι) {f : ι → α → V}
    (hf : ∀ i ∈ s, LocallyLipschitz (f i)) : LocallyLipschitz (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (0 : V)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact s3Transfer_locLip_add (hf a (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- `S` is locally Lipschitz when the pair map is: `S(Z)_i = (x_i, v_i - ∑_{k≠i} d(z_i, z_k))`
is a finite sum of compositions of the pair map with the continuous linear projections
`Z ↦ (z_i, z_k)` (`LocallyLipschitz.comp`, `.add`, `.sub`, `LipschitzWith.locallyLipschitz`,
`LocallyLipschitz.prodMk`, pi componentwise).  Risk L. -/
theorem shiftInverse_locallyLipschitz_of (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ)
    (h : LocallyLipschitz (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2)) :
    LocallyLipschitz (shiftInverse c Kε (N := N) m t) := by
  classical
  have hpair : ∀ i k : Fin N, LocallyLipschitz
      (fun Z : Config N => c.dPair Kε N m t (Z i) (Z k)) := fun i k => by
    have hi : LocallyLipschitz (fun Z : Config N => Z i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i
        ).lipschitzWith.locallyLipschitz
    have hk : LocallyLipschitz (fun Z : Config N => Z k) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k
        ).lipschitzWith.locallyLipschitz
    exact LocallyLipschitz.comp (f := fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2)
      (g := fun Z : Config N => (Z i, Z k)) h (hi.prodMk hk)
  have heq : shiftInverse c Kε (N := N) m t = fun Z =>
      Z - ∑ i, ((ContinuousLinearMap.single ℝ (fun _ : Fin N => Phase) i).comp
        (ContinuousLinearMap.inr ℝ Pos Pos)) (velocityShift c Kε m t Z i) := by
    funext Z j
    simp [shiftInverse, Finset.sum_apply, Pi.single_apply, Prod.ext_iff]
  rw [heq]
  refine s3Transfer_locLip_sub LocallyLipschitz.id (s3Transfer_locLip_sum _ fun i _ => ?_)
  refine (ContinuousLinearMap.lipschitzWith _).locallyLipschitz.comp ?_
  exact s3Transfer_locLip_sum _ fun k _ => hpair i k

/-- `S` is differentiable at `Z` when every pair map is differentiable at `(z_i, z_k)`, `i ≠ k`
(chain rule with the projections, `differentiableAt_pi`, `DifferentiableAt.sum`).  Risk L. -/
theorem shiftInverse_differentiableAt_of_pairDiff (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ}
    (m t : ℝ) {Z : Config N}
    (h : ∀ i k, i ≠ k →
      DifferentiableAt ℝ (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (Z i, Z k)) :
    DifferentiableAt ℝ (shiftInverse c Kε m t) Z := by
  classical
  have hpair : ∀ i k : Fin N, i ≠ k → DifferentiableAt ℝ
      (fun Z : Config N => c.dPair Kε N m t (Z i) (Z k)) Z := fun i k hik => by
    have hi : DifferentiableAt ℝ (fun Z : Config N => Z i) Z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).differentiableAt
    have hk : DifferentiableAt ℝ (fun Z : Config N => Z k) Z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) k).differentiableAt
    have hp : DifferentiableAt ℝ (fun Z : Config N => (Z i, Z k)) Z := hi.prodMk hk
    have hc := DifferentiableAt.comp Z (h i k hik) hp
    exact hc
  have heq : shiftInverse c Kε (N := N) m t = fun Z =>
      Z - ∑ i, ((ContinuousLinearMap.single ℝ (fun _ : Fin N => Phase) i).comp
        (ContinuousLinearMap.inr ℝ Pos Pos)) (velocityShift c Kε m t Z i) := by
    funext Z j
    simp [shiftInverse, Finset.sum_apply, Pi.single_apply, Prod.ext_iff]
  rw [heq]
  refine differentiableAt_id.sub (DifferentiableAt.fun_sum fun i _ => ?_)
  refine (ContinuousLinearMap.differentiableAt _).comp Z ?_
  exact DifferentiableAt.fun_sum fun k hk => hpair i k (Finset.ne_of_mem_erase hk).symm

/-- **`S` is injective on the image** (rev3 L1009-1016, "contraction into this ball").
Informal proof: if `S(Z̃) = S(Z̃') = Z` with `Z̃, Z̃' ∈ ShiftImage`, then `Z` is good (`eq:occ`,
`B⁺_i(Z) ≤ C_σ L^σ m M_1`), so by `velocityChange_exists` (with `c_1 = c₁₀`, `cc = θ c₁₀`;
(ii) gives `shiftCutoff Z = 1` for the solution of (i)) both `Z̃` and `Z̃'` solve
`IsVelocityChange Z ·` in the ball `|ṽ - v| ≤ c₁₀ ε/m` (`η ≤ c₁₀ ε/m` for `N ≥ N₀` since
`m η ≤ L^{-c} ε`, `largecost_inequalities`); uniqueness in (i) gives `Z̃ = Z̃'`.  `σ₀` is the
`σ₀` of `velocityChange_exists`.  Risk M. -/
theorem shiftInverse_injOn_shiftImage :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ c₀ C₁ C₂ CΛ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      Set.InjOn
        (shiftInverse (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε (mLong β κ N) t)
        (ShiftImage (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε
          (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨K, hK0, HK⟩ := velocityChange_exists
  obtain ⟨c₁₀, θ, σ₀, Kd, hc₁₀, hθ, hσ₀, Hc⟩ := HK ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  refine ⟨σ₀, hσ₀, ?_⟩
  intro σ hσ hσle Cσ c₀ C₁ C₂ CΛ
  obtain ⟨hi, hii⟩ := Hc c₁₀ hc₁₀ le_rfl (θ * c₁₀) (by positivity) le_rfl
  obtain ⟨N₁, H₁⟩ := hi
  obtain ⟨N₂, H₂⟩ := hii σ hσ hσle Cσ
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  obtain ⟨N₃, H₃⟩ := Filter.eventually_atTop.1
    ((tendsto_lScale_rpow_neg hcL).eventually (gt_mem_nhds hc₁₀))
  refine ⟨max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro f φ hsol N hN Kε hKε t ht Zt hZt Zt' hZt' hSeq
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN4 : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN4
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNp _
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set Z := shiftInverse cx Kε (mLong β κ N) t Zt with hZ
  -- the new variables are in the ball
  have hη : etaScale β N ≤ c₁₀ * cutoffScale β N / mLong β κ N := by
    rw [le_div_iff₀ hm]
    have h6 := (HL N hN4).2.2.2.2.2.2.1
    have h7 : lScale N ^ (-cL) * cutoffScale β N ≤ c₁₀ * cutoffScale β N :=
      mul_le_mul_of_nonneg_right (H₃ N hN3).le hε.le
    calc etaScale β N * mLong β κ N = mLong β κ N * etaScale β N := mul_comm _ _
      _ ≤ _ := h6.trans h7
  have hrel : ∀ W' : Config N, W' ∈ ShiftImage cx Kε
      (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) β κ Cb σ Cσ c₀ C₁ C₂ CΛ t N →
      shiftInverse cx Kε (mLong β κ N) t W' = Z →
      shiftCutoff cx Cb (cutoffScale β N) (θ * c₁₀) (mLong β κ N) t Z = 1 →
      (∀ i, ‖(W' i).2 - (Z i).2‖ ≤ c₁₀ * cutoffScale β N / mLong β κ N) ∧
        IsVelocityChange cx Kε Cb (cutoffScale β N) (θ * c₁₀) (mLong β κ N) t Z W' := by
    intro W' hW' hWZ h1
    refine ⟨fun i => ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [← hWZ]; exact (hW'.2.1 i).trans hη
    · rw [← hWZ]; rfl
    · rw [h1, one_smul, ← hWZ]
      simp [shiftInverse]
  obtain ⟨Zs, ⟨hZsb, hZsv⟩, -⟩ := H₁ f φ hsol N hN1 Kε hKε t ht Z
  have hgood := hZt.1
  have hcut := (H₂ f φ hsol N hN2 Kε hKε t ht C₁ C₂ Z Zs hgood.1 hgood.2.2.1 hZsb hZsv).1
  obtain ⟨hb1, hv1⟩ := hrel Zt hZt rfl hcut
  obtain ⟨hb2, hv2⟩ := hrel Zt' hZt' hSeq.symm hcut
  exact (H₁ f φ hsol N hN1 Kε hKε t ht Z).unique ⟨hb1, hv1⟩ ⟨hb2, hv2⟩

end CoulombCutoff
