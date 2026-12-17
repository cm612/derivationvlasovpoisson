module

public import CoulombCutoff.Long.S3Shift.ExpLinear
public import CoulombCutoff.Infra.Flow.Density
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.MeanInequalities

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
* `s3Transfer_ae_pairDiff`: `D` has null complement for a locally Lipschitz pair map (sorry, L);
* `s3Transfer_ratio_le`: from `|log(G(SZ) det / G(Z)) + H| ≤ a` to
  `G(SZ) |det| ≤ e^{a - H} G(Z)` (proved);
* `s3Transfer_refDensity_facts`: `g_t` is measurable and positive (proved);
* `s3Transfer_abstract`: the area formula and Cauchy-Schwarz for an abstract injective, locally
  Lipschitz `S` (sorry, M).
Model pieces:
* `shiftImage_measurableSet` (sorry, M), `dPair_pair_locallyLipschitz` (sorry, M),
  `shiftInverse_locallyLipschitz_of` (sorry, L), `shiftInverse_differentiableAt_of_pairDiff`
  (sorry, L), `shiftInverse_injOn_shiftImage` (sorry, M).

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
  sorry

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
  sorry

/-! ### Model pieces -/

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
  sorry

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
  sorry

/-- `S` is locally Lipschitz when the pair map is: `S(Z)_i = (x_i, v_i - ∑_{k≠i} d(z_i, z_k))`
is a finite sum of compositions of the pair map with the continuous linear projections
`Z ↦ (z_i, z_k)` (`LocallyLipschitz.comp`, `.add`, `.sub`, `LipschitzWith.locallyLipschitz`,
`LocallyLipschitz.prodMk`, pi componentwise).  Risk L. -/
theorem shiftInverse_locallyLipschitz_of (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ} (m t : ℝ)
    (h : LocallyLipschitz (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2)) :
    LocallyLipschitz (shiftInverse c Kε (N := N) m t) := by
  sorry

/-- `S` is differentiable at `Z` when every pair map is differentiable at `(z_i, z_k)`, `i ≠ k`
(chain rule with the projections, `differentiableAt_pi`, `DifferentiableAt.sum`).  Risk L. -/
theorem shiftInverse_differentiableAt_of_pairDiff (c : AvgCtx) (Kε : Pos → Pos) {N : ℕ}
    (m t : ℝ) {Z : Config N}
    (h : ∀ i k, i ≠ k →
      DifferentiableAt ℝ (fun p : Phase × Phase => c.dPair Kε N m t p.1 p.2) (Z i, Z k)) :
    DifferentiableAt ℝ (shiftInverse c Kε m t) Z := by
  sorry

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
  sorry

end CoulombCutoff
