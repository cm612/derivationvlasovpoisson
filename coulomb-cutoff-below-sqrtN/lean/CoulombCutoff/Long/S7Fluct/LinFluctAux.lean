module

public import CoulombCutoff.Long.S7Fluct.Pairings

/-!
# Bounds and continuity of the linearised fluctuation `𝒴̂_N(t)` (rev3 §7, B.7.7 support)

Support for `linFluctFourier_bounded` and `linFluctFourier_aestronglyMeasurable` (`ShearAux.lean`)
and for the regularity clause of rev3 Theorem 4 (`Regularity.lean`; rev3 L304-320, L2188-2206):
* `isC2Bounded_cosTest`, `isC2Bounded_sinTest`: the tests `cos⟨ξ,·⟩`, `sin⟨ξ,·⟩` are `C²_b`
  (composition of `cos`, `sin` with a continuous linear form);
* `IsAdjointFamily.abs_le`: `|b_0^{t,ζ}| ≤ C sup |ζ|` for every member of an adjoint family
  (the `j = 0` bound of `adjoint_bounds`, transferred by `adjoint_unique` at `s = 0`);
* `IsAdjointFamily.continuous_freq`: `ξ ↦ b_0^{t,g_ξ}(z)` is continuous for a continuous bounded
  family of `C²_b` tests (the finite-measure representation `adjoint_signed_kernel` of rev3
  L2258-2263 and dominated convergence);
* `linFluctFourier_bounded_uniform`: `|𝒴̂_N(t)(ξ)| ≤ B` uniformly in `t ∈ [0,T]`, `Z₀`, `ξ`;
* `continuous_linFluctFourier_freq`, `continuous_linFluctFourier_config`: continuity of
  `𝒴̂_N(t)(ξ)` in `ξ` and in `Z₀`.

Differs from the paper: the paper does not discuss measurability in the frequency; it is derived
here from the measure representation of `b_0^{t,·}(z)` (rev3 L2258-2263), not from the Duhamel
formula.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The phase pairing `z ↦ ⟨ξ_x, z_x⟩ + ⟨ξ_v, z_v⟩` as a continuous linear form (B.7.7 helper). -/
noncomputable def phasePairingCLM (ξ : Phase) : Phase →L[ℝ] ℝ :=
  (innerSL ℝ ξ.1).comp (ContinuousLinearMap.fst ℝ Pos Pos) +
    (innerSL ℝ ξ.2).comp (ContinuousLinearMap.snd ℝ Pos Pos)

/-- Value of `phasePairingCLM` (B.7.7 helper). -/
theorem phasePairingCLM_apply (ξ z : Phase) :
    phasePairingCLM ξ z = inner ℝ ξ.1 z.1 + inner ℝ ξ.2 z.2 := by
  simp [phasePairingCLM, innerSL_apply_apply]

/-- A `C²` function of one real variable whose derivatives are bounded by `1`, composed with a
continuous linear form `L`, lies in the `C²_b` ball of radius `(1 + ‖L‖)²` (B.7.7 helper). -/
theorem isC2Bounded_comp_clm {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hgb : ∀ k : ℕ, ∀ x, |iteratedDeriv k g x| ≤ 1) (L : Phase →L[ℝ] ℝ) :
    IsC2Bounded ((1 + ‖L‖) ^ 2) (g ∘ L) := by
  refine ⟨hg.comp L.contDiff, fun k hk z => ?_⟩
  rw [L.iteratedFDeriv_comp_right hg z (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have h1 : |iteratedDeriv k g (L z)| ≤ 1 := hgb k _
  have hL : 0 ≤ ‖L‖ := norm_nonneg _
  have h2 : ‖L‖ ^ k ≤ (1 + ‖L‖) ^ 2 :=
    calc ‖L‖ ^ k ≤ (1 + ‖L‖) ^ k := pow_le_pow_left₀ hL (by linarith) k
      _ ≤ (1 + ‖L‖) ^ 2 := pow_le_pow_right₀ (by linarith) hk
  calc |iteratedDeriv k g (L z)| * ‖L‖ ^ k ≤ 1 * (1 + ‖L‖) ^ 2 :=
        mul_le_mul h1 h2 (by positivity) zero_le_one
    _ = _ := one_mul _

/-- `cos⟨ξ,·⟩ = cos ∘ ⟨ξ,·⟩` (B.7.7 helper). -/
theorem cosTest_eq_comp (ξ : Phase) : cosTest ξ = Real.cos ∘ phasePairingCLM ξ := by
  funext z; simp [cosTest, phasePairingCLM_apply]

/-- `sin⟨ξ,·⟩ = sin ∘ ⟨ξ,·⟩` (B.7.7 helper). -/
theorem sinTest_eq_comp (ξ : Phase) : sinTest ξ = Real.sin ∘ phasePairingCLM ξ := by
  funext z; simp [sinTest, phasePairingCLM_apply]

/-- `cos⟨ξ,·⟩ ∈ C²_b` (B.7.7 helper; rev3 L2256-2257). -/
theorem isC2Bounded_cosTest (ξ : Phase) : ∃ Λ : ℝ, IsC2Bounded Λ (cosTest ξ) :=
  ⟨_, by
    rw [cosTest_eq_comp]
    exact isC2Bounded_comp_clm Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one _⟩

/-- `sin⟨ξ,·⟩ ∈ C²_b` (B.7.7 helper; rev3 L2256-2257). -/
theorem isC2Bounded_sinTest (ξ : Phase) : ∃ Λ : ℝ, IsC2Bounded Λ (sinTest ξ) :=
  ⟨_, by
    rw [sinTest_eq_comp]
    exact isC2Bounded_comp_clm Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one _⟩

/-- `|cos⟨ξ,z⟩| ≤ 1` (B.7.7 helper). -/
theorem abs_cosTest_le_one (ξ z : Phase) : |cosTest ξ z| ≤ 1 := Real.abs_cos_le_one _

/-- `|sin⟨ξ,z⟩| ≤ 1` (B.7.7 helper). -/
theorem abs_sinTest_le_one (ξ z : Phase) : |sinTest ξ z| ≤ 1 := Real.abs_sin_le_one _

/-- `cos⟨ξ,z⟩` is jointly continuous (B.7.7 helper). -/
theorem continuous_cosTest_uncurry : Continuous (fun p : Phase × Phase => cosTest p.1 p.2) := by
  unfold cosTest; fun_prop

/-- `sin⟨ξ,z⟩` is jointly continuous (B.7.7 helper). -/
theorem continuous_sinTest_uncurry : Continuous (fun p : Phase × Phase => sinTest p.1 p.2) := by
  unfold sinTest; fun_prop

/-- The one-particle measure `f_t dz` of an integrable `f_t` is finite (B.7.7 helper). -/
theorem isFiniteMeasure_vlasovMeasure {f : ℝ → Phase → ℝ} {t : ℝ} (hf : Integrable (f t)) :
    IsFiniteMeasure (vlasovMeasure f t) :=
  isFiniteMeasure_withDensity_ofReal hf.2

/-- **Sup bound for the adjoint family at `s = 0`** (rev3 L2188-2206, B.7.1): the `j = 0` bound
`sup_s ‖b_s‖_∞ ≲ ‖ζ‖_∞` of `adjoint_bounds`, transferred to any adjoint family by
`adjoint_unique` at `s = 0 ∈ (-1, T+1)`. -/
theorem IsAdjointFamily.abs_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) →
      ∀ M : ℝ, (∀ z, |ζ z| ≤ M) → ∀ z, |b t ζ 0 z| ≤ C * M := by
  obtain ⟨C, hC, hsol⟩ := adjoint_bounds ω hω T hT W n fin hfin
  refine ⟨C, hC, fun t ht ζ hζ M hM z => ?_⟩
  obtain ⟨b', hb'sol, hb'C2, hb'0⟩ := hsol f hf hf0 t ht ζ hζ
  obtain ⟨hbsol, hbC2⟩ := hb t ht ζ hζ
  obtain ⟨Λ, hΛ⟩ := hζ
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have heq := adjoint_unique ω hω T hT W n fin hfin f hf hf0 t ht ζ (b t ζ) b' hbsol hbC2 hb'sol
    ⟨C * Λ, hb'C2 Λ hΛ⟩ 0 h0
  rw [heq]
  exact hb'0 M hM 0 ⟨by norm_num, by linarith⟩ z

/-- `z ↦ b_0^{t,ζ}(z)` is continuous (`C²` at `s = 0`, `AdjointC2b`; B.7.7 helper). -/
theorem IsAdjointFamily.continuous_zero {ω : ℝ} {f : ℝ → Phase → ℝ} {T : ℝ}
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {ζ : Phase → ℝ} (hζ : ∃ Λ : ℝ, IsC2Bounded Λ ζ) :
    Continuous (b t ζ 0) := by
  obtain ⟨-, Λ, hΛ⟩ := hb t ht ζ hζ
  have hT : 0 ≤ T := ht.1.trans ht.2
  exact (hΛ.contDiff 0 ⟨by norm_num, by linarith⟩).continuous

/-- **Continuity in the frequency** of `ξ ↦ b_0^{t,g_ξ}(z)` for a family of `C²_b` tests `g_ξ`,
bounded by `1`, continuous in `ξ` (B.7.7): by `adjoint_signed_kernel` (rev3 L2258-2263),
`b_0^{t,ζ}(z) = ∫ ζ dμ⁺ - ∫ ζ dμ⁻` with finite measures independent of `ζ`, and dominated
convergence. -/
theorem IsAdjointFamily.continuous_freq {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {g : Phase → Phase → ℝ}
    (hg : ∀ ξ, ∃ Λ : ℝ, IsC2Bounded Λ (g ξ)) (hgb : ∀ ξ w, |g ξ w| ≤ 1)
    (hgc : Continuous (fun p : Phase × Phase => g p.1 p.2)) (z : Phase) :
    Continuous (fun ξ => b t (g ξ) 0 z) := by
  obtain ⟨C, -, hK⟩ := adjoint_signed_kernel ω hω T hT W n fin hfin
  obtain ⟨μp, μn, hp, hn, -, hrep⟩ := hK f hf hf0 b hb t ht z
  have e : (fun ξ => b t (g ξ) 0 z) = fun ξ => ∫ w, g ξ w ∂μp - ∫ w, g ξ w ∂μn :=
    funext fun ξ => hrep (g ξ) (hg ξ)
  have hgm : ∀ ξ, Continuous (g ξ) := fun ξ =>
    hgc.comp (continuous_const.prodMk continuous_id)
  have hgw : ∀ w, Continuous fun ξ => g ξ w := fun w =>
    hgc.comp (continuous_id.prodMk continuous_const)
  rw [e]
  refine Continuous.sub ?_ ?_
  · exact continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun ξ => (hgm ξ).aestronglyMeasurable)
      (fun ξ => ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hgb ξ w)
      (integrable_const 1) (ae_of_all _ hgw)
  · exact continuous_of_dominated (bound := fun _ => (1 : ℝ))
      (fun ξ => (hgm ξ).aestronglyMeasurable)
      (fun ξ => ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hgb ξ w)
      (integrable_const 1) (ae_of_all _ hgw)

/-- `|⟨𝒵_N(s), φ⟩| ≤ N^{-1/2} N (A + A μ_s(ℝ⁶))` for `|φ| ≤ A` (B.7.7 helper). -/
theorem abs_fluctPairing_le {f : ℝ → Phase → ℝ} {s : ℝ}
    [IsFiniteMeasure (vlasovMeasure f s)] {φ : Phase → ℝ} {A : ℝ} (hφ : ∀ z, |φ z| ≤ A)
    {N : ℕ} (Z : Config N) :
    |fluctPairing f φ s Z| ≤
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N * (A + A * (vlasovMeasure f s).real Set.univ)) := by
  unfold fluctPairing fluctSum
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hI : |∫ z, φ z ∂vlasovMeasure f s| ≤ A * (vlasovMeasure f s).real Set.univ := by
    have := norm_integral_le_of_norm_le_const (μ := vlasovMeasure f s) (f := φ) (C := A)
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hφ z)
    rwa [Real.norm_eq_abs] at this
  have hi : ∀ i, |φ (Z i) - ∫ z, φ z ∂vlasovMeasure f s| ≤
      A + A * (vlasovMeasure f s).real Set.univ := fun i =>
    (abs_sub _ _).trans (add_le_add (hφ _) hI)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Uniform bound for `𝒴̂_N(t)`** (rev3 L2188-2206, B.7.7): `|𝒴̂_N(t)(ξ)| ≤ B` for all
`t ∈ [0,T]`, `Z₀`, `ξ` (`IsAdjointFamily.abs_le` with `|cos|, |sin| ≤ 1`, and `f_0 dz` finite). -/
theorem linFluctFourier_bounded_uniform {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) (N : ℕ) :
    ∃ B : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (Z₀ : Config N) (ξ : Phase),
      ‖linFluctFourier f b t Z₀ ξ‖ ≤ B := by
  obtain ⟨C, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  have : IsFiniteMeasure (vlasovMeasure f 0) := isFiniteMeasure_vlasovMeasure (hf.integrable 0)
  set K : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) *
    (N * (C * 1 + C * 1 * (vlasovMeasure f 0).real Set.univ)) with hK
  refine ⟨K + K, fun t ht Z₀ ξ => ?_⟩
  have h1 : |linFluctPairing f b t (cosTest ξ) Z₀| ≤ K :=
    abs_fluctPairing_le (fun z => hbd t ht _ (isC2Bounded_cosTest ξ) 1 (abs_cosTest_le_one ξ) z) Z₀
  have h2 : |linFluctPairing f b t (sinTest ξ) Z₀| ≤ K :=
    abs_fluctPairing_le (fun z => hbd t ht _ (isC2Bounded_sinTest ξ) 1 (abs_sinTest_le_one ξ) z) Z₀
  unfold linFluctFourier
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact add_le_add h1 h2

/-- Continuity in `ξ` of `⟨𝒴_N(t), g_ξ⟩ = ⟨𝒵_N(0), b_0^{t,g_ξ}⟩` for a continuous family of
`C²_b` tests bounded by `1` (B.7.7 helper). -/
theorem continuous_linFluctPairing_freq {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {g : Phase → Phase → ℝ}
    (hg : ∀ ξ, ∃ Λ : ℝ, IsC2Bounded Λ (g ξ)) (hgb : ∀ ξ w, |g ξ w| ≤ 1)
    (hgc : Continuous (fun p : Phase × Phase => g p.1 p.2)) {N : ℕ} (Z₀ : Config N) :
    Continuous (fun ξ => linFluctPairing f b t (g ξ) Z₀) := by
  obtain ⟨C, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  have : IsFiniteMeasure (vlasovMeasure f 0) := isFiniteMeasure_vlasovMeasure (hf.integrable 0)
  have hfreq := hb.continuous_freq hω hT hfin hf hf0 ht hg hgb hgc
  have hint : Continuous fun ξ => ∫ z, b t (g ξ) 0 z ∂vlasovMeasure f 0 :=
    continuous_of_dominated (bound := fun _ => C * 1)
      (fun ξ => (hb.continuous_zero ht (hg ξ)).aestronglyMeasurable)
      (fun ξ => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hbd t ht _ (hg ξ) 1 (hgb ξ) z)
      (integrable_const _) (ae_of_all _ hfreq)
  show Continuous fun ξ => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
    ∑ i, (b t (g ξ) 0 (Z₀ i) - ∫ z, b t (g ξ) 0 z ∂vlasovMeasure f 0)
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (hfreq (Z₀ i)).sub hint)

/-- **Continuity of `ξ ↦ 𝒴̂_N(t)(ξ)`** (B.7.7; rev3 L2258-2263 via `adjoint_signed_kernel`). -/
theorem continuous_linFluctFourier_freq {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    Continuous (linFluctFourier f b t Z₀) := by
  have hcos := continuous_linFluctPairing_freq hω hT hfin hf hf0 hb ht isC2Bounded_cosTest
    abs_cosTest_le_one continuous_cosTest_uncurry Z₀
  have hsin := continuous_linFluctPairing_freq hω hT hfin hf hf0 hb ht isC2Bounded_sinTest
    abs_sinTest_le_one continuous_sinTest_uncurry Z₀
  exact (Complex.continuous_ofReal.comp hcos).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp hsin))

/-- **Continuity of `Z₀ ↦ 𝒴̂_N(t)(ξ)`** for fixed `ξ` (B.7.7): `b_0^{t,cos⟨ξ,·⟩}`,
`b_0^{t,sin⟨ξ,·⟩}` are continuous (`AdjointC2b`). -/
theorem continuous_linFluctFourier_config {ω : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (N : ℕ) (ξ : Phase) :
    Continuous (fun Z₀ : Config N => linFluctFourier f b t Z₀ ξ) := by
  have key : ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) →
      Continuous (fun Z₀ : Config N => linFluctPairing f b t ζ Z₀) := by
    intro ζ hζ
    have hc := hb.continuous_zero ht hζ
    show Continuous fun Z₀ : Config N => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
      ∑ i, (b t ζ 0 (Z₀ i) - ∫ z, b t ζ 0 z ∂vlasovMeasure f 0)
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      (hc.comp (continuous_apply i)).sub continuous_const)
  exact (Complex.continuous_ofReal.comp (key _ (isC2Bounded_cosTest ξ))).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (key _ (isC2Bounded_sinTest ξ))))

end CoulombCutoff
