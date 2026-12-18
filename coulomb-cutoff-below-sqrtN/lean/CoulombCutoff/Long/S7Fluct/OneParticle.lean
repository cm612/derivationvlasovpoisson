module

public import CoulombCutoff.Long.S7Fluct.Shear
public import CoulombCutoff.Long.S7Fluct.ConvergenceAux
public import CoulombCutoff.Infra.Fluct.IidCLT
public import CoulombCutoff.Infra.Fluct.IidMoments
public import CoulombCutoff.Long.S7Fluct.PairingIdentity

/-!
# The one-particle summands of `𝒴_N` and `𝒴^♯_N` (rev3 §7)

Realises the "independent summands defining `Y^♯`" of the last paragraph of the proof of
Theorem 4 (rev3 L2307-2313; node B.7.7): `𝒴_N(t) = N^{-1/2} ∑_i ξ_t(Z_i)` with
`ξ_t(z) = b_0^{t,·}(z) - ∫ b_0^{t,·} f_in`, an element of `H^{-r}` given by its Fourier transform.

Lean form. The summand is the field of the one-point sample: `linFluctOne r f b t z :=
linFluctElement r f b t (fun _ : Fin 1 => z)` and `shearLinFluctOne` (sheared). Claims:
* `linFluctElement_eq_smul_sum`, `shearLinFluctElement_eq_smul_sum`: the decomposition
  `𝒴_N(t) = N^{-1/2} ∑_i ξ_t(Z_i)` in `H^{-r}` (`r > 3`; the Fourier transforms are bounded);
* `continuous_linFluctOne`, `continuous_shearLinFluctOne`: the summands are continuous in `z`;
* `integral_linFluctOne_eq_zero`, `integral_shearLinFluctOne_eq_zero`: they are centred under
  `f_in dz` (Fubini on the Fourier side, `integral_eq_zero_of_coeFn_ae_eq`);
* `adjointFamily_abs_le_uniform`, `norm_linFluctOne_le`: the summands are bounded in `H^{-r}`
  uniformly in `t ∈ [0,T]`, `z` and in the solution and adjoint family (the uniform Fourier bound
  of rev3 L2307-2308);
* `norm_shearLinFluctOne_sub_le`: `‖ξ♯_t(z) - ξ♯_s(z)‖_{H^{-r}} ≤ C |t - s|^θ` for
  `0 < θ < min(1, r - 3)` (rev3 L2309-2311: the Lipschitz estimate `adjoint_shear_lipschitz`
  interpolated with the sup bound, `|ŵ| ≤ min(2B, K|t-s|⟨ξ⟩) ≤ (2B)^{1-θ}(K|t-s|⟨ξ⟩)^θ`, and
  `∫ ⟨ξ⟩^{2θ - 2r} dξ < ∞`, `norm_hNeg_le_of_bound`);
* `exists_hNegPairing_clm`, `hNegPairing_linFluctOne`: the pairing with a smooth compactly
  supported test is a continuous linear functional, and `⟨ξ_t(z), φ⟩ = b_0^{t,φ}(z) - ∫ b_0^{t,φ} f_in`
  (from `hNegPairing_linFluctElement` at `N = 1`).

Differs from the paper: the paper does not separate these steps.

Main declarations: `linFluctOne`, `shearLinFluctOne`, `linFluctElement_eq_smul_sum`,
`shearLinFluctElement_eq_smul_sum`, `integral_linFluctOne_eq_zero`,
`integral_shearLinFluctOne_eq_zero`, `norm_linFluctOne_le`, `norm_shearLinFluctOne_sub_le`,
`exists_hNegPairing_clm`, `hNegPairing_linFluctOne`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Filter Topology

/-- The one-particle summand `ξ_t(z)` of `𝒴_N(t)`: the field of the one-point sample `z`
(B.7.7). -/
noncomputable def linFluctOne (r : ℝ) (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ)
    (t : ℝ) (z : Phase) : HNeg r :=
  linFluctElement r f b t (fun _ : Fin 1 => z)

/-- The one-particle summand `ξ♯_t(z)` of the sheared field `𝒴^♯_N(t)` (B.7.7). -/
noncomputable def shearLinFluctOne (r : ℝ) (f : ℝ → Phase → ℝ)
    (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : HNeg r :=
  shearLinFluctElement r f b t (fun _ : Fin 1 => z)

/-- The one-point pairing: `⟨𝒵_1(0), b_0^{t,φ}⟩ = b_0^{t,φ}(z) - ∫ b_0^{t,φ} f_0` (B.7.7). -/
theorem linFluctPairing_one (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ)
    (φ : Phase → ℝ) (z : Phase) :
    linFluctPairing f b t φ (fun _ : Fin 1 => z) = b t φ 0 z - ∫ w, b t φ 0 w ∂vlasovMeasure f 0 := by
  simp [linFluctPairing, fluctPairing, fluctSum]

/-- `⟨𝒴_N(t), φ⟩ = N^{-1/2} ∑_i ⟨𝒴_1(t)(Z_i), φ⟩` (B.7.7). -/
theorem linFluctPairing_eq_sum (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ)
    (φ : Phase → ℝ) {N : ℕ} (Z₀ : Config N) :
    linFluctPairing f b t φ Z₀ =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i, linFluctPairing f b t φ (fun _ : Fin 1 => Z₀ i) := by
  simp only [linFluctPairing_one]
  rfl

/-- `𝒴̂_N(t)(ξ) = N^{-1/2} ∑_i 𝒴̂_1(t)(Z_i)(ξ)` (B.7.7). -/
theorem linFluctFourier_eq_sum (f : ℝ → Phase → ℝ) (b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ) (t : ℝ)
    {N : ℕ} (Z₀ : Config N) (ξ : Phase) :
    linFluctFourier f b t Z₀ ξ = (((N : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑ i, linFluctFourier f b t (fun _ : Fin 1 => Z₀ i) ξ := by
  unfold linFluctFourier
  rw [linFluctPairing_eq_sum f b t (cosTest ξ) Z₀, linFluctPairing_eq_sum f b t (sinTest ξ) Z₀]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The coercion of a finite sum in `Lp` is a.e. the sum of the coercions (B.7.7 helper). -/
theorem lp_coeFn_finset_sum_ae {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {p : ENNReal} {μ : Measure α} {ι : Type*} (s : Finset ι) (u : ι → Lp E p μ) :
    (⇑(∑ i ∈ s, u i) : α → E) =ᵐ[μ] ∑ i ∈ s, ⇑(u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lp.coeFn_zero E p μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Lp.coeFn_add _ _).trans (EventuallyEq.add (EventuallyEq.refl _ _) ih)

/-- `𝒴_N(t)` is a.e. its Fourier transform (`r > 3`; B.7.7 helper). -/
theorem linFluctElement_ae_eq {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    (linFluctElement r f b t Z₀ : Phase → ℂ) =ᵐ[hNegWeight r] linFluctFourier f b t Z₀ := by
  unfold linFluctElement
  rw [dite_eq_left (memLp_linFluctFourier hr hω hT hfin hf hf0 hb ht Z₀)]
  exact MemLp.coeFn_toLp _

/-- `Y^♯` is in `L²((1+|ξ|²)^{-r} dξ)` (`r > 3`; B.7.7 helper). -/
theorem memLp_shearLinFluctFourier {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    MemLp (shearLinFluctFourier f b t Z₀) 2 (hNegWeight r) := by
  obtain ⟨B, hB⟩ := linFluctFourier_bounded_uniform hω hT hfin hf hf0 hb N
  have hvs : Continuous (vShear (-t) (id : Pos → Pos) : Phase → Phase) := by
    unfold vShear; fun_prop
  exact memLp_hNegWeight_of_bounded hr
    ((continuous_linFluctFourier_freq hω hT hfin hf hf0 hb ht Z₀).comp hvs).aestronglyMeasurable
    B (fun ξ => hB t ht Z₀ _)

/-- `𝒴^♯_N(t)` is a.e. its Fourier transform (`r > 3`; B.7.7 helper). -/
theorem shearLinFluctElement_ae_eq {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    (shearLinFluctElement r f b t Z₀ : Phase → ℂ) =ᵐ[hNegWeight r] shearLinFluctFourier f b t Z₀ := by
  unfold shearLinFluctElement
  rw [dite_eq_left (memLp_shearLinFluctFourier hr hω hT hfin hf hf0 hb ht Z₀)]
  exact MemLp.coeFn_toLp _

/-- **Decomposition** `𝒴_N(t) = N^{-1/2} ∑_i ξ_t(Z_i)` in `H^{-r}` (rev3 L309-310, L2307; B.7.7). -/
theorem linFluctElement_eq_smul_sum {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    linFluctElement r f b t Z₀ = ((N : ℝ) ^ (-(1 / 2 : ℝ))) • ∑ i, linFluctOne r f b t (Z₀ i) := by
  have hall : ∀ᵐ ξ ∂(hNegWeight r), ∀ i : Fin N,
      (linFluctOne r f b t (Z₀ i) : Phase → ℂ) ξ = linFluctFourier f b t (fun _ : Fin 1 => Z₀ i) ξ :=
    ae_all_iff.2 fun i => linFluctElement_ae_eq hr hω hT hfin hf hf0 hb ht _
  refine Lp.ext ?_
  filter_upwards [linFluctElement_ae_eq hr hω hT hfin hf hf0 hb ht Z₀,
    Lp.coeFn_smul ((N : ℝ) ^ (-(1 / 2 : ℝ))) (∑ i, linFluctOne r f b t (Z₀ i)),
    lp_coeFn_finset_sum_ae Finset.univ (fun i => linFluctOne r f b t (Z₀ i)), hall]
    with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, Finset.sum_apply, linFluctFourier_eq_sum, Complex.real_smul]
  simp only [h4]

/-- **Decomposition** `𝒴^♯_N(t) = N^{-1/2} ∑_i ξ♯_t(Z_i)` in `H^{-r}` (B.7.7). -/
theorem shearLinFluctElement_eq_smul_sum {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {N : ℕ} (Z₀ : Config N) :
    shearLinFluctElement r f b t Z₀ =
      ((N : ℝ) ^ (-(1 / 2 : ℝ))) • ∑ i, shearLinFluctOne r f b t (Z₀ i) := by
  have hall : ∀ᵐ ξ ∂(hNegWeight r), ∀ i : Fin N,
      (shearLinFluctOne r f b t (Z₀ i) : Phase → ℂ) ξ =
        shearLinFluctFourier f b t (fun _ : Fin 1 => Z₀ i) ξ :=
    ae_all_iff.2 fun i => shearLinFluctElement_ae_eq hr hω hT hfin hf hf0 hb ht _
  refine Lp.ext ?_
  filter_upwards [shearLinFluctElement_ae_eq hr hω hT hfin hf hf0 hb ht Z₀,
    Lp.coeFn_smul ((N : ℝ) ^ (-(1 / 2 : ℝ))) (∑ i, shearLinFluctOne r f b t (Z₀ i)),
    lp_coeFn_finset_sum_ae Finset.univ (fun i => shearLinFluctOne r f b t (Z₀ i)), hall]
    with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, Finset.sum_apply, Complex.real_smul]
  simp only [h4]
  exact linFluctFourier_eq_sum f b t Z₀ _

/-- `z ↦ ξ_t(z)` is continuous into `H^{-r}` (B.7.7). -/
theorem continuous_linFluctOne {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Continuous (linFluctOne r f b t) := by
  have h := (continuous_linFluctElement_config hr hω hT hfin hf hf0 hb ht 1).comp
    (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous fun z : Phase => z))
  exact h

/-- `z ↦ ξ♯_t(z)` is continuous into `H^{-r}` (B.7.7). -/
theorem continuous_shearLinFluctOne {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Continuous (shearLinFluctOne r f b t) := by
  have h := (continuous_shearLinFluctElement_joint hr hω hT hfin hf hf0 hb 1).comp
    ((continuous_pi fun _ : Fin 1 => (continuous_id : Continuous fun z : Phase => z)).prodMk
      (continuous_const : Continuous fun _ : Phase => (⟨t, ht⟩ : Set.Icc (0 : ℝ) T)))
  exact h

/-- **Uniform sup bound for the adjoint family** (rev3 L2188-2206, B.7.1): `|b_0^{t,ζ}| ≤ C M` for
`|ζ| ≤ M`, with `C` independent of the solution and of the adjoint family (`adjoint_bounds`,
`adjoint_unique`; the proof of `IsAdjointFamily.abs_le` with the quantifiers reordered). -/
theorem adjointFamily_abs_le_uniform {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) →
      ∀ M : ℝ, (∀ z, |ζ z| ≤ M) → ∀ z, |b t ζ 0 z| ≤ C * M := by
  obtain ⟨C, hC, hsol⟩ := adjoint_bounds ω hω T hT W n fin hfin
  refine ⟨C, hC, fun f hf hf0 b hb t ht ζ hζ M hM z => ?_⟩
  obtain ⟨b', hb'sol, hb'C2, hb'0⟩ := hsol f hf hf0 t ht ζ hζ
  obtain ⟨hbsol, hbC2⟩ := hb t ht ζ hζ
  obtain ⟨Λ, hΛ⟩ := hζ
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have heq := adjoint_unique ω hω T hT W n fin hfin f hf hf0 t ht ζ (b t ζ) b' hbsol hbC2 hb'sol
    ⟨C * Λ, hb'C2 Λ hΛ⟩ 0 h0
  rw [heq]
  exact hb'0 M hM 0 ⟨by norm_num, by linarith⟩ z

/-- The initial measure is `f_0 dz` (B.7.7 helper). -/
theorem vlasovMeasure_zero_eq {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} (hf0 : f 0 = fin) :
    vlasovMeasure f 0 = initialMeasure fin := by
  unfold vlasovMeasure initialMeasure; rw [hf0]

/-- `|b_0^{t,ζ}(z) - ∫ b_0^{t,ζ} f_0| ≤ 2 C` for `|ζ| ≤ 1` (B.7.7 helper). -/
theorem abs_linFluctPairing_one_le {f : ℝ → Phase → ℝ} {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)] {t : ℝ} {ζ : Phase → ℝ} {C : ℝ}
    (hbd : ∀ z, |b t ζ 0 z| ≤ C) (z : Phase) :
    |linFluctPairing f b t ζ (fun _ : Fin 1 => z)| ≤ 2 * C := by
  rw [linFluctPairing_one]
  have hI : |∫ w, b t ζ 0 w ∂vlasovMeasure f 0| ≤ C := by
    have := norm_integral_le_of_norm_le_const (μ := vlasovMeasure f 0) (f := b t ζ 0) (C := C)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hbd w)
    simpa [Real.norm_eq_abs] using this
  calc _ ≤ |b t ζ 0 z| + |∫ w, b t ζ 0 w ∂vlasovMeasure f 0| := abs_sub _ _
    _ ≤ C + C := add_le_add (hbd z) hI
    _ = 2 * C := by ring

/-- **Centring on the Fourier side** (B.7.7 helper): if `u(z) ∈ L²(ν)` is a.e. `g(z, ·)` with `g`
jointly measurable and bounded, and `∫ g(z, ξ) dμ(z) = 0` for every `ξ`, then `∫ u dμ = 0`
(test against `v ∈ L²(ν)`: `⟨v, ∫ u⟩ = ∫∫ conj(v) g = ∫ conj(v(ξ)) ∫ g(z, ξ) dμ(z) dν(ξ) = 0`,
Fubini). -/
theorem integral_eq_zero_of_coeFn_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β} [IsFiniteMeasure ν]
    {u : α → Lp ℂ 2 ν} (hu : AEStronglyMeasurable u μ) {g : α → β → ℂ}
    (hg : Measurable (Function.uncurry g)) {B : ℝ} (hgB : ∀ z ξ, ‖g z ξ‖ ≤ B)
    (hug : ∀ z, (u z : β → ℂ) =ᵐ[ν] g z) (h0 : ∀ ξ, ∫ z, g z ξ ∂μ = 0) :
    ∫ z, u z ∂μ = 0 := by
  have hun : ∀ z, ‖u z‖ ≤ (measureUnivNNReal ν : ℝ) ^ (2 : ENNReal).toReal⁻¹ * max B 0 := fun z =>
    Lp.norm_le_of_ae_bound (le_max_right _ _) (by
      filter_upwards [hug z] with ξ h
      rw [h]; exact (hgB z ξ).trans (le_max_left _ _))
  have hui : Integrable u μ := Integrable.mono' (integrable_const _) hu (ae_of_all _ hun)
  have key : ∀ v : Lp ℂ 2 ν, inner ℂ v (∫ z, u z ∂μ) = 0 := by
    intro v
    rw [← integral_inner hui v]
    have e1 : ∀ z, inner ℂ v (u z) = ∫ ξ, (starRingEnd ℂ) ((v : β → ℂ) ξ) * g z ξ ∂ν := by
      intro z
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hug z] with ξ h
      rw [h, RCLike.inner_apply, mul_comm]
    simp_rw [e1]
    have hvi : Integrable (fun ξ => ‖(v : β → ℂ) ξ‖) ν :=
      ((Lp.memLp v).integrable one_le_two).norm
    have hvm : AEStronglyMeasurable (fun p : α × β => (starRingEnd ℂ) ((v : β → ℂ) p.2))
        (μ.prod ν) :=
      Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving
          (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)))
    have hint : Integrable (Function.uncurry fun z ξ => (starRingEnd ℂ) ((v : β → ℂ) ξ) * g z ξ)
        (μ.prod ν) := by
      refine Integrable.mono' ((hvi.const_mul (max B 0)).comp_snd μ) (hvm.mul hg.aestronglyMeasurable)
        (ae_of_all _ fun p => ?_)
      change ‖(starRingEnd ℂ) ((v : β → ℂ) p.2) * g p.1 p.2‖ ≤ max B 0 * ‖(v : β → ℂ) p.2‖
      rw [norm_mul, RCLike.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hgB p.1 p.2).trans (le_max_left _ _)) (norm_nonneg _)
    rw [integral_integral_swap hint]
    simp_rw [integral_const_mul, h0, mul_zero, integral_zero]
  exact (inner_self_eq_zero (𝕜 := ℂ)).1 (key _)

/-- `∫ (h - ∫ h dμ) dμ = 0` for a probability measure (B.7.7 helper). -/
theorem integral_sub_integral_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hi : Integrable h μ) :
    ∫ z, (h z - ∫ w, h w ∂μ) ∂μ = 0 := by
  rw [integral_sub hi (integrable_const _), integral_const]
  simp

/-- The adjoint solution `b_0^{t,ζ}` of a `C²_b` test bounded by `1` is integrable against a
finite measure (B.7.7 helper). -/
theorem IsAdjointFamily.integrable_zero {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {ζ : Phase → ℝ} (hζ : ∃ Λ : ℝ, IsC2Bounded Λ ζ)
    (hζ1 : ∀ z, |ζ z| ≤ 1) (μ : Measure Phase) [IsFiniteMeasure μ] :
    Integrable (b t ζ 0) μ := by
  obtain ⟨C, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  exact Integrable.mono' (integrable_const (C * 1)) (hb.continuous_zero ht hζ).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbd t ht ζ hζ 1 hζ1 z)

/-- The one-point Fourier transform is centred: `∫ 𝒴̂_1(t)(z)(ξ) f_0(z) dz = 0` (B.7.7). -/
theorem integral_linFluctFourier_one_eq_zero {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) (ξ : Phase) :
    ∫ z, linFluctFourier f b t (fun _ : Fin 1 => z) ξ ∂(vlasovMeasure f 0) = 0 := by
  have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  have hc := hb.integrable_zero hω hT hfin hf hf0 ht (isC2Bounded_cosTest ξ) (abs_cosTest_le_one ξ)
    (vlasovMeasure f 0)
  have hs := hb.integrable_zero hω hT hfin hf hf0 ht (isC2Bounded_sinTest ξ) (abs_sinTest_le_one ξ)
    (vlasovMeasure f 0)
  have i1 : Integrable (fun z => ((b t (cosTest ξ) 0 z -
      ∫ w, b t (cosTest ξ) 0 w ∂vlasovMeasure f 0 : ℝ) : ℂ)) (vlasovMeasure f 0) :=
    (hc.sub (integrable_const _)).ofReal
  have i2 : Integrable (fun z => Complex.I * ((b t (sinTest ξ) 0 z -
      ∫ w, b t (sinTest ξ) 0 w ∂vlasovMeasure f 0 : ℝ) : ℂ)) (vlasovMeasure f 0) :=
    (hs.sub (integrable_const _)).ofReal.const_mul _
  unfold linFluctFourier
  simp only [linFluctPairing_one]
  rw [integral_sub i1 i2, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_sub_integral_eq_zero hc, integral_sub_integral_eq_zero hs]
  simp

/-- `(z, ξ) ↦ 𝒴̂_1(t)(z)(ξ)` is jointly measurable (continuous in each variable; B.7.7 helper). -/
theorem measurable_linFluctFourier_one {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ}
    (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Measurable (Function.uncurry fun (z ξ : Phase) => linFluctFourier f b t (fun _ : Fin 1 => z) ξ) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ξ => (continuous_linFluctFourier_config hb ht 1 ξ).comp
      (continuous_pi fun _ : Fin 1 => (continuous_id : Continuous fun z : Phase => z)))
    (fun _ => (continuous_linFluctFourier_freq hω hT hfin hf hf0 hb ht _).measurable)

/-- `‖𝒴̂_1(t)(z)(ξ)‖ ≤ 4 C` for an adjoint family with sup bound `C` (B.7.7 helper). -/
theorem norm_linFluctFourier_one_le {f : ℝ → Phase → ℝ} {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)] {t C : ℝ}
    (hbd : ∀ ζ : Phase → ℝ, (∃ Λ : ℝ, IsC2Bounded Λ ζ) → ∀ M : ℝ, (∀ z, |ζ z| ≤ M) →
      ∀ z, |b t ζ 0 z| ≤ C * M) (z ξ : Phase) :
    ‖linFluctFourier f b t (fun _ : Fin 1 => z) ξ‖ ≤ 4 * C := by
  have h1 := abs_linFluctPairing_one_le (f := f)
    (fun w => by simpa using hbd _ (isC2Bounded_cosTest ξ) 1 (abs_cosTest_le_one ξ) w) z
  have h2 := abs_linFluctPairing_one_le (f := f)
    (fun w => by simpa using hbd _ (isC2Bounded_sinTest ξ) 1 (abs_sinTest_le_one ξ) w) z
  unfold linFluctFourier
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  linarith

/-- The one-particle summand is centred: `∫ ξ_t(z) f_in(z) dz = 0` in `H^{-r}` (B.7.7). -/
theorem integral_linFluctOne_eq_zero {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫ z, linFluctOne r f b t z ∂(initialMeasure fin) = 0 := by
  rw [← vlasovMeasure_zero_eq hf0]
  have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  have := isFiniteMeasure_hNegWeight hr
  obtain ⟨C, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  exact integral_eq_zero_of_coeFn_ae_eq
    (continuous_linFluctOne hr hω hT hfin hf hf0 hb ht).aestronglyMeasurable
    (measurable_linFluctFourier_one hω hT hfin hf hf0 hb ht)
    (fun z ξ => norm_linFluctFourier_one_le (hbd t ht) z ξ)
    (fun z => linFluctElement_ae_eq hr hω hT hfin hf hf0 hb ht _)
    (integral_linFluctFourier_one_eq_zero hω hT hfin hf hf0 hb ht)

/-- `ξ♯_t(z)` is a.e. its Fourier transform (B.7.7 helper). -/
theorem shearLinFluctOne_ae_eq {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    (shearLinFluctOne r f b t z : Phase → ℂ) =ᵐ[hNegWeight r]
      shearLinFluctFourier f b t (fun _ : Fin 1 => z) :=
  shearLinFluctElement_ae_eq hr hω hT hfin hf hf0 hb ht _

/-- The sheared one-particle summand is centred: `∫ ξ♯_t(z) f_in(z) dz = 0` (B.7.7). -/
theorem integral_shearLinFluctOne_eq_zero {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫ z, shearLinFluctOne r f b t z ∂(initialMeasure fin) = 0 := by
  rw [← vlasovMeasure_zero_eq hf0]
  have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  have := isFiniteMeasure_hNegWeight hr
  obtain ⟨C, -, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  have hvs : Measurable (vShear (-t) (id : Pos → Pos) : Phase → Phase) := by
    have : Continuous (vShear (-t) (id : Pos → Pos) : Phase → Phase) := by
      unfold vShear; fun_prop
    exact this.measurable
  have hm := (measurable_linFluctFourier_one hω hT hfin hf hf0 hb ht).comp
    (measurable_fst.prodMk (hvs.comp measurable_snd))
  exact integral_eq_zero_of_coeFn_ae_eq
    (g := fun z ξ => shearLinFluctFourier f b t (fun _ : Fin 1 => z) ξ)
    (continuous_shearLinFluctOne hr hω hT hfin hf hf0 hb ht).aestronglyMeasurable hm
    (fun z _ => norm_linFluctFourier_one_le (hbd t ht) z _)
    (fun z => shearLinFluctOne_ae_eq hr hω hT hfin hf hf0 hb ht z)
    (fun ξ => integral_linFluctFourier_one_eq_zero hω hT hfin hf hf0 hb ht _)

/-- **Weighted bound for the norm of `H^{-r}`** (B.7.7 helper): if `|û(ξ)| ≤ K (1+|ξ|²)^{(r-s)/2}`
a.e. with `s > 3`, then `‖u‖_{H^{-r}} ≤ K (∫ (1+|ξ|²)^{-s} dξ)^{1/2}`. -/
theorem norm_hNeg_le_of_bound {r s : ℝ} (hs : 3 < s) (u : HNeg r) {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ᵐ ξ ∂(hNegWeight r), ‖(u : Phase → ℂ) ξ‖ ≤ K * (1 + phaseNormSq ξ) ^ ((r - s) / 2)) :
    ‖u‖ ≤ K * Real.sqrt ((hNegWeight s).real Set.univ) := by
  have := isFiniteMeasure_hNegWeight hs
  have hpos : ∀ ξ, 0 < 1 + phaseNormSq ξ := fun ξ => by unfold phaseNormSq; positivity
  have hρm : ∀ q : ℝ, Measurable fun ξ : Phase => ENNReal.ofReal ((1 + phaseNormSq ξ) ^ q) := by
    intro q; unfold phaseNormSq; fun_prop
  have hρm' : Measurable fun ξ : Phase => ENNReal.ofReal (K ^ 2 * (1 + phaseNormSq ξ) ^ (r - s)) := by
    unfold phaseNormSq; fun_prop
  have h1 : ∫⁻ ξ, ‖(u : Phase → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂(hNegWeight r) ≤
      ENNReal.ofReal (K ^ 2) * hNegWeight s Set.univ := by
    calc ∫⁻ ξ, ‖(u : Phase → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂(hNegWeight r)
        ≤ ∫⁻ ξ, ENNReal.ofReal (K ^ 2 * (1 + phaseNormSq ξ) ^ (r - s)) ∂(hNegWeight r) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hu] with ξ hξ
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : ‖(u : Phase → ℂ) ξ‖ ^ (2 : ℝ) ≤
              (K * (1 + phaseNormSq ξ) ^ ((r - s) / 2)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) hξ (by norm_num)
          refine h2.trans (le_of_eq ?_)
          rw [Real.mul_rpow hK (Real.rpow_nonneg (hpos ξ).le _), ← Real.rpow_mul (hpos ξ).le,
            Real.rpow_two, show (r - s) / 2 * 2 = r - s by ring]
      _ = ∫⁻ ξ, ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r)) *
            ENNReal.ofReal (K ^ 2 * (1 + phaseNormSq ξ) ^ (r - s)) := by
          rw [hNegWeight, lintegral_withDensity_eq_lintegral_mul _ (hρm _) hρm']
          rfl
      _ = ∫⁻ ξ, ENNReal.ofReal (K ^ 2) * ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-s)) := by
          refine lintegral_congr fun ξ => ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hpos ξ).le _),
            ← ENNReal.ofReal_mul (sq_nonneg K)]
          congr 1
          have e : (1 + phaseNormSq ξ) ^ (-r) * (1 + phaseNormSq ξ) ^ (r - s) =
              (1 + phaseNormSq ξ) ^ (-s) := by
            rw [← Real.rpow_add (hpos ξ)]; ring_nf
          calc _ = K ^ 2 * ((1 + phaseNormSq ξ) ^ (-r) * (1 + phaseNormSq ξ) ^ (r - s)) := by ring
            _ = _ := by rw [e]
      _ = ENNReal.ofReal (K ^ 2) * hNegWeight s Set.univ := by
          rw [lintegral_const_mul _ (hρm _), hNegWeight, withDensity_apply _ MeasurableSet.univ,
            Measure.restrict_univ]
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have e2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [e2]
  calc (∫⁻ ξ, ‖(u : Phase → ℂ) ξ‖ₑ ^ (2 : ℝ) ∂(hNegWeight r)) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (K ^ 2) * hNegWeight s Set.univ) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ENNReal.ofReal (K * Real.sqrt ((hNegWeight s).real Set.univ)) := by
      rw [← ofReal_measureReal (μ := hNegWeight s) (s := Set.univ) (measure_ne_top _ _),
        ← ENNReal.ofReal_mul (sq_nonneg K),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow (sq_nonneg K) measureReal_nonneg, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hK]

/-- Interpolation `x ≤ a^{1-θ} c^θ` for `0 ≤ x ≤ a`, `x ≤ c`, `0 ≤ θ ≤ 1` (B.7.7 helper). -/
theorem le_rpow_mul_rpow_of_le {x a c θ : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) (hc : x ≤ c)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : x ≤ a ^ (1 - θ) * c ^ θ := by
  have e : x = x ^ (1 - θ) * x ^ θ := by
    rw [← Real.rpow_add' hx (by norm_num : (1 : ℝ) - θ + θ ≠ 0)]; simp
  calc x = x ^ (1 - θ) * x ^ θ := e
    _ ≤ a ^ (1 - θ) * c ^ θ :=
      mul_le_mul (Real.rpow_le_rpow hx ha (by linarith)) (Real.rpow_le_rpow hx hc hθ0)
        (Real.rpow_nonneg hx _) (Real.rpow_nonneg (hx.trans ha) _)

/-- `|⟨𝒵_1(0), b_0^{t,φ}⟩ - ⟨𝒵_1(0), b_0^{s,ψ}⟩| ≤ 2 L` when `|b_0^{t,φ} - b_0^{s,ψ}| ≤ L`
(B.7.7 helper). -/
theorem abs_linFluctPairing_one_sub_le {f : ℝ → Phase → ℝ} {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)] {t s : ℝ} {φ ψ : Phase → ℝ} {L : ℝ}
    (hA : Integrable (b t φ 0) (vlasovMeasure f 0)) (hB : Integrable (b s ψ 0) (vlasovMeasure f 0))
    (hL : ∀ w, |b t φ 0 w - b s ψ 0 w| ≤ L) (z : Phase) :
    |linFluctPairing f b t φ (fun _ : Fin 1 => z) - linFluctPairing f b s ψ (fun _ : Fin 1 => z)| ≤
      2 * L := by
  rw [linFluctPairing_one, linFluctPairing_one]
  have hI : |∫ w, (b t φ 0 w - b s ψ 0 w) ∂vlasovMeasure f 0| ≤ L := by
    have := norm_integral_le_of_norm_le_const (μ := vlasovMeasure f 0)
      (f := fun w => b t φ 0 w - b s ψ 0 w) (C := L)
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hL w)
    simpa [Real.norm_eq_abs] using this
  rw [integral_sub hA hB] at hI
  calc _ = |(b t φ 0 z - b s ψ 0 z) -
        ((∫ w, b t φ 0 w ∂vlasovMeasure f 0) - ∫ w, b s ψ 0 w ∂vlasovMeasure f 0)| := by ring_nf
    _ ≤ |b t φ 0 z - b s ψ 0 z| +
        |(∫ w, b t φ 0 w ∂vlasovMeasure f 0) - ∫ w, b s ψ 0 w ∂vlasovMeasure f 0| := abs_sub _ _
    _ ≤ L + L := add_le_add (hL z) hI
    _ = 2 * L := by ring

/-- **Hölder increments of the sheared summands** (rev3 L2309-2311, R3.7.7; B.7.7): for `r > 3`
and `0 < θ < min(1, r-3)` there is `M₀` with `‖ξ♯_t(z) - ξ♯_s(z)‖_{H^{-r}} ≤ M₀ |t - s|^θ` for all
`t, s ∈ [0,T]`, `z`, uniformly in the solution and the adjoint family. On the Fourier side the
increment is `≤ 8 C_B` (sup bound) and `≤ 4 C_L |t - s| ⟨ξ⟩` (`adjoint_shear_lipschitz`), hence
`≤ (8 C_B)^{1-θ} (4 C_L)^θ |t-s|^θ (1+|ξ|²)^{θ/2}`, and `∫ (1+|ξ|²)^{θ-r} dξ < ∞`
(`norm_hNeg_le_of_bound` with `s = r - θ > 3`). -/
theorem norm_shearLinFluctOne_sub_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {r θ : ℝ}
    (hr : 3 < r) (hθ0 : 0 < θ) (hθ : θ < min 1 (r - 3)) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
        ‖shearLinFluctOne r f b t z - shearLinFluctOne r f b s z‖ ≤ M₀ * |t - s| ^ θ := by
  obtain ⟨CB, hCB, hbd⟩ := adjointFamily_abs_le_uniform hω hT hfin
  obtain ⟨CL, hCL, hlip⟩ := adjoint_shear_lipschitz ω hω T hT W n fin hfin
  have hθ1 : θ < 1 := lt_of_lt_of_le hθ (min_le_left _ _)
  have hθr : θ < r - 3 := lt_of_lt_of_le hθ (min_le_right _ _)
  set K : ℝ := (8 * CB) ^ (1 - θ) * (4 * CL) ^ θ with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * Real.sqrt ((hNegWeight (r - θ)).real Set.univ), by positivity, ?_⟩
  intro f hf hf0 b hb t ht s hs z
  have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  have hpos : ∀ ξ, 0 < 1 + phaseNormSq ξ := fun ξ => by unfold phaseNormSq; positivity
  have hc2c : ∀ (τ : ℝ) (ξ : Phase), ∃ Λ : ℝ, IsC2Bounded Λ (shearCos τ ξ) := fun τ ξ => by
    rw [shearCos_eq_cosTest]; exact isC2Bounded_cosTest _
  have hc2s : ∀ (τ : ℝ) (ξ : Phase), ∃ Λ : ℝ, IsC2Bounded Λ (shearSin τ ξ) := fun τ ξ => by
    rw [shearSin_eq_sinTest]; exact isC2Bounded_sinTest _
  have hc1 : ∀ (τ : ℝ) (ξ w : Phase), |shearCos τ ξ w| ≤ 1 := fun τ ξ w => by
    rw [shearCos_eq_cosTest]; exact abs_cosTest_le_one _ _
  have hs1 : ∀ (τ : ℝ) (ξ w : Phase), |shearSin τ ξ w| ≤ 1 := fun τ ξ w => by
    rw [shearSin_eq_sinTest]; exact abs_sinTest_le_one _ _
  set G : Phase → ℂ := fun ξ => shearLinFluctFourier f b t (fun _ : Fin 1 => z) ξ -
    shearLinFluctFourier f b s (fun _ : Fin 1 => z) ξ with hGdef
  have hGsup : ∀ ξ, ‖G ξ‖ ≤ 8 * CB := by
    intro ξ
    have h1 := norm_linFluctFourier_one_le (f := f) (hbd f hf hf0 b hb t ht) z (vShear (-t) id ξ)
    have h2 := norm_linFluctFourier_one_le (f := f) (hbd f hf hf0 b hb s hs) z (vShear (-s) id ξ)
    calc ‖G ξ‖ ≤ ‖shearLinFluctFourier f b t (fun _ : Fin 1 => z) ξ‖ +
          ‖shearLinFluctFourier f b s (fun _ : Fin 1 => z) ξ‖ := norm_sub_le _ _
      _ ≤ 4 * CB + 4 * CB := add_le_add h1 h2
      _ = 8 * CB := by ring
  have hGlip : ∀ ξ, ‖G ξ‖ ≤ 4 * CL * |t - s| * phaseBr ξ := by
    intro ξ
    have hcos := abs_linFluctPairing_one_sub_le (f := f)
      (hb.integrable_zero hω hT hfin hf hf0 ht (hc2c t ξ) (hc1 t ξ) _)
      (hb.integrable_zero hω hT hfin hf hf0 hs (hc2c s ξ) (hc1 s ξ) _)
      (fun w => (hlip f hf hf0 b hb t ht s hs ξ w).1) z
    have hsin := abs_linFluctPairing_one_sub_le (f := f)
      (hb.integrable_zero hω hT hfin hf hf0 ht (hc2s t ξ) (hs1 t ξ) _)
      (hb.integrable_zero hω hT hfin hf hf0 hs (hc2s s ξ) (hs1 s ξ) _)
      (fun w => (hlip f hf hf0 b hb t ht s hs ξ w).2) z
    have e : G ξ = ((linFluctPairing f b t (shearCos t ξ) (fun _ : Fin 1 => z) -
        linFluctPairing f b s (shearCos s ξ) (fun _ : Fin 1 => z) : ℝ) : ℂ) -
        Complex.I * ((linFluctPairing f b t (shearSin t ξ) (fun _ : Fin 1 => z) -
        linFluctPairing f b s (shearSin s ξ) (fun _ : Fin 1 => z) : ℝ) : ℂ) := by
      rw [hGdef]
      simp only
      rw [shearLinFluctFourier_eq, shearLinFluctFourier_eq]
      push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    linarith
  have hG : ∀ ξ, ‖G ξ‖ ≤ (K * |t - s| ^ θ) * (1 + phaseNormSq ξ) ^ ((r - (r - θ)) / 2) := by
    intro ξ
    have hi := le_rpow_mul_rpow_of_le (norm_nonneg (G ξ)) (hGsup ξ) (hGlip ξ) hθ0.le hθ1.le
    refine hi.trans (le_of_eq ?_)
    have hbr : phaseBr ξ ^ θ = (1 + phaseNormSq ξ) ^ (θ / 2) := by
      rw [phaseBr, Real.sqrt_eq_rpow, ← Real.rpow_mul (hpos ξ).le]; ring_nf
    have e : (4 * CL * |t - s| * phaseBr ξ) ^ θ =
        (4 * CL) ^ θ * |t - s| ^ θ * (1 + phaseNormSq ξ) ^ (θ / 2) := by
      rw [Real.mul_rpow (by positivity) (by unfold phaseBr; positivity),
        Real.mul_rpow (by positivity) (abs_nonneg _), hbr]
    rw [e, hKdef, show (r - (r - θ)) / 2 = θ / 2 by ring]
    ring
  have hu : ∀ᵐ ξ ∂(hNegWeight r),
      ‖((shearLinFluctOne r f b t z - shearLinFluctOne r f b s z : HNeg r) : Phase → ℂ) ξ‖ ≤
        (K * |t - s| ^ θ) * (1 + phaseNormSq ξ) ^ ((r - (r - θ)) / 2) := by
    filter_upwards [Lp.coeFn_sub (shearLinFluctOne r f b t z) (shearLinFluctOne r f b s z),
      shearLinFluctOne_ae_eq hr hω hT hfin hf hf0 hb ht z,
      shearLinFluctOne_ae_eq hr hω hT hfin hf hf0 hb hs z] with ξ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    exact hG ξ
  have hb' := norm_hNeg_le_of_bound (s := r - θ) (by linarith) _ (by positivity) hu
  calc _ ≤ K * |t - s| ^ θ * Real.sqrt ((hNegWeight (r - θ)).real Set.univ) := hb'
    _ = K * Real.sqrt ((hNegWeight (r - θ)).real Set.univ) * |t - s| ^ θ := by ring

/-- `‖ξ_t(z)‖_{H^{-r}} ≤ B` uniformly in `t ∈ [0,T]` and `z` (the uniform Fourier bound,
rev3 L2307-2308; B.7.7). -/
theorem norm_linFluctOne_le {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, ‖linFluctOne r f b t z‖ ≤ B := by
  obtain ⟨C, hC, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  refine ⟨4 * C * Real.sqrt ((hNegWeight r).real Set.univ), by positivity, fun t ht z => ?_⟩
  refine norm_hNeg_le_of_bound (s := r) hr _ (by positivity) ?_
  filter_upwards [linFluctElement_ae_eq hr hω hT hfin hf hf0 hb ht (fun _ : Fin 1 => z)] with ξ h
  change ‖(linFluctElement r f b t (fun _ : Fin 1 => z) : Phase → ℂ) ξ‖ ≤ _
  rw [h, sub_self, zero_div, Real.rpow_zero, mul_one]
  exact norm_linFluctFourier_one_le (hbd t ht) z ξ

/-- `‖ξ♯_t(z)‖_{H^{-r}} ≤ B` uniformly in `t ∈ [0,T]` and `z` (B.7.7). -/
theorem norm_shearLinFluctOne_le {r : ℝ} (hr : 3 < r) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ}
    (hb : IsAdjointFamily ω f T b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase, ‖shearLinFluctOne r f b t z‖ ≤ B := by
  obtain ⟨C, hC, hbd⟩ := hb.abs_le hω hT hfin hf hf0
  have := isProbabilityMeasure_vlasovMeasure_long hω hfin hf hf0 0
  refine ⟨4 * C * Real.sqrt ((hNegWeight r).real Set.univ), by positivity, fun t ht z => ?_⟩
  refine norm_hNeg_le_of_bound (s := r) hr _ (by positivity) ?_
  filter_upwards [shearLinFluctOne_ae_eq hr hω hT hfin hf hf0 hb ht z] with ξ h
  rw [h, sub_self, zero_div, Real.rpow_zero, mul_one]
  exact norm_linFluctFourier_one_le (hbd t ht) z _

/-- A smooth compactly supported test is in the `C²_b` ball of some radius (B.7.7 helper). -/
theorem isC2Bounded_of_contDiff_hasCompactSupport {ψ : Phase → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∃ Λ : ℝ, IsC2Bounded Λ ψ := by
  have hb : ∀ k : ℕ, ∃ C, ∀ z, ‖iteratedFDeriv ℝ k ψ z‖ ≤ C := fun k =>
    (hψc.iteratedFDeriv k).exists_bound_of_continuous
      (hψ.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)))
  obtain ⟨C0, h0⟩ := hb 0
  obtain ⟨C1, h1⟩ := hb 1
  obtain ⟨C2, h2⟩ := hb 2
  refine ⟨max C0 (max C1 C2), hψ.of_le (WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)),
    fun k hk z => ?_⟩
  interval_cases k
  · exact (h0 z).trans (le_max_left _ _)
  · exact (h1 z).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 z).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The pairing with a smooth compactly supported test is `u ↦ (2π)^{-6} Re ⟨G, u⟩` for some
`G ∈ H^{-r}`, `r > 3` (the computation in `continuous_hNegPairing`; B.I7.1, B.7.7). -/
theorem exists_hNegPairing_eq_inner {r : ℝ} (hr : 3 < r) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∃ G : HNeg r, ∀ u : HNeg r,
      hNegPairing r u φ = (2 * Real.pi) ^ (-(6 : ℝ)) * (inner ℂ G u).re := by
  have := isFiniteMeasure_hNegWeight hr
  have hr0 : 0 ≤ r := by linarith
  have hpos : ∀ ξ, 0 < 1 + phaseNormSq ξ := fun ξ => by unfold phaseNormSq; positivity
  set g : Phase → ℂ := fun ξ => phaseFourier φ ξ * (((1 + phaseNormSq ξ) ^ r : ℝ) : ℂ) with hg
  have hFc := continuous_phaseFourier hφ.continuous hφc
  have hpc : Continuous fun ξ : Phase => 1 + phaseNormSq ξ := by unfold phaseNormSq; fun_prop
  have hgc : Continuous g := hFc.mul (Complex.continuous_ofReal.comp
    (hpc.rpow_const fun ξ => Or.inl (hpos ξ).ne'))
  obtain ⟨C, hC⟩ := phaseFourier_decay hφ hφc ⌈r⌉₊
  have hgb : ∀ ξ, ‖g ξ‖ ≤ C := by
    intro ξ
    rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (hpos ξ).le _)]
    refine le_trans ?_ (hC ξ)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hpos ξ, show 0 ≤ phaseNormSq ξ by unfold phaseNormSq; positivity]) (Nat.le_ceil r)
  have hgm : MemLp g 2 (hNegWeight r) := memLp_hNegWeight_of_bounded hr hgc.aestronglyMeasurable C hgb
  set G : HNeg r := hgm.toLp g with hG
  have key : ∀ u : HNeg r, hNegPairing r u φ = (2 * Real.pi) ^ (-(6 : ℝ)) * (inner ℂ G u).re := by
    intro u
    unfold hNegPairing
    congr 2
    rw [MeasureTheory.L2.inner_def]
    have hae : ∀ᵐ ξ ∂(hNegWeight r), inner ℂ (G ξ) (u ξ) = (starRingEnd ℂ) (g ξ) * u ξ := by
      filter_upwards [MemLp.coeFn_toLp hgm] with ξ hξ
      rw [hξ]; simp [mul_comm]
    have hwint : ∀ F : Phase → ℂ, ∫ ξ, F ξ ∂(hNegWeight r) =
        ∫ ξ, (ENNReal.ofReal ((1 + phaseNormSq ξ) ^ (-r))).toReal • F ξ :=
      fun F => integral_withDensity_eq_integral_toReal_smul
        (by unfold phaseNormSq; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) F
    rw [integral_congr_ae hae, hwint]
    congr 1
    funext ξ
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (hpos ξ).le _), hg]
    simp only [map_mul, Complex.conj_ofReal]
    rw [Complex.real_smul]
    have h1 : ((1 + phaseNormSq ξ) ^ (-r) : ℝ) * (1 + phaseNormSq ξ) ^ r = 1 := by
      rw [← Real.rpow_add (hpos ξ)]; simp
    calc u ξ * (starRingEnd ℂ) (phaseFourier φ ξ)
        = (((1 + phaseNormSq ξ) ^ (-r) * (1 + phaseNormSq ξ) ^ r : ℝ) : ℂ) * (u ξ * (starRingEnd ℂ) (phaseFourier φ ξ)) := by rw [h1]; simp
      _ = _ := by push_cast; ring
  exact ⟨G, key⟩

/-- **The pairing with a test function is a continuous linear functional** on `H^{-r}`, `r > 3`
(B.I7.1, B.7.7). -/
theorem exists_hNegPairing_clm {r : ℝ} (hr : 3 < r) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∃ L : HNeg r →L[ℝ] ℝ, ∀ u : HNeg r, L u = hNegPairing r u φ := by
  obtain ⟨G, hG⟩ := exists_hNegPairing_eq_inner hr hφ hφc
  refine ⟨(2 * Real.pi) ^ (-(6 : ℝ)) • (Complex.reCLM.comp ((innerSL ℂ G).restrictScalars ℝ)),
    fun u => ?_⟩
  rw [hG]
  simp [innerSL_apply_apply]

/-- `⟨ξ_t(z), φ⟩ = b_0^{t,φ}(z) - ∫ b_0^{t,φ} f_0` (rev3 L309-310 at `N = 1`, from
`hNegPairing_linFluctElement`; B.7.7). -/
theorem hNegPairing_linFluctOne {r : ℝ} (hr : 3 < r) {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {T : ℝ} (hT : 0 < T) {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ} (hb : IsAdjointFamily ω f T b)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) (z : Phase) :
    hNegPairing r (linFluctOne r f b t z) φ = b t φ 0 z - ∫ w, b t φ 0 w ∂vlasovMeasure f 0 := by
  rw [linFluctOne, hNegPairing_linFluctElement hr hω hT hfin hf hf0 hb ht hφ hφc,
    linFluctPairing_one]

end CoulombCutoff
