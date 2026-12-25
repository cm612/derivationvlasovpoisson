module

public import ChaosF.Final.Proofs.CltAbs
public import ChaosF.Final.Proofs.AdjDefs
public import ChaosF.Setting.Law
public import ChaosF.Final.Proofs.TagCore

/-! # CLT: assembly of `main_clt` (`clt_of`, Coulomb-739.tex L11669-11716), prefix `clt_`

The statement `CltConclusion` of `Further.lean` is copied verbatim (`clt_Conclusion`, with the adjoint objects `adj_*` of `AdjDefs`),
and so are `fluctuationPairing`, `WeakGood` and `fluctuationVector`/`limitCovariance` (`clt_*`).

`clt_of` takes as hypotheses the density at time `0`, the weak bound `hWeak` (for the adjoint tests, all `K > 0` and `pad' ∈ (0,pad]`)
and the existence and uniqueness of the adjoint solutions `hAdj`. Proof: choose `φ_j` from `hAdj`; `L_f φ_j = 0` on `[0,T]` so that
`WeakGood` at `t = τ_j` says `|⟨ν_N(τ_j), ψ_j⟩ - ⟨ν_N(0), φ_j(0)⟩| ≤ C p/N`, hence the remainder `√N` times this is `≤ C p/√N → 0`
outside a set of probability `≤ Σ_j C_j e^{-c_j p} → 0`; the covariance is that of `G = (φ_j(0))_j` under `f_0 dz`, positive
semidefinite; `clt_abs` (Mathlib's multivariate CLT with Slutsky) gives the limit.

No `sorry` remains: the remainder estimate `clt_remainder` is proved from the weak bound (see its docstring). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ## Verbatim copies (prefix `clt_`) -/

/-- Copy of `ChaosF.fluctuationPairing`: `⟨ν_N(t), h⟩ = (1/N) ∑ h(Z_i) - ∫ h f_t`. -/
noncomputable def clt_fluctuationPairing {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (h : Phase → ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, h (Z i) - ∫ z, h z * f t z

/-- Copy of `ChaosF.WeakGood` (with `linearisedGenerator` replaced by its verbatim copy `adj_linearisedGenerator`). -/
def clt_WeakGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (Z₀ : Config N) : Prop :=
  ∀ t ∈ Icc 0 T,
    |clt_fluctuationPairing f t (φ t) (particleFlow ζ β t Z₀) - clt_fluctuationPairing f 0 (φ 0) Z₀ -
      ∫ u in (0 : ℝ)..t, clt_fluctuationPairing f u (adj_linearisedGenerator f φ u) (particleFlow ζ β u Z₀)| ≤
    C * likelihoodScale N / N

/-- Copy of `ChaosF.fluctuationVector`: `(√N ⟨ν_N(τ_j), ψ^j⟩)_j`. -/
noncomputable def clt_fluctuationVector {n N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (τ : Fin n → ℝ)
    (ψ : Fin n → Phase → ℝ) (Z₀ : Config N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => Real.sqrt N * clt_fluctuationPairing f (τ j) (ψ j) (particleFlow ζ β (τ j) Z₀)

/-- Copy of `ChaosF.limitCovariance`: `Σ_ij = Cov_{f_0}(φ^i_0, φ^j_0)`. -/
noncomputable def clt_limitCovariance {n : ℕ} (f : ℝ → Phase → ℝ) (φ : Fin n → ℝ → Phase → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (∫ z, φ i 0 z * φ j 0 z * f 0 z) - (∫ z, φ i 0 z * f 0 z) * ∫ z, φ j 0 z * f 0 z

/-- Copy of `ChaosF.CltConclusion` (the conclusion of `weak:clt`). -/
def clt_Conclusion (ζ : ℝ → ℝ) (β T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ (n : ℕ) (τ : Fin n → ℝ) (ψ : Fin n → Phase → ℝ), (∀ j, τ j ∈ Icc 0 T) → (∀ j, adj_CbFour (ψ j)) →
    ∃ φ : Fin n → ℝ → Phase → ℝ, (∀ j, adj_AdjointSolution T pad f (τ j) (ψ j) (φ j)) ∧
      (∀ j, ∀ φ' : ℝ → Phase → ℝ, adj_AdjointSolution T pad f (τ j) (ψ j) φ' → ∀ t ∈ Icc 0 T, φ' t = φ j t) ∧
      (clt_limitCovariance f φ).PosSemidef ∧
      (∀ N : ℕ, 2 ≤ N → AEMeasurable (clt_fluctuationVector (N := N) ζ β f τ ψ) (productLaw f 0 N)) ∧
      ∀ h : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
        Tendsto (fun N : ℕ => ∫ Z₀, h (clt_fluctuationVector (N := N) ζ β f τ ψ Z₀) ∂(productLaw f 0 N)) atTop
          (𝓝 (∫ y, h y ∂(multivariateGaussian 0 (clt_limitCovariance f φ))))

/-! ## Elementary facts about the adjoint solutions -/

/-- The properties of an adjoint solution used below: `φ_τ = ψ`, a test class bound `K > 0` on a window `pad' ≤ pad`, and
`L_f φ = 0` on `[0,T]` (contained in the padded window). -/
theorem clt_adj_props {T pad : ℝ} {f : ℝ → Phase → ℝ} {τ : ℝ} {ψ : Phase → ℝ} {φ : ℝ → Phase → ℝ}
    (h : adj_AdjointSolution T pad f τ ψ φ) :
    φ τ = ψ ∧ ∃ pad' K : ℝ, 0 < pad' ∧ pad' ≤ pad ∧ 0 < K ∧ adj_WeakTest T pad' K φ ∧
      ∀ u ∈ Icc 0 T, ∀ z, adj_linearisedGenerator f φ u z = 0 := by
  obtain ⟨hτ, pad', K, h1, h2, hW, hL⟩ := h
  refine ⟨hτ, pad', K, h1, h2, hW.K_pos, hW, fun u hu z => hL u ?_ z⟩
  show u ∈ Ioo (-pad') (T + pad')
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- `0` lies in the padded window. -/
theorem clt_zero_mem {T p : ℝ} (hT : 0 < T) (hp : 0 < p) : (0 : ℝ) ∈ paddedWindow T p :=
  show (0 : ℝ) ∈ Ioo (-p) (T + p) from ⟨by linarith, by linarith⟩

/-- The integral of the remainder over `[0,t]` vanishes when the generator vanishes. -/
theorem clt_integral_zero {N : ℕ} (ζ : ℝ → ℝ) (β T : ℝ) (f φ : ℝ → Phase → ℝ) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hL : ∀ u ∈ Icc 0 T, ∀ z, adj_linearisedGenerator f φ u z = 0) (Z : Config N) :
    ∫ u in (0 : ℝ)..t, clt_fluctuationPairing f u (adj_linearisedGenerator f φ u) (particleFlow ζ β u Z) = 0 := by
  have h0 : ∀ u ∈ uIcc (0 : ℝ) t, clt_fluctuationPairing f u (adj_linearisedGenerator f φ u) (particleFlow ζ β u Z) = 0 := by
    intro u hu
    have hu' : u ∈ Icc 0 T := by
      rcases Set.mem_uIcc.1 hu with h | h
      · exact ⟨by linarith [h.1], by linarith [h.2, ht.2]⟩
      · exact ⟨by linarith [h.1, ht.1], by linarith [h.2, ht.1, ht.2]⟩
    have : adj_linearisedGenerator f φ u = fun _ => 0 := funext fun z => hL u hu' z
    unfold clt_fluctuationPairing
    rw [this]
    simp
  rw [intervalIntegral.integral_congr h0]
  simp

/-! ## Auxiliary facts -/

/-- The reference measure at time `0`: `f_0 dz` is a probability measure. -/
theorem clt_nu_prob {f : ℝ → Phase → ℝ} (hmeas : Measurable (f 0)) (hnn : ∀ z, 0 ≤ f 0 z)
    (hint : Integrable (f 0)) (hone : ∫ z, f 0 z = 1) :
    IsProbabilityMeasure (volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn), hone, ENNReal.ofReal_one]


/-- Integrals against `f_0 dz`. -/
theorem clt_integral_nu {f : ℝ → Phase → ℝ} (hnn : ∀ z, 0 ≤ f 0 z) (hint : Integrable (f 0)) (g : Phase → ℝ)
    (hg : Measurable g) (hb : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂(volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) = ∫ z, g z * f 0 z := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (f 0 z)) volume :=
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnn z), smul_eq_mul, mul_comm]

/-- The limit covariance is the covariance of `G = (φ_j(0))_j` under `f_0 dz`. -/
theorem clt_limitCov_eq {n : ℕ} {f : ℝ → Phase → ℝ} (hmeas : Measurable (f 0)) (hnn : ∀ z, 0 ≤ f 0 z)
    (hint : Integrable (f 0)) (hone : ∫ z, f 0 z = 1)
    (φ : Fin n → ℝ → Phase → ℝ) (hφm : ∀ j, Measurable (φ j 0)) (hφb : ∀ j, ∃ C : ℝ, ∀ z, |φ j 0 z| ≤ C) :
    clt_limitCovariance f φ = Matrix.of fun i j => cov[(fun z => φ i 0 z), (fun z => φ j 0 z);
      volume.withDensity (fun z => ENNReal.ofReal (f 0 z))] := by
  haveI := clt_nu_prob hmeas hnn hint hone
  have hbd : ∀ j, ∀ z, |φ j 0 z| ≤ (hφb j).choose := fun j z => (hφb j).choose_spec z
  have hX : ∀ j, MemLp (fun z => φ j 0 z) 2 (volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) := fun j =>
    MemLp.of_bound (hφm j).aestronglyMeasurable _ (Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using hbd j z)
  have hP : ∀ i j, Measurable (fun z => φ i 0 z * φ j 0 z) := fun i j => (hφm i).mul (hφm j)
  have hPb : ∀ i j, ∃ C : ℝ, ∀ z, |φ i 0 z * φ j 0 z| ≤ C := fun i j =>
    ⟨(hφb i).choose * (hφb j).choose, fun z => by
      rw [abs_mul]
      exact mul_le_mul (hbd i z) (hbd j z) (abs_nonneg _) ((abs_nonneg _).trans (hbd i z))⟩
  ext i j
  simp only [clt_limitCovariance, Matrix.of_apply]
  rw [covariance_eq_sub (hX i) (hX j)]
  simp only [Pi.mul_def]
  rw [clt_integral_nu hnn hint _ (hP i j) (hPb i j), clt_integral_nu hnn hint _ (hφm i) (hφb i),
    clt_integral_nu hnn hint _ (hφm j) (hφb j)]

/-- Measurability of the map `Z₀ ↦ (√N ⟨ν_N(τ_j), ψ^j⟩)_j` (needs measurability of the Newton flow; not in the library). -/
theorem clt_fluct_measurable (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {n N : ℕ} (f : ℝ → Phase → ℝ) (τ : Fin n → ℝ)
    (ψ : Fin n → Phase → ℝ) (hψ : ∀ j, Measurable (ψ j)) :
    Measurable (clt_fluctuationVector (N := N) ζ β f τ ψ) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have hc : clt_fluctuationVector (N := 0) ζ β f τ ψ = fun _ => 0 := funext fun Z => by
      unfold clt_fluctuationVector; simp <;> (funext j; rfl)
    rw [hc]; exact measurable_const
  unfold clt_fluctuationVector
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun j => ?_)
  unfold clt_fluctuationPairing
  have hFt : Measurable (fun Z : Config N => particleFlow ζ β (τ j) Z) :=
    (tag_flow_meas ζ hζ β h).comp (measurable_const.prodMk measurable_id)
  refine measurable_const.mul ((measurable_const.mul ?_).sub measurable_const)
  exact Finset.measurable_sum _ fun i _ => (hψ j).comp ((measurable_pi_apply i).comp hFt)

/-- Measurability of the vector field `z ↦ (φ_j(0,z))_j` (continuity in `z`). -/
theorem clt_G_measurable {n : ℕ} (φ : Fin n → ℝ → Phase → ℝ) (hφc : ∀ j, Continuous (φ j 0)) :
    Measurable (fun z : Phase => (WithLp.toLp 2 fun j => φ j 0 z : EuclideanSpace ℝ (Fin n))) :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => hφc j)).measurable

/-- A vector whose coordinates are uniformly bounded is uniformly bounded. -/
theorem clt_bdd_toLp {n : ℕ} (g : Fin n → Phase → ℝ) (hg : ∀ j, ∃ C : ℝ, ∀ z, |g j z| ≤ C) :
    ∃ C : ℝ, ∀ z, ‖(WithLp.toLp 2 fun j => g j z : EuclideanSpace ℝ (Fin n))‖ ≤ C := by
  choose C hC using hg
  refine ⟨Real.sqrt (∑ j, |C j| ^ 2), fun z => ?_⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  have h1 : |g j z| ≤ |C j| := (hC j z).trans (le_abs_self _)
  simp only [PiLp.toLp_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg (g j z), h1]

/-- Norm bound on `EuclideanSpace`: all coordinates bounded by `ε` give norm `≤ √n ε`. -/
theorem clt_norm_le {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (hε : 0 ≤ ε) (hv : ∀ j, |v j| ≤ ε) :
    ‖v‖ ≤ Real.sqrt n * ε := by
  rw [EuclideanSpace.norm_eq]
  have h1 : ∑ j, ‖v j‖ ^ 2 ≤ ∑ _j : Fin n, ε ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v j), hv j]
  calc Real.sqrt (∑ j, ‖v j‖ ^ 2) ≤ Real.sqrt (∑ _j : Fin n, ε ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt n * ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hε]

/-- Algebra of one coordinate: `s = √N`, `N = s²`. -/
theorem clt_real_alg (s N S mj P L c : ℝ) (hs : 0 < s) (hss : s * s = N)
    (h : |P - (N⁻¹ * S - mj)| ≤ c * L / N) :
    |s * P - s⁻¹ * (S - N * mj)| ≤ c * L / s := by
  subst hss
  have e : s * P - s⁻¹ * (S - s * s * mj) = s * (P - ((s * s)⁻¹ * S - mj)) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hs]
  calc s * |P - ((s * s)⁻¹ * S - mj)| ≤ s * (c * L / (s * s)) := mul_le_mul_of_nonneg_left h hs.le
    _ = c * L / s := by field_simp

/-- On the good event of the weak bound at the times `τ_j`, the `j`-th coordinate of the fluctuation vector minus
`clt_U` is at most `C_j L/√N`. -/
theorem clt_coord {n N : ℕ} (ζ : ℝ → ℝ) (β T : ℝ) (f : ℝ → Phase → ℝ) (hN : 1 ≤ N)
    {τ : Fin n → ℝ} {ψ : Fin n → Phase → ℝ} {φ : Fin n → ℝ → Phase → ℝ} (hτ : ∀ j, τ j ∈ Icc 0 T)
    (hψ : ∀ j, φ j (τ j) = ψ j) (hL : ∀ j, ∀ u ∈ Icc 0 T, ∀ z, adj_linearisedGenerator f (φ j) u z = 0)
    (m : EuclideanSpace ℝ (Fin n)) (hm : ∀ j, m j = ∫ x, φ j 0 x * f 0 x) (Cj : Fin n → ℝ) (z : Config N)
    (hgood : ∀ j, clt_WeakGood ζ β T (Cj j) f (φ j) z) (j : Fin n) :
    |(clt_fluctuationVector (N := N) ζ β f τ ψ z -
      clt_U (fun x => (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n))) m N z) j| ≤
      Cj j * likelihoodScale N / Real.sqrt N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hw := hgood j (τ j) (hτ j)
  rw [hψ j, clt_integral_zero ζ β T f (φ j) (τ j) (hτ j) (hL j) z, sub_zero] at hw
  have hQ : clt_fluctuationPairing f 0 (φ j 0) z = (N : ℝ)⁻¹ * ∑ k, φ j 0 (z k) - m j := by
    unfold clt_fluctuationPairing
    rw [hm j]
  rw [hQ] at hw
  have hP : clt_fluctuationVector (N := N) ζ β f τ ψ z j =
      Real.sqrt N * clt_fluctuationPairing f (τ j) (ψ j) (particleFlow ζ β (τ j) z) := by
    simp [clt_fluctuationVector]
  have hU : clt_U (fun x => (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n))) m N z j =
      (Real.sqrt N)⁻¹ * (∑ k, φ j 0 (z k) - N * m j) := by
    simp [clt_U, Finset.sum_apply]
  rw [PiLp.sub_apply, hP, hU]
  exact clt_real_alg (Real.sqrt N) N _ (m j) _ _ _ (Real.sqrt_pos.2 hNpos) (Real.mul_self_sqrt hNpos.le) hw

/-- **Remainder.** Under the weak bound (for the adjoint tests), the fluctuation vector and `clt_U` differ by `o(1)` in
probability: outside the bad events the `j`-th coordinates differ by `C_j L/√N`, `L = N^{0.100315}`, and the bad events
have probability `≤ C_j exp(-c_j L) → 0`. -/
theorem clt_remainder (ζ : ℝ → ℝ) (β T pad : ℝ) (f : ℝ → Phase → ℝ) (hT : 0 < T)
    (hmeas : Measurable (f 0)) (hnn : ∀ z, 0 ≤ f 0 z) (hint : Integrable (f 0)) (hone : ∫ z, f 0 z = 1) {n : ℕ}
    (τ : Fin n → ℝ) (ψ : Fin n → Phase → ℝ) (φ : Fin n → ℝ → Phase → ℝ)
    (hτ : ∀ j, τ j ∈ Icc 0 T) (hφ : ∀ j, adj_AdjointSolution T pad f (τ j) (ψ j) (φ j))
    (hcont : ∀ j, Continuous (φ j 0)) (hbd : ∀ j, ∃ C : ℝ, ∀ z, |φ j 0 z| ≤ C)
    (hW : ∀ K : ℝ, 0 < K → ∀ pad' ∈ Ioc 0 pad, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ φ : ℝ → Phase → ℝ, adj_WeakTest T pad' K φ →
        ∀ N : ℕ, 2 ≤ N → (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (Measure.pi fun _ : Fin N => volume.withDensity (fun z => ENNReal.ofReal (f 0 z)))
      {z : Fin N → Phase | δ ≤ ‖clt_fluctuationVector (N := N) ζ β f τ ψ z -
        clt_U (fun z => (WithLp.toLp 2 fun j => φ j 0 z : EuclideanSpace ℝ (Fin n)))
          (∫ x, (WithLp.toLp 2 fun j => φ j 0 x : EuclideanSpace ℝ (Fin n)) ∂(volume.withDensity
            (fun z => ENNReal.ofReal (f 0 z)))) N z‖}) atTop (𝓝 0) := by
  haveI := clt_nu_prob hmeas hnn hint hone
  -- data of the adjoint tests
  have hdata : ∀ j, ∃ p K : ℝ, 0 < p ∧ p ≤ pad ∧ 0 < K ∧ adj_WeakTest T p K (φ j) ∧ φ j (τ j) = ψ j ∧
      ∀ u ∈ Icc 0 T, ∀ z, adj_linearisedGenerator f (φ j) u z = 0 := fun j => by
    obtain ⟨h1, p', K, hp, hpp, hK, hWT, hL⟩ := clt_adj_props (hφ j)
    exact ⟨p', K, hp, hpp, hK, hWT, h1, hL⟩
  choose p K hp1 hp2 hK hWT hψ hL using hdata
  -- the weak bound for each `j`
  have hbadj : ∀ j, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f (φ j) Z₀} ≤
        ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
    intro j
    obtain ⟨C, c, hC, hc, h⟩ := hW (K j) (hK j) (p j) ⟨hp1 j, hp2 j⟩
    exact ⟨C, c, hC, hc, fun N hN => h (φ j) (hWT j) N hN⟩
  choose C c hC hc hB using hbadj
  -- the mean vector, its coordinates
  have hGint : Integrable (fun x => (WithLp.toLp 2 fun j => φ j 0 x : EuclideanSpace ℝ (Fin n)))
      (volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) := by
    obtain ⟨Cg, hCg⟩ := clt_bdd_toLp (fun j x => φ j 0 x) hbd
    exact Integrable.of_bound (clt_G_measurable φ hcont).aestronglyMeasurable Cg
      (Eventually.of_forall fun x => hCg x)
  have hm : ∀ j, (∫ x, (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n))
      ∂(volume.withDensity (fun z => ENNReal.ofReal (f 0 z)))) j = ∫ x, φ j 0 x * f 0 x := by
    intro j
    have h1 := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) hGint
    have h2 : ∫ x, φ j 0 x ∂(volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) =
        ∫ x, (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n)) j
          ∂(volume.withDensity (fun z => ENNReal.ofReal (f 0 z))) :=
      integral_congr_ae (Eventually.of_forall fun x => by simp)
    rw [← clt_integral_nu hnn hint (φ j 0) (hcont j).measurable (hbd j), ← h2]
    simpa using h1.symm
  set m := ∫ x, (WithLp.toLp 2 fun j => φ j 0 x : EuclideanSpace ℝ (Fin n)) ∂(volume.withDensity
            (fun z => ENNReal.ofReal (f 0 z))) with hmdef
  -- the constants of the squeeze
  have hLtop : Tendsto (fun N : ℕ => likelihoodScale N) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [eta])).comp tendsto_natCast_atTop_atTop
  have hexp : ∀ j, Tendsto (fun N : ℕ => Real.exp (-c j * likelihoodScale N)) atTop (𝓝 0) := fun j => by
    have h1 : Tendsto (fun N : ℕ => -(c j * likelihoodScale N)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (hLtop.const_mul_atTop (hc j))
    have h3 := Real.tendsto_exp_atBot.comp h1
    simp only [Function.comp_def, neg_mul] at h3 ⊢
    exact h3
  have hg : Tendsto (fun N : ℕ => ∑ j, C j * Real.exp (-c j * likelihoodScale N)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => (hexp j).const_mul (C j))
    simpa using h
  have hLs : Tendsto (fun N : ℕ => likelihoodScale N / Real.sqrt N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(399685 / 1000000 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    have hx : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
    show (N : ℝ) ^ (-(399685 / 1000000 : ℝ)) = likelihoodScale N / Real.sqrt N
    rw [show likelihoodScale N = (N : ℝ) ^ (100315 * eta) from rfl, Real.sqrt_eq_rpow, ← Real.rpow_sub hx]
    congr 1
    norm_num [eta]
  have hsmall : Tendsto (fun N : ℕ => Real.sqrt n * ((∑ k, C k) * (likelihoodScale N / Real.sqrt N))) atTop
      (𝓝 0) := by
    have h := (tendsto_const_nhds (x := Real.sqrt n)).mul ((tendsto_const_nhds (x := ∑ k, C k)).mul hLs)
    simpa using h
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧
      Real.sqrt n * ((∑ k, C k) * (likelihoodScale N / Real.sqrt N)) < δ :=
    (eventually_ge_atTop 2).and (hsmall.eventually (gt_mem_nhds hδ))
  have hup : Tendsto (fun N : ℕ => ENNReal.ofReal (∑ j, C j * Real.exp (-c j * likelihoodScale N))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hg
    simpa using h
  -- the squeeze
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun N => by simp) ?_
  filter_upwards [hev] with N hN
  obtain ⟨hN2, hsm⟩ := hN
  have hsub : {z : Fin N → Phase | δ ≤ ‖clt_fluctuationVector (N := N) ζ β f τ ψ z -
        clt_U (fun x => (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n))) m N z‖} ⊆
      ⋃ j, {Z₀ : Config N | ¬ clt_WeakGood ζ β T (C j) f (φ j) Z₀} := by
    intro z hz
    by_contra hcon
    have hgood : ∀ j, clt_WeakGood ζ β T (C j) f (φ j) z := fun j => by
      by_contra h
      exact hcon (mem_iUnion.2 ⟨j, h⟩)
    have hq : 0 ≤ likelihoodScale N / Real.sqrt N :=
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.sqrt_nonneg _)
    have hcoord : ∀ j, |(clt_fluctuationVector (N := N) ζ β f τ ψ z -
        clt_U (fun x => (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n))) m N z) j| ≤
        (∑ k, C k) * (likelihoodScale N / Real.sqrt N) := by
      intro j
      have hCA : C j ≤ ∑ k, C k := Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ j)
      calc _ ≤ C j * likelihoodScale N / Real.sqrt N :=
            clt_coord ζ β T f (by omega) hτ hψ hL m hm C z hgood j
        _ = C j * (likelihoodScale N / Real.sqrt N) := mul_div_assoc _ _ _
        _ ≤ (∑ k, C k) * (likelihoodScale N / Real.sqrt N) := mul_le_mul_of_nonneg_right hCA hq
    have hnorm := clt_norm_le (clt_fluctuationVector (N := N) ζ β f τ ψ z -
        clt_U (fun x => (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n))) m N z)
      _ (mul_nonneg (Finset.sum_nonneg fun k _ => (hC k).le) hq) hcoord
    have hz' : δ ≤ ‖clt_fluctuationVector (N := N) ζ β f τ ψ z -
        clt_U (fun x => (WithLp.toLp 2 fun k => φ k 0 x : EuclideanSpace ℝ (Fin n))) m N z‖ := hz
    linarith
  refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_fintype_le _ _) ?_)
  refine le_trans (Finset.sum_le_sum fun j _ => hB j N hN2) (le_of_eq ?_)
  exact (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hC j).le (Real.exp_pos _).le).symm

/-! ## The assembly -/

/-- **`main_clt` (`clt_of`).** Hypotheses: the density at time `0`, the weak bound for adjoint tests (`hWeak`), and existence and
uniqueness of the adjoint solutions (`hAdj`). -/
theorem clt_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad : ℝ) (f : ℝ → Phase → ℝ) (hT : 0 < T)
    (hmeas : Measurable (f 0)) (hnn : ∀ z, 0 ≤ f 0 z) (hint : Integrable (f 0)) (hone : ∫ z, f 0 z = 1)
    (hWeak : ∀ K : ℝ, 0 < K → ∀ pad' ∈ Ioc 0 pad, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ φ : ℝ → Phase → ℝ, adj_WeakTest T pad' K φ →
          ∀ N : ℕ, 2 ≤ N → (productLaw f 0 N) {Z₀ : Config N | ¬ clt_WeakGood ζ β T C f φ Z₀} ≤
            ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)))
    (hAdj : ∀ τ ∈ Icc 0 T, ∀ ψ : Phase → ℝ, adj_CbFour ψ → ∃ φ : ℝ → Phase → ℝ, adj_AdjointSolution T pad f τ ψ φ ∧
        ∀ φ' : ℝ → Phase → ℝ, adj_AdjointSolution T pad f τ ψ φ' → ∀ t ∈ Icc 0 T, φ' t = φ t) :
    clt_Conclusion ζ β T pad f := by
  intro n τ ψ hτ hψ
  have hψm : ∀ j, Measurable (ψ j) := fun j => (hψ j).1.continuous.measurable
  have hex : ∀ j : Fin n, ∃ φ : ℝ → Phase → ℝ, adj_AdjointSolution T pad f (τ j) (ψ j) φ ∧
      ∀ φ' : ℝ → Phase → ℝ, adj_AdjointSolution T pad f (τ j) (ψ j) φ' → ∀ t ∈ Icc 0 T, φ' t = φ t :=
    fun j => hAdj (τ j) (hτ j) (ψ j) (hψ j)
  choose φ hφ hu using hex
  -- the data of the adjoint tests at time `0`
  have hdata : ∀ j : Fin n, ∃ p' K : ℝ, 0 < p' ∧ p' ≤ pad ∧ 0 < K ∧ adj_WeakTest T p' K (φ j) := fun j => by
    obtain ⟨_, p', K, h1, h2, h3, h4, _⟩ := clt_adj_props (hφ j)
    exact ⟨p', K, h1, h2, h3, h4⟩
  choose p' K hp1 hp2 hK hW using hdata
  have hcont : ∀ j, Continuous (φ j 0) := fun j =>
    ((hW j).smooth_phase 0 (clt_zero_mem hT (hp1 j))).continuous
  have hbd : ∀ j : Fin n, ∃ C : ℝ, ∀ z, |φ j 0 z| ≤ C := fun j =>
    ⟨K j, fun z => by
      have := (hW j).bounded 0 (clt_zero_mem hT (hp1 j)) z 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at this
      rw [← Real.norm_eq_abs]; exact this⟩
  have hGm := clt_G_measurable φ hcont
  have hGb := clt_bdd_toLp (fun j z => φ j 0 z) hbd
  -- the reference measure
  have hprob := clt_nu_prob hmeas hnn hint hone
  refine ⟨φ, hφ, fun j φ' h' t ht => hu j φ' h' t ht, ?_, ?_, ?_⟩
  -- positive semidefiniteness of the limit covariance
  · rw [clt_limitCov_eq hmeas hnn hint hone φ (fun j => (hcont j).measurable) hbd]
    refine posSemidef_covariance (fun j => ?_)
    refine MemLp.of_bound (hcont j).measurable.aestronglyMeasurable (Classical.choose (hbd j))
      (Eventually.of_forall fun z => Classical.choose_spec (hbd j) z)
  -- measurability of the fluctuations
  · intro N _
    exact (clt_fluct_measurable ζ hζ β f τ ψ hψm (N := N)).aemeasurable
  -- the convergence in law: Mathlib's CLT on the infinite product, with the remainder
  · intro h
    refine clt_abs (volume.withDensity (fun z => ENNReal.ofReal (f 0 z)))
      (fun z => (WithLp.toLp 2 fun j => φ j 0 z : EuclideanSpace ℝ (Fin n))) hGm hGb
      (clt_limitCovariance f φ) ?_ (fun N z => clt_fluctuationVector (N := N) ζ β f τ ψ z)
      (fun N => clt_fluct_measurable ζ hζ β f τ ψ hψm (N := N)) ?_ h
    · intro i j
      rw [clt_limitCov_eq hmeas hnn hint hone φ (fun j => (hcont j).measurable) hbd]
      simp only [WithLp.ofLp_toLp, Matrix.of_apply]
    · intro δ hδ
      exact clt_remainder ζ β T pad f hT hmeas hnn hint hone τ ψ φ hτ hφ hcont hbd hWeak δ hδ

end ChaosF.Proofs
