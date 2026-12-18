module

public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Bounds
public import CoulombCutoff.Long.S2Law.LogDerivativeAux
public import CoulombCutoff.Long.S2Law.LogDerivativeCanon
public import CoulombCutoff.Long.S2Law.TransferAux

/-!
# The logarithmic ratio and its canonical decomposition (rev3 `eq:log`, `eq:U`, `eq:canonical`)

Realises the displays of rev3 §2.1 after `eq:score` (L570-594; node B.2.10, R3.2.3-R3.2.4): with
`G_t = g_t^{⊗N}` and `λ(t) = log(F_N(t, Z(t)) / G_t(Z(t)))` along a particle path,
`λ(0) ≤ C`, `λ̇ = 𝓡(t, Z) = -∑_i ψ_t(z_i)·ΔF_i`, `ΔF_i = F_i - E_t(x_i)` (`eq:log`; `𝓡` is
defined on the whole space and bounded by `N^{1+o(1)} ε^{-2}`); and for an odd kernel `Q`,
`E^Q = Q * ρ_{g_t}`, `U^Q_t(z, z') = (ψ_t(z) - ψ_t(z')) · Q(x - x') - ψ_t(z)·E^Q(x) -
ψ_t(z')·E^Q(x')` (`eq:U`), `𝓡 = -N⁻¹ ∑_{i<j} U^{K_ε}_t(z_i, z_j) + ∑_i ψ_t(z_i) ·
(E_t - (1 - 1/N) E^{K_ε})(x_i)` (`eq:canonical`); `U^Q_t` has mean zero in either argument, the
field difference is `O(N⁻¹ + ε²)` and the whole last sum costs `N^{o(1)}`. This generalises
rev4 `logRatio_deriv` (A.S2.2) and `eq:centred` (A.S2.6) from `f_t` to `g_t`.

Lean form:
* `kernelField Q g t x = ∫ ρ_{g_t}(y) Q(x - y) dy`, the paper's `E^Q = Q * ρ_{g_t}`;
  `selfField ω f t = kernelField (coulombKernel ω) f t`;
* the data are `LongData`, `LongSolution` (B.2.14), `g = referenceDensity ϕ Cg W fin φ N`
  (B.2.8), `K_ε` of the class `eq:core` with constant `C₀` and `ε = cutoffScale β N`, `Φ` a flow
  of `K_ε`; constants depend on the data and `C₀` and are chosen before `f, N, K_ε, Φ`;
* `logRatio_deriv_long`: `λ(0) ≤ C` for `initialLaw`-a.e. `Z₀` (the paper's "wherever `F_N > 0`":
  on the null set `{F_N = 0}` the junk value `log 0 = 0` makes `λ(0)` meaningless, D15), the
  derivative of `λ` at every `Z₀` and every `t ∈ [0, T]` is `longRcal` (`𝓡` of `PropLog`), and
  `|𝓡| ≤ C_σ N^{1+σ} ε^{-2}` for every `σ > 0` on all of `Config N` (`N^{o(1)}`: D16);
* `UQ_eq_explicit`: the doubly centred kernel `UQ` of Stage A (`UQ (g_t dz) ψ_t Q`) equals the
  explicit `eq:U` for `ψ_t = score g_t`, bounded odd measurable `Q` (reconciliation of the two
  forms: the paper's `U^Q` is not centred by hand);
* `canonical_decomposition`: `eq:canonical` for all `Z` and `t ∈ [0, T]` (an algebraic identity),
  mean zero in each argument, the field difference bound `C (N⁻¹ + ε²)` and the cost `C_σ N^σ`.
Differs from the paper: "`N^{o(1)}`" is `∀ σ > 0, ≤ C_σ N^σ` (D16); `E^Q` is only considered for
bounded measurable odd `Q` (`Q = K_ε`); the `O(·)` bound of the field difference needs `N ≥ 2`,
`t ∈ [0, T]` (the paper's range `[-1, T+1]` is not needed here).

Main declarations: `kernelField`, `logRatio_deriv_long`, `UQ_eq_explicit`,
`canonical_decomposition`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `E^Q(x) = (Q * ρ_{g_t})(x) = ∫ ρ_{g_t}(y) Q(x - y) dy` (rev3 `eq:U`, L583-584; B.2.10). -/
noncomputable def kernelField (Q : Pos → Pos) (g : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y, spatialDensity g t y • Q (x - y)

/-- `selfField ω f t = kernelField (coulombKernel ω) f t` (definitional; B.2.10). -/
theorem selfField_eq_kernelField (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    selfField ω f t = kernelField (coulombKernel ω) f t := rfl

/-- **`eq:log`** (rev3 L570-579, R3.2.3; B.2.10): `λ(0) ≤ C` a.e., `λ̇ = 𝓡` along every particle
path on `[0, T]`, and `|𝓡| ≲ N^{1+σ} ε^{-2}` everywhere. -/
theorem logRatio_deriv_long :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ, ∃ C : ℝ, ∃ Cσ : ℝ → ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      (∀ᵐ Z₀ ∂(initialLaw fin N),
        logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin 0 Z₀ ≤ C) ∧
      (∀ Z₀ : Config N, ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin s Z₀)
          (longRcal ω f (referenceDensity ϕ Cg W fin φ N) Kε t (Φ t Z₀)) t) ∧
      (∀ σ : ℝ, 0 < σ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        |longRcal ω f (referenceDensity ϕ Cg W fin φ N) Kε t Z| ≤
          Cσ σ * (N : ℝ) ^ (1 + σ) * (cutoffScale β N)⁻¹ ^ 2) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀
  obtain ⟨Cb, Cσb, Csα, hb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hD.sign T hD.time_pos W n fin hD.datum
  refine ⟨Cg, fun σ => Cσb σ * (1 + |C₀| + |C1|), ?_⟩
  intro f φ hS N hN Kε hK Φ hΦ
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.sign
  obtain ⟨h1, -, h3⟩ := hb f hS.solution hS.initial φ hS.characteristic N hN
  have hVB := hV f hS.solution hS.initial φ hS.characteristic
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hK' : IsCutoffKernel ω (cutoffScale β N) (max C₀ 0) Kε :=
    ⟨hK.odd, hK.eq_outside, fun x y => (hK.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  set g := referenceDensity ϕ Cg W fin φ N with hg
  have hTt : ∀ t ∈ Set.Icc (0 : ℝ) T, t ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · -- initial bound
    have hae : ∀ᵐ Z₀ ∂(initialLaw fin N), ∀ i, 0 < fin (Z₀ i) := by
      have hi : ∀ᵐ z ∂(initialMeasure fin), 0 < fin z := by
        unfold initialMeasure
        rw [ae_withDensity_iff (f := fun z => ENNReal.ofReal (fin z)) (ENNReal.measurable_ofReal.comp hD.datum.measurable_fin)]
        filter_upwards with z hz
        exact ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hz)
      have : IsFiniteMeasure (initialMeasure fin) :=
        isFiniteMeasure_withDensity_ofReal hD.datum.integrable.2
      refine ae_all_iff.2 fun i => ?_
      exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => initialMeasure fin)
        (i := i)).eventually hi
    filter_upwards [hae] with Z₀ hZ
    have hg0 := (h3 0 ⟨by norm_num, by linarith [hD.time_pos]⟩).2.2.2.1
    have hgp := (h3 0 ⟨by norm_num, by linarith [hD.time_pos]⟩).2.1
    have hlog : logRatio Φ g fin 0 Z₀ = ∑ i, (Real.log (fin (Z₀ i)) - Real.log (g 0 (Z₀ i))) := by
      unfold logRatio
      rw [hΦ.zero, jointDensity_zero hΦ, Real.log_prod fun i _ => (hZ i).ne',
        Real.log_prod fun i _ => (hgp _).ne', Finset.sum_sub_distrib]
    rw [hlog]
    have hCg := hD.mollifierConstant.1
    have hterm : ∀ i, Real.log (fin (Z₀ i)) - Real.log (g 0 (Z₀ i)) ≤ Cg / N := by
      intro i
      have h1 : fin (Z₀ i) ≤ (1 + Cg * (N : ℝ)⁻¹) * g 0 (Z₀ i) := by
        have := hg0 (Z₀ i)
        have hpos : 0 < 1 + Cg * (N : ℝ)⁻¹ := by positivity
        rw [div_le_iff₀ hpos] at this
        linarith
      rw [← Real.log_div (hZ i).ne' (hgp _).ne']
      have h2 : fin (Z₀ i) / g 0 (Z₀ i) ≤ 1 + Cg * (N : ℝ)⁻¹ := by
        rw [div_le_iff₀ (hgp _)]; linarith
      calc Real.log (fin (Z₀ i) / g 0 (Z₀ i)) ≤ Real.log (1 + Cg * (N : ℝ)⁻¹) :=
            Real.log_le_log (div_pos (hZ i) (hgp _)) h2
        _ ≤ 1 + Cg * (N : ℝ)⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = Cg / N := by ring
    calc _ ≤ ∑ _i : Fin N, Cg / (N : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = Cg := by simp; field_simp
  · -- derivative
    intro Z₀ t ht
    have hJ : ∀ s, jointDensity Φ fin s (Φ s Z₀) = ∏ i, fin (Z₀ i) :=
      fun s => jointDensity_comp_flow hε hC0 hK' hΦ fin s Z₀
    have ht' : t ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hgc : ∀ s t z, g s (φ s t z) = g t z := by
      intro s t z
      simp only [hg, referenceDensity]
      rw [hS.characteristic.comp hω hS.solution] 
    have heq := transport_eq_of_const_char (f := f) hS.solution hS.characteristic h1 hgc
    have hev : (fun s => logRatio Φ g fin s Z₀) =ᶠ[nhds t]
        fun s => Real.log (∏ i, fin (Z₀ i)) - ∑ i, Real.log (g s ((Φ s Z₀) i)) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      have hs' := (h3 s (Set.Ioo_subset_Icc_self hs)).2.1
      simp only [logRatio, hJ]
      rw [Real.log_prod fun i _ => (hs' _).ne']
    have hderiv : ∀ i, HasDerivAt (fun s => Real.log (g s ((Φ s Z₀) i)))
        (inner ℝ (score g t ((Φ t Z₀) i))
          (particleForce Kε (Φ t Z₀) i - selfField ω f t ((Φ t Z₀) i).1)) t := fun i =>
      hasDerivAt_log_along h1 heq ((h3 t (hTt t ht)).2.1 _)
        (((hasDerivAt_pi.1 (hΦ.deriv Z₀ t)) i)) rfl
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hderiv i)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact (hsum.const_sub (Real.log (∏ i, fin (Z₀ i)))).congr_deriv (by simp [longRcal])
  · -- bound
    intro σ hσ t ht Z
    have hM : ∀ x, ‖Kε x‖ ≤ (1 + |C₀|) * (cutoffScale β N)⁻¹ ^ 2 :=
      fun x => cutoffKernel_norm_le hD.sign hε hK x
    have hε1 : 1 ≤ (cutoffScale β N)⁻¹ := by
      rw [one_le_inv₀ hε]
      unfold cutoffScale
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ N))
        (by linarith [hD.beta_mem.1])
    have hE : ∀ x, ‖selfField ω f t x‖ ≤ |C1| := fun x =>
      (hVB.field_le t (hTt t ht) x).trans (le_abs_self _)
    have hε2 : 1 ≤ (cutoffScale β N)⁻¹ ^ 2 := one_le_pow₀ hε1
    have hdiff : ∀ i, ‖particleForce Kε Z i - selfField ω f t (Z i).1‖ ≤
        (1 + |C₀| + |C1|) * (cutoffScale β N)⁻¹ ^ 2 := by
      intro i
      refine (norm_sub_le _ _).trans ?_
      have := particleForce_norm_le hM Z i
      have := hE (Z i).1
      nlinarith [abs_nonneg C₀, abs_nonneg C1]
    have hscore : ∀ i, ‖score g t (Z i)‖ ≤ Cσb σ * (N : ℝ) ^ σ := by
      intro i
      have := ((h3 t (hTt t ht)).2.2.2.2.2.2.2.1 σ hσ (Z i))
      linarith [norm_nonneg (fderiv ℝ (score g t) (Z i))]
    have hCs : 0 ≤ Cσb σ := by
      have := hscore ⟨0, by omega⟩
      have h0 := (norm_nonneg (score g t (Z ⟨0, by omega⟩))).trans this
      have hp : 0 < (N : ℝ) ^ σ := by positivity
      exact nonneg_of_mul_nonneg_left h0 hp
    unfold longRcal
    rw [abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |inner ℝ (score g t (Z i)) (particleForce Kε Z i - selfField ω f t (Z i).1)|
        ≤ ∑ _i : Fin N, (Cσb σ * (N : ℝ) ^ σ) * ((1 + |C₀| + |C1|) * (cutoffScale β N)⁻¹ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (abs_real_inner_le_norm _ _).trans ?_
          exact mul_le_mul (hscore i) (hdiff i) (norm_nonneg _) (by positivity)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.rpow_add hNpos, Real.rpow_one]
          ring

/-- **`eq:U`** (rev3 L583-587; B.2.10): for the score `ψ_t = ∇_v log g_t`, `μ_t = g_t dz` and a
bounded measurable odd kernel `Q`, the doubly centred kernel `UQ` of Stage A is
`(ψ(z) - ψ(z'))·Q(x - x') - ψ(z)·E^Q(x) - ψ(z')·E^Q(x')`. -/
theorem UQ_eq_explicit :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg →
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Q : Pos → Pos, Measurable Q → (∃ B : ℝ, ∀ x, ‖Q x‖ ≤ B) →
    (∀ x, Q (-x) = -Q x) → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          (score (referenceDensity ϕ Cg W fin φ N) t) Q z z' =
        inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t z -
            score (referenceDensity ϕ Cg W fin φ N) t z') (Q (z.1 - z'.1)) -
          inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t z)
            (kernelField Q (referenceDensity ϕ Cg W fin φ N) t z.1) -
          inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t z')
            (kernelField Q (referenceDensity ϕ Cg W fin φ N) t z'.1) := by
  intro ω T β c κ W n fin ϕ Cg hD f φ hS N hN Q hQm hQb hQo t ht z z'
  obtain ⟨Cs, Cd, Cρ, L, hset⟩ := refDensity_setup hD
  exact (hset f φ hS N hN t ht).1.UQ_eq_explicit hQm hQb hQo z z'

/-- **`eq:canonical`** (rev3 L588-594, R3.2.4; B.2.10): with `U = UQ (g_t dz) ψ_t K_ε`,
`𝓡 = -N⁻¹ ∑_{i<j} U(z_i, z_j) + ∑_i ψ_t(z_i)·(E_t - (1 - 1/N) E^{K_ε})(x_i)` for every `Z` and
`t ∈ [0, T]`; `U` has mean zero in each argument; `|E_t - (1 - 1/N) E^{K_ε}| ≤ C (N⁻¹ + ε²)`;
and `|∑_i ψ_t(z_i)·(E_t - (1 - 1/N) E^{K_ε})(x_i)| ≤ C_σ N^σ` for every `σ > 0`. -/
theorem canonical_decomposition :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ : ℝ, ∃ C : ℝ, ∃ Cσ : ℝ → ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ Z : Config N,
        longRcal ω f (referenceDensity ϕ Cg W fin φ N) Kε t Z =
          -(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
              UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
                (score (referenceDensity ϕ Cg W fin φ N) t) Kε (Z i) (Z j) +
            ∑ i, inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
              (selfField ω f t (Z i).1 -
                (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t (Z i).1)) ∧
      (∀ z : Phase,
        ∫ z', UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
            (score (referenceDensity ϕ Cg W fin φ N) t) Kε z z'
            ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) = 0 ∧
        ∫ z', UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
            (score (referenceDensity ϕ Cg W fin φ N) t) Kε z' z
            ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) = 0) ∧
      (∀ x : Pos, ‖selfField ω f t x -
          (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t x‖ ≤
        C * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2)) ∧
      (∀ σ : ℝ, 0 < σ → ∀ Z : Config N,
        |∑ i, inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
          (selfField ω f t (Z i).1 -
            (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t (Z i).1)| ≤
          Cσ σ * (N : ℝ) ^ σ) := by
  intro ω T β c κ W n fin ϕ Cg hD C₀
  obtain ⟨Cb, Cσb, Csα, hb⟩ := referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier
    hD.mollifierConstant
  obtain ⟨Cs, Cd, Cρ, L, hset⟩ := refDensity_setup hD
  obtain ⟨C, hC⟩ := field_bias_bound hD C₀
  have hω1 : |ω| = 1 := by
    have := hD.sign
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl <;> simp
  refine ⟨|C|, fun σ => 2 * |C| * |Cσb σ|, ?_⟩
  intro f φ hS N hN Kε hK t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hG := (hset f φ hS N hN t ht).1
  obtain ⟨hKm, hKb⟩ := cutoffKernel_measurable_bdd hω1 hε hK
  have hbias : ∀ x : Pos, ‖selfField ω f t x -
      (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t x‖ ≤
        |C| * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2) := fun x =>
    (hC f φ hS N hN Kε hK t ht x).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  refine ⟨?_, ?_, hbias, ?_⟩
  · intro Z
    unfold longRcal
    exact canonical_identity (by omega) (score (referenceDensity ϕ Cg W fin φ N) t) Kε hK.odd
      (kernelField Kε (referenceDensity ϕ Cg W fin φ N) t) (selfField ω f t)
      (UQ (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        (score (referenceDensity ϕ Cg W fin φ N) t) Kε)
      (fun z z' => hG.UQ_eq_explicit hKm hKb hK.odd z z') Z
  · intro z
    exact ⟨hG.UQ_integral_snd hKm hKb z, hG.UQ_integral_fst hKm hKb hK.odd z⟩
  · intro σ hσ Z
    obtain ⟨-, -, h3⟩ := hb f hS.solution hS.initial φ hS.characteristic N hN
    have htT : t ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1], by linarith [ht.2, hD.time_pos]⟩
    have hscore : ∀ i, ‖score (referenceDensity ϕ Cg W fin φ N) t (Z i)‖ ≤
        |Cσb σ| * (N : ℝ) ^ σ := by
      intro i
      have := ((h3 t htT).2.2.2.2.2.2.2.1 σ hσ (Z i))
      have h0 := norm_nonneg (fderiv ℝ (score (referenceDensity ϕ Cg W fin φ N) t) (Z i))
      exact (by linarith : _ ≤ Cσb σ * (N : ℝ) ^ σ).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have hεN : cutoffScale β N ^ 2 ≤ (N : ℝ)⁻¹ := by
      have hβ := hD.beta_mem.1
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      unfold cutoffScale
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |inner ℝ (score (referenceDensity ϕ Cg W fin φ N) t (Z i))
          (selfField ω f t (Z i).1 -
            (1 - (N : ℝ)⁻¹) • kernelField Kε (referenceDensity ϕ Cg W fin φ N) t (Z i).1)|
        ≤ ∑ _i : Fin N, (|Cσb σ| * (N : ℝ) ^ σ) *
            (|C| * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (abs_real_inner_le_norm _ _).trans ?_
          exact mul_le_mul (hscore i) (hbias _) (norm_nonneg _) (by positivity)
      _ = (|Cσb σ| * |C| * (N : ℝ) ^ σ) * ((N : ℝ) * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (|Cσb σ| * |C| * (N : ℝ) ^ σ) * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (N : ℝ) * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2) ≤ (N : ℝ) * ((N : ℝ)⁻¹ + (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) hNpos.le
          have e : (N : ℝ) * ((N : ℝ)⁻¹ + (N : ℝ)⁻¹) = 2 := by field_simp; ring
          linarith
      _ = _ := by ring

end CoulombCutoff
