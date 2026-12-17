module

public import CoulombCutoff.Long.S2Law.PropPaths
public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Transfer
public import CoulombCutoff.Short.S2Log.TVDeduction
public import CoulombCutoff.Short.S2Log.EntropyBound
public import CoulombCutoff.Long.S2Law.DeductionAux4
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Deduction of Theorem 1 relative to `g` from Propositions 5 and 6 (rev3 §2.3)

Realises the proof of Theorem 1 "from the two propositions" (rev3 L698-754, R3.2.7-R3.2.8 steps 1-5,
the part before the return to `f_t`; node B.2.12): stop at the time of Proposition 6, use
`eq:fixed` with `A = 2 + ⌊λ₊/p⌋` at deterministic times (`eq:transfer`), Fubini and Markov for
the exceptional times, a polynomial mesh for `sup |P| ≪ p`, Gronwall
`λ(t)₊ ≤ p + C ∫₀ᵗ (2p + λ₊)` with `B := 4 e^{(1+C)T}` (Q9), the lower tail
`P(λ(t) < -p) ≤ e^{-p}`, the entropy `Ent(F_N(t) | G_t) ≲_T p`, and conditioning plus
superadditivity on blocks and Pinsker for the marginals.

Lean form: `long_deduction` assumes `LogCorrectionStatement` (B.2.1) and `PathsStatement` (B.2.2)
and concludes, for every datum, `C₀`, `D > 0`, a constant `C` such that for every solution,
`N ≥ 2`, cutoff kernel `K_ε` and flow `Φ`, with `g = referenceDensity ϕ Cg W fin φ N`,
`p = pLong β κ N`, `η = etaScale β N`:
1. with `initialLaw`-(outer) probability `≥ 1 - C N^{-D}` the trajectories satisfy
   `d(Z_i(t), Z̄_i(t)) ≤ C η` and `|λ_g(t)| ≤ C p` for all `t ∈ [0, T]`;
2. `Ent(F_N(t) | G_t) = klDiv (law Z(t)) (g_t^{⊗N}) ≤ C p` for `t ∈ [0, T]`;
3. `‖F_N^{(k)}(t) - g_t^{⊗k}‖_TV ≤ C (N^{-D} + √(k p/N))` for `1 ≤ k ≤ N`.
Differs from the paper: the conclusions are those of the proof *before* the return to `f_t`
(that return is B.1.8, `return_from_g_to_f`); `C` depends on the data and `D` (not `ν`); the
printed final estimate `δ + √(k (p + 2δ)/N)` is used with `δ ≤ C N^{-D}`, `D > 1` absorbing
`δ` into `N^{-D}`; the bound in 1. is for the explicit constant of the paper's
`sup |λ| ≲_T p`; D3 (outer measure), D6 (`N ≥ 2`), D17.

Also stated (B.2.12, needed to choose the parameters of §2.2 inside the assembly of Theorem 1,
G39, G41): `exists_isMollifier`, a mollifier in the sense of `IsMollifier` exists (rev3 L542-543
takes one as given).

Proof (Lean): `long_deduction` assembles clause 1 (`long_clause_one`, `DeductionAux4`), the
entropy bound (`long_entropy_of_event`, `DeductionAux2`, from clause 1 with `D = 4`) and the
marginal bound (`long_tv_of_entropy`, `DeductionAux`, which gives `C √(kp/N)`, so the `N^{-D}` term
is not needed). `exists_isMollifier` is the normalised `ContDiffBump` of radii `1/4, 1/2` (in the
sup norm of `ℝ³ × ℝ³`, whose ball of radius `1/2` lies in the Euclidean unit ball).

Main declarations: `long_deduction`, `exists_isMollifier`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A mollifier exists (rev3 L542-543; B.2.12): for instance the normalised bump
`z ↦ c exp(-1/(1 - ‖x‖² - ‖v‖²))` on the open unit ball, `0` outside. -/
theorem exists_isMollifier : ∃ ϕ : Phase → ℝ, IsMollifier ϕ := by
  let b : ContDiffBump (0 : Phase) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.nonneg_normed, ?_, b.integral_normed⟩⟩
  intro z hz
  have hz' : z ∈ Function.support (b.normed volume) := hz
  rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at hz'
  have h1 : ‖z.1‖ < 1 / 2 := lt_of_le_of_lt (norm_fst_le z) hz'
  have h2 : ‖z.2‖ < 1 / 2 := lt_of_le_of_lt (norm_snd_le z) hz'
  nlinarith [norm_nonneg z.1, norm_nonneg z.2]

/-- **Theorem 1 relative to `g`, from Propositions 5 and 6** (rev3 L698-754; B.2.12). -/
theorem long_deduction (hlog : LogCorrectionStatement) (hpaths : PathsStatement) :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀| ≤ C * pLong β κ N)} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
            (Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)) ≤
          ENNReal.ofReal (C * pLong β κ N)) ∧
      (∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
        tvDist (marginalLaw Φ fin t k hk)
            (Measure.pi (fun _ : Fin k => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)) ≤
          C * ((N : ℝ) ^ (-D) + Real.sqrt (k * pLong β κ N / N))) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  obtain ⟨C₁, hC₁⟩ := long_clause_one hlog hpaths ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  obtain ⟨C₄, hC₄⟩ := long_clause_one hlog hpaths ω T β c κ W n fin ϕ Cg hdata C₀ 4 (by norm_num)
  obtain ⟨Ce, hCe⟩ := long_entropy_of_event ω T β c κ W n fin ϕ Cg hdata C₀ C₄
  obtain ⟨Ct, hCt⟩ := long_tv_of_entropy ω T β c κ W n fin ϕ Cg hdata C₀ Ce
  set C : ℝ := max (max C₁ Ce) (max Ct 0) with hC
  refine ⟨C, ?_⟩
  intro f φ hsol N hN Kε hK Φ hΦ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hη : 0 ≤ etaScale β N := by
    unfold etaScale cutoffScale; positivity
  have hp : 0 ≤ pLong β κ N := by unfold pLong lScale; positivity
  have hC1 : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCeC : Ce ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCtC : max Ct 0 ≤ C := le_max_right _ _
  have hent := hCe f φ hsol N hN Kε hK Φ hΦ (hC₄ f φ hsol N hN Kε hK Φ hΦ)
  refine ⟨?_, ?_, ?_⟩
  · refine (measure_mono ?_).trans ((hC₁ f φ hsol N hN Kε hK Φ hΦ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC1 (by positivity))))
    intro Z₀ hZ hgood
    refine hZ ⟨fun i t ht => (hgood.1 i t ht).trans (mul_le_mul_of_nonneg_right hC1 hη),
      fun t ht => (hgood.2 t ht).trans (mul_le_mul_of_nonneg_right hC1 hp)⟩
  · intro t ht
    exact (hent t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCeC hp))
  · intro k hk hk1 t ht
    refine (hCt f φ hsol N hN Kε hK Φ hΦ hent k hk hk1 t ht).trans ?_
    have hs : 0 ≤ Real.sqrt (k * pLong β κ N / N) := Real.sqrt_nonneg _
    have hD0 : 0 ≤ (N : ℝ) ^ (-D) := by positivity
    calc Ct * Real.sqrt (k * pLong β κ N / N)
        ≤ max Ct 0 * Real.sqrt (k * pLong β κ N / N) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hs
      _ ≤ C * Real.sqrt (k * pLong β κ N / N) := mul_le_mul_of_nonneg_right hCtC hs
      _ ≤ C * ((N : ℝ) ^ (-D) + Real.sqrt (k * pLong β κ N / N)) := by
          have : 0 ≤ C := (le_max_right _ _).trans hCtC
          nlinarith

end CoulombCutoff
