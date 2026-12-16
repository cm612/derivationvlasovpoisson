module

public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Short.S1Intro.LogBound
public import CoulombCutoff.Short.S2Log.Score
public import CoulombCutoff.Short.S2Log.Mesh
public import CoulombCutoff.Short.S2Log.Centring
public import CoulombCutoff.Short.S2Log.FieldError
public import CoulombCutoff.Short.S2Log.Velocities
public import CoulombCutoff.Short.S2Log.Exponents
public import CoulombCutoff.Infra.Probability.Entropy
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# The entropy bound (Theorem 1, step 7)

Realises step 7 of the proof of rev4 Theorem 1 and R4.2.9 (node A.S2.14): since
`|λ̇| ≲ N ε⁻²` deterministically, `Ent(F_N(t) | f_t^{⊗N}) = E λ(t) ≲ p` uniformly in `t ∈ [0,T]`.

Lean form: `EntropyBoundStatement` bounds the relative entropy `klDiv` of the law of `Z(t)`
against `f_t^{⊗N}` by `C p`, `p = N^{7/50}`, and `entropy_le_of_log_bound` deduces it from
`eq:log` (`LogBoundStatement`): on the good event `λ ≤ C p`, on the bad event of probability
`C_D N^{-D}` use `|λ| ≲ N ε⁻² T` (Q7).  The identity `Ent = E λ` is A.I6.10.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `Ent(F_N(t) | f_t^{⊗N}) ≤ C N^{7/50}` for `t ∈ [0,T]` (R4.2.9; A.S2.14). -/
def EntropyBoundStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          InformationTheory.klDiv ((initialLaw fin N).map (Φ t)) (productLaw f t N) ≤
            ENNReal.ofReal (C * pScale N)

/-- Deterministic bound `|λ̇| ≲ N ε⁻²` integrated (Q7; A.S2.14): on `[0,T]`,
`|λ(t)| ≤ T · N · C (ε⁻² + C)`, from `eq:score`, `|ψ| ≤ C`, `|F_i| ≤ ε⁻²`, `|E_t| ≤ C`. -/
theorem abs_logRatio_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T c M B c' C : ℝ} (hT : 0 < T)
    {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), VPBounds ω f t c' C)
    {N : ℕ} (hN : 2 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (Z₀ : Config N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    |logRatio Φ f fin t Z₀| ≤ T * ((N : ℝ) * (C * ((shortCutoff N ^ 2)⁻¹ + C))) := by
  obtain ⟨h00, hd⟩ := logRatio_deriv hω hT hfin hf h0 hb hN hΦ Z₀
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) T, s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hC : 0 ≤ C := by
    have := (hb 0 (hmem 0 ⟨le_rfl, hT.le⟩)).C_pos
    exact this.le
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) ≤ N := by positivity
  have hε : 0 ≤ (shortCutoff N ^ 2)⁻¹ := by positivity
  set L : ℝ := (N : ℝ) * (C * ((shortCutoff N ^ 2)⁻¹ + C)) with hL
  have hL0 : 0 ≤ L := by positivity
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖-∑ i, inner ℝ (score f s ((Φ s Z₀) i)) (forceDefect ω f s (Φ s Z₀) i)‖ ≤ L := by
    intro s hs
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have hbs := hb s (hmem s hsT)
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ i : Fin N, ‖inner ℝ (score f s ((Φ s Z₀) i))
        (forceDefect ω f s (Φ s Z₀) i)‖ ≤ C * ((shortCutoff N ^ 2)⁻¹ + C) := by
      intro i
      refine (norm_inner_le_norm _ _).trans ?_
      refine mul_le_mul (hbs.norm_score_le _) ?_ (norm_nonneg _) hC
      unfold forceDefect
      refine (norm_sub_le _ _).trans ?_
      exact add_le_add (norm_particleForce_le hω hN1 _ i) (hbs.field_le _)
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    simp [hL]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => logRatio Φ f fin s Z₀)
    (f' := fun s => -∑ i, inner ℝ (score f s ((Φ s Z₀) i)) (forceDefect ω f s (Φ s Z₀) i))
    (C := L) (s := Set.Icc (0 : ℝ) t)
    (fun s hs => (hd s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt) hbd (convex_Icc _ _)
    (x := 0) (y := t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  rw [h00, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
  calc |logRatio Φ f fin t Z₀| ≤ L * t := hmv
    _ ≤ L * T := mul_le_mul_of_nonneg_left ht.2 hL0
    _ = _ := by ring

/-- Measurability of `Z₀ ↦ λ(t, Z₀)` (A.S2.14). -/
theorem measurable_logRatio {ω : ℝ} {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) {N : ℕ}
    {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (t : ℝ) :
    Measurable (logRatio Φ f fin t) := by
  have hfm : Measurable fin := hfin.contDiff.continuous.measurable
  have hft : Measurable (f t) :=
    (hf.contDiff.continuous.comp (Continuous.prodMk_right t)).measurable
  have h1 : Measurable (Φ t) := measurable_particleFlow hΦ t
  have h2 : Measurable (Φ (-t)) := measurable_particleFlow hΦ (-t)
  unfold logRatio jointDensity
  refine Measurable.sub (Real.measurable_log.comp ?_) (Real.measurable_log.comp ?_)
  · exact Finset.measurable_prod _ fun i _ =>
      hfm.comp ((measurable_pi_apply i).comp (h2.comp h1))
  · exact Finset.measurable_prod _ fun i _ => hft.comp ((measurable_pi_apply i).comp h1)

/-- rev4 Theorem 1, step 7 (A.S2.14): `eq:log` implies the entropy bound. -/
theorem entropy_le_of_log_bound (h : LogBoundStatement) : EntropyBoundStatement := by
  sorry

end CoulombCutoff
