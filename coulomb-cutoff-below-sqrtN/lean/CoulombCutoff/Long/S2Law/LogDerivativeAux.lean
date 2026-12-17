module

public import CoulombCutoff.Long.S2Law.PropLog
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Short.S2Log.Score
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Infra.Flow.Density

/-!
# Auxiliary lemmas for `logRatio_deriv_long` (rev3 `eq:log`)

The derivative of `λ_g(s) = log F_N - ∑ log g_s(z_i(s))` along a particle path, for a density
`g` which is `C¹` in `(t, z)`, positive and constant along the characteristics of `f`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- A `C¹` function constant along the characteristics satisfies the transport equation. -/
theorem transport_eq_of_const_char {ω : ℝ} {f : ℝ → Phase → ℝ}
    (_hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) {g : ℝ → Phase → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => g p.1 p.2))
    (hc : ∀ s t z, g s (φ s t z) = g t z) (t x v : _) :
    fderiv ℝ (fun p : ℝ × Phase => g p.1 p.2) (t, (x, v)) (1, (v, selfField ω f t x)) = 0 := by
  have hd : HasDerivAt (fun r => g r (φ r t (x, v)))
      (fderiv ℝ (fun p : ℝ × Phase => g p.1 p.2) (t, φ t t (x, v))
        (1, ((φ t t (x, v)).2, selfField ω f t (φ t t (x, v)).1))) t := by
    have hcurve : HasDerivAt (fun r => (r, φ r t (x, v)))
        (1, ((φ t t (x, v)).2, selfField ω f t (φ t t (x, v)).1)) t :=
      (hasDerivAt_id t).prodMk (h.deriv t (x, v) t)
    have hF : HasFDerivAt (fun p : ℝ × Phase => g p.1 p.2)
        (fderiv ℝ (fun p : ℝ × Phase => g p.1 p.2) (t, φ t t (x, v))) (t, φ t t (x, v)) :=
      ((hg.differentiable one_ne_zero) _).hasFDerivAt
    exact hF.comp_hasDerivAt t hcurve
  have hconst : (fun r => g r (φ r t (x, v))) = fun _ => g t (x, v) := funext fun r => hc r t _
  rw [hconst] at hd
  have := hd.unique (hasDerivAt_const t (g t (x, v)))
  simpa [h.self] using this

/-- Derivative of `log g_s(z(s))` along a path with velocity `(v, F)`. -/
theorem hasDerivAt_log_along {ω : ℝ} {f g : ℝ → Phase → ℝ}
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => g p.1 p.2))
    (heq : ∀ t x v, fderiv ℝ (fun p : ℝ × Phase => g p.1 p.2) (t, (x, v))
      (1, (v, selfField ω f t x)) = 0)
    {t : ℝ} {z : Phase} (hpos : 0 < g t z) {γ : ℝ → Phase} {F : Pos}
    (hγ : HasDerivAt γ (z.2, F) t) (hz : γ t = z) :
    HasDerivAt (fun s => Real.log (g s (γ s)))
      (inner ℝ (score g t z) (F - selfField ω f t z.1)) t := by
  subst hz
  have hpath : HasDerivAt (fun s => ((s, γ s) : ℝ × Phase)) (1, ((γ t).2, F)) t := by
    have := (hasDerivAt_id t).prodMk hγ
    simpa using this
  have hfd : DifferentiableAt ℝ (fun p : ℝ × Phase => g p.1 p.2) (t, γ t) :=
    hg.differentiable one_ne_zero _
  have hG := hfd.hasFDerivAt.log (by exact hpos.ne')
  have hcomp := hG.comp_hasDerivAt t hpath
  refine hcomp.congr_deriv ?_
  set z := γ t
  set Df := fderiv ℝ (fun p : ℝ × Phase => g p.1 p.2) (t, z) with hDf
  have hsplit : ((1 : ℝ), (z.2, F)) =
      ((1 : ℝ), (z.2, selfField ω f t z.1)) + ((0 : ℝ), ((0 : Pos), F - selfField ω f t z.1)) := by
    ext <;> simp
  have hscore := inner_score_eq_fderiv (f := g) (t := t) z.1 z.2 (F - selfField ω f t z.1)
    hG.differentiableAt
  rw [hG.fderiv] at hscore
  rw [hsplit, map_add, hscore]
  have heq' : Df (1, z.2, selfField ω f t z.1) = 0 := heq t z.1 z.2
  simp [heq']

/-- A cutoff kernel is bounded by `(1 + |C₀|) ε⁻²`. -/
theorem cutoffKernel_norm_le {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε) (x : Pos) :
    ‖Kε x‖ ≤ (1 + |C₀|) * ε⁻¹ ^ 2 := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  have hε2 : 0 < ε⁻¹ ^ 2 := by positivity
  by_cases hx : ε ≤ ‖x‖
  · rw [hK.eq_outside x hx]
    have hx0 : 0 < ‖x‖ := hε.trans_le hx
    unfold coulombKernel
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hω1, abs_inv, abs_of_pos (by positivity : 0 < ‖x‖ ^ 3)]
    have : (‖x‖ ^ 3)⁻¹ * ‖x‖ = (‖x‖ ^ 2)⁻¹ := by field_simp
    rw [one_mul, this]
    have h2 : ε ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
    have : (‖x‖ ^ 2)⁻¹ ≤ ε⁻¹ ^ 2 := by
      rw [inv_pow]; exact inv_anti₀ (by positivity) h2
    nlinarith [abs_nonneg C₀]
  · push Not at hx
    have h0 : Kε 0 = 0 := by
      have := hK.odd 0
      simp only [neg_zero] at this
      have h2 : (2 : ℝ) • Kε 0 = 0 := by
        rw [two_smul]; nth_rewrite 1 [this]; simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have := hK.lipschitz x 0
    rw [h0, sub_zero, sub_zero] at this
    have h3 : C₀ * (ε ^ 3)⁻¹ * ‖x‖ ≤ |C₀| * ε⁻¹ ^ 2 := by
      calc C₀ * (ε ^ 3)⁻¹ * ‖x‖ ≤ |C₀| * (ε ^ 3)⁻¹ * ε := by
            gcongr
            exact le_abs_self _
        _ = |C₀| * ε⁻¹ ^ 2 := by field_simp
    nlinarith

/-- The particle force is bounded by the kernel bound. -/
theorem particleForce_norm_le {N : ℕ} {Kε : Pos → Pos} {M : ℝ} (hM : ∀ x, ‖Kε x‖ ≤ M)
    (Z : Config N) (i : Fin N) : ‖particleForce Kε Z i‖ ≤ M := by
  have hN : (0 : ℝ) < N := by
    have := i.pos
    exact_mod_cast this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold particleForce
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN)]
  have h1 : ‖∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1)‖ ≤ ((N : ℝ) - 1) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.univ.erase i, M := Finset.sum_le_sum fun j _ => hM _
      _ = _ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [nsmul_eq_mul, Nat.cast_sub i.pos]
  calc (N : ℝ)⁻¹ * ‖_‖ ≤ (N : ℝ)⁻¹ * (((N : ℝ) - 1) * M) := by gcongr
    _ ≤ M := by
      have : (N : ℝ)⁻¹ * (N - 1) ≤ 1 := by
        rw [inv_mul_le_iff₀ hN]; linarith
      nlinarith

end CoulombCutoff
