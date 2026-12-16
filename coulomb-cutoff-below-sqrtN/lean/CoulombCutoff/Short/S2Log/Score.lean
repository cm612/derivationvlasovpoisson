module

public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Infra.Flow.Density

/-!
# The score identity (`eq:score`)

Realises `eq:score` (rev4 (2.2), R4.2.2), node A.S2.2: `λ(0) = 0` and
`λ̇ = -∑_i ψ_t(z_i) · ΔF_i`, `ψ_t = ∇_v log f_t`, along every trajectory of the particle flow.

Lean form: the derivative is that of `s ↦ logRatio Φ f fin s Z₀` at `t ∈ [0,T]`, with
`Z = Φ t Z₀`; the hypotheses are the classical solution bounds on `[-1, T+1]` (`VPBounds`) and
the flow predicate.  The paper's argument (one line) uses that `F_N` is constant along the
flow (Liouville, A.I2.6) and `eq:vp`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- The score paired with `w` is the derivative of `log f` in the direction `(0, (0, w))`. -/
lemma inner_score_eq_fderiv {f : ℝ → Phase → ℝ} {t : ℝ} (x v w : Pos)
    (hd : DifferentiableAt ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, (x, v))) :
    inner ℝ (score f t (x, v)) w =
      fderiv ℝ (fun p : ℝ × Phase => Real.log (f p.1 p.2)) (t, (x, v)) (0, (0, w)) := by
  have h1 : HasFDerivAt (fun v : Pos => ((t, (x, v)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
    (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  have h2 := hd.hasFDerivAt.comp v h1
  show inner ℝ ((InnerProductSpace.toDual ℝ Pos).symm
    (fderiv ℝ (fun v : Pos => Real.log (f t (x, v))) v)) w = _
  rw [InnerProductSpace.toDual_symm_apply]
  have : (fun v : Pos => Real.log (f t (x, v))) =
      (fun p : ℝ × Phase => Real.log (f p.1 p.2)) ∘ (fun v : Pos => ((t, (x, v)) : ℝ × Phase)) := rfl
  rw [this, h2.fderiv]
  simp

/-- `maxCutoffKernel ω ε` is a cutoff kernel with a nonnegative constant (copy of the lemma of
`Mesh.lean`, which cannot be imported here). -/
theorem isCutoffKernel_maxCutoffKernel_aux {ω ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ IsCutoffKernel ω ε C₀ (maxCutoffKernel ω ε) := by
  obtain ⟨C, hC⟩ := maxCutoffKernel_isCutoffKernel
  have h1 := hC 1 (by simp) ε hε
  refine ⟨|ω| * max C 0, mul_nonneg (abs_nonneg _) (le_max_right _ _), ?_, ?_, ?_⟩
  · intro x; simp [maxCutoffKernel]
  · intro x hx; simp [maxCutoffKernel, coulombKernel, max_eq_left hx]
  · intro x y
    have e : ∀ z, maxCutoffKernel ω ε z = ω • maxCutoffKernel 1 ε z := by
      intro z; simp [maxCutoffKernel, smul_smul]
    rw [e x, e y, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have := h1.lipschitz x y
    calc |ω| * ‖maxCutoffKernel 1 ε x - maxCutoffKernel 1 ε y‖ ≤ |ω| * (C * (ε ^ 3)⁻¹ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ |ω| * (max C 0 * (ε ^ 3)⁻¹ * ‖x - y‖) := by gcongr; exact le_max_left _ _
      _ = _ := by ring

/-- rev4 `eq:score` (R4.2.2; A.S2.2): `λ(0) = 0` and
`d/dt λ(t) = -∑_i ψ_t(z_i(t)) · ΔF_i(Z(t))` for `t ∈ [0, T]`, where `Z(t) = Φ t Z₀`. -/
theorem logRatio_deriv {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T c M B c' C : ℝ} (hT : 0 < T)
    {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), VPBounds ω f t c' C)
    {N : ℕ} (hN : 2 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (Z₀ : Config N) :
    logRatio Φ f fin 0 Z₀ = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivAt (fun s => logRatio Φ f fin s Z₀)
          (-∑ i, inner ℝ (score f t ((Φ t Z₀) i)) (forceDefect ω f t (Φ t Z₀) i)) t := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < shortCutoff N := by unfold shortCutoff; positivity
  obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_aux (ω := ω) hε
  have hJ : ∀ s, jointDensity Φ fin s (Φ s Z₀) = ∏ i, fin (Z₀ i) :=
    fun s => jointDensity_comp_flow hε hC₀ hK hΦ fin s Z₀
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [logRatio, hΦ.zero, jointDensity_zero hΦ, h0, sub_self]
  · have ht' : t ∈ Set.Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hev : (fun s => logRatio Φ f fin s Z₀) =ᶠ[nhds t]
        fun s => Real.log (∏ i, fin (Z₀ i)) - ∑ i, Real.log (f s ((Φ s Z₀) i)) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      have hs' := hb s (Ioo_subset_Icc_self hs)
      simp only [logRatio, hJ]
      rw [Real.log_prod fun i _ => (hs'.pos _).ne']
    have hderiv : ∀ i, HasDerivAt (fun s => Real.log (f s ((Φ s Z₀) i)))
        (inner ℝ (score f t ((Φ t Z₀) i)) (forceDefect ω f t (Φ t Z₀) i)) t := by
      intro i
      set Z := Φ t Z₀ with hZ
      have hpath : HasDerivAt (fun s => ((s, (Φ s Z₀) i) : ℝ × Phase))
          (1, ((Z i).2, particleForce (maxCutoffKernel ω (shortCutoff N)) Z i)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_pi.1 (hΦ.deriv Z₀ t) i)
      have hfd : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, Z i) :=
        (hf.contDiff.differentiable one_ne_zero) _
      have hpos : f t (Z i) ≠ 0 := ((hb t ⟨by linarith [ht.1], by linarith [ht.2]⟩).pos _).ne'
      have hG := hfd.hasFDerivAt.log (by exact hpos)
      have hcomp := hG.comp_hasDerivAt t hpath
      refine hcomp.congr_deriv ?_
      -- the value
      set Df := fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, Z i) with hDf
      have heq := hf.equation t (Z i).1 (Z i).2
      have hsplit : ((1 : ℝ), ((Z i).2, particleForce (maxCutoffKernel ω (shortCutoff N)) Z i)) =
          ((1 : ℝ), ((Z i).2, selfField ω f t (Z i).1)) +
            ((0 : ℝ), ((0 : Pos), forceDefect ω f t Z i)) := by
        ext <;> simp [forceDefect]
      have hscore := inner_score_eq_fderiv (f := f) (t := t) (Z i).1 (Z i).2 (forceDefect ω f t Z i)
        hG.differentiableAt
      rw [hG.fderiv] at hscore
      rw [hsplit, map_add, hscore]
      have heq' : Df (1, (Z i).2, selfField ω f t (Z i).1) = 0 := heq
      simp [heq']
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hderiv i)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact hsum.const_sub (Real.log (∏ i, fin (Z₀ i)))
end CoulombCutoff
