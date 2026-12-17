module

public import CoulombCutoff.Long.S4Pair.Defs

/-!
# rev3 §4.4: auxiliary lemmas for `taylor_identity` (node B.4.11)

Auxiliary to `taylor_identity` (`Taylor.lean`; rev3 L1286-1292); no numbered statement is realised
here.  With `ℓ = log g_t`, `ψ = ∇_v ℓ` (`score`), `D_0 = ∂_t + v·∇_x + E·∇_v`:
* `taylor_transport_log`: `D_0 ℓ = 0` (from `g_s(φ_{s,t} z) = g_t(z)`);
* `taylor_slice_v`, `taylor_slice_x`: partial derivatives are the full derivative applied to a
  partial direction;
* `taylor_dzero_score`: `D_0 ψ = -∇_x ℓ` at points of differentiability of `ψ` (the variation
  equation; sorried, risk H).

Main declarations: `taylor_transport_log`, `taylor_dzero_score`.
-/

@[expose] public section

namespace CoulombCutoff

/-- First component of a differentiable phase-space path. -/
theorem taylor_hasDerivAt_fst {φ : ℝ → Phase} {d : Phase} {t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun s => (φ s).1) d.1 t :=
  (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-- Second component of a differentiable phase-space path. -/
theorem taylor_hasDerivAt_snd {φ : ℝ → Phase} {d : Phase} {t : ℝ} (h : HasDerivAt φ d t) :
    HasDerivAt (fun s => (φ s).2) d.2 t :=
  (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t h

/-- Partial derivative in the velocity variable of a function of `(t, (x, v))`. -/
theorem taylor_slice_v {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase → β) (t : ℝ) (x v : Pos) (hF : DifferentiableAt ℝ F (t, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (x, u))) v w = fderiv ℝ F (t, (x, v)) (0, (0, w)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (x, u)))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
    (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  have := (hF.hasFDerivAt.comp v hι).fderiv
  rw [show (fun u : Pos => F (t, (x, u))) = F ∘ (fun u : Pos => (t, (x, u))) from rfl, this]
  simp

/-- Partial derivative in the position variable of a function of `(t, (x, v))`. -/
theorem taylor_slice_x {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (F : ℝ × Phase → β) (t : ℝ) (x v : Pos) (hF : DifferentiableAt ℝ F (t, (x, v))) (w : Pos) :
    fderiv ℝ (fun u : Pos => F (t, (u, v))) x w = fderiv ℝ F (t, (x, v)) (0, (w, 0)) := by
  have hι : HasFDerivAt (fun u : Pos => (t, (u, v)))
      ((0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) x :=
    (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  have := (hF.hasFDerivAt.comp x hι).fderiv
  rw [show (fun u : Pos => F (t, (u, v))) = F ∘ (fun u : Pos => (t, (u, v))) from rfl, this]
  simp

/-- `log g` is jointly differentiable when `g` is `C¹` and positive. -/
theorem taylor_log_differentiable (g : ℝ → Phase → ℝ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => g p.1 p.2)) (hpos : ∀ t z, 0 < g t z)
    (p : ℝ × Phase) :
    DifferentiableAt ℝ (fun p : ℝ × Phase => Real.log (g p.1 p.2)) p :=
  ((hg.differentiable one_ne_zero) p).log (hpos p.1 p.2).ne'

/-- The score tested against `w` is the velocity derivative of `log g`. -/
theorem taylor_inner_score (g : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) (w : Pos) :
    inner ℝ (score g t z) w = fderiv ℝ (fun u : Pos => Real.log (g t (z.1, u))) z.2 w := by
  rw [score, gradient, InnerProductSpace.toDual_symm_apply]

/-- **`D_0 log g = 0`** (rev3 L1286-1288; B.4.11): from `g_s(φ_{s,t} z) = g_t(z)` and the
characteristic ODE, `ℓ = log g` has `∂_t ℓ + v·∇_x ℓ + E·∇_v ℓ = 0` at every `(t, z)`. -/
theorem taylor_transport_log (e : PairEnv) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2)) (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z) (t : ℝ) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => Real.log (e.g p.1 p.2)) (t, z)
      (1, (z.2, selfField e.ω e.f t z.1)) = 0 := by
  have h0 : HasDerivAt (fun r => e.φ r t z) (z.2, selfField e.ω e.f t z.1) t := by
    simpa [hchar.self] using hchar.deriv t z t
  have hP : HasDerivAt (fun s : ℝ => (s, e.φ s t z)) (1, (z.2, selfField e.ω e.f t z.1)) t :=
    (hasDerivAt_id t).prodMk h0
  have hℓ : HasFDerivAt (fun p : ℝ × Phase => Real.log (e.g p.1 p.2))
      (fderiv ℝ (fun p : ℝ × Phase => Real.log (e.g p.1 p.2)) (t, z)) (t, e.φ t t z) := by
    rw [hchar.self]
    exact (taylor_log_differentiable e.g hg hpos _).hasFDerivAt
  have h1 := hℓ.comp_hasDerivAt t hP
  have h2 : HasDerivAt (fun s : ℝ => Real.log (e.g s (e.φ s t z))) 0 t := by
    have : (fun s : ℝ => Real.log (e.g s (e.φ s t z))) = fun _ => Real.log (e.g t z) := by
      funext s; rw [htr]
    rw [this]; exact hasDerivAt_const _ _
  exact h1.unique h2

/-- **`D_0 ψ = -∇_x ℓ`** (rev3 L1286-1292; B.4.11): at a point where `ψ = ∇_v log g` is
differentiable, `(∂_t + v·∇_x + E·∇_v) ψ = -∇_x log g`, tested against any `w ∈ ℝ³`.
Risk H. Informal proof: differentiate `ℓ(s, φ_{s,t} z) = ℓ(t, z)` in the velocity of `z` in the
direction `w`, using that `z ↦ φ_{s,t} z` is `C¹` with `D_vφ_{t,t} = (0, 1)` and (variation
equation) `∂_s D_vφ_{s,t}|_{s=t} w = (w, 0)`; this gives
`ψ(s, φ_s z)·V(s) + ∇_xℓ(s, φ_s z)·X(s) = ψ(t, z)·w` with `V(t) = w, V'(t) = 0, X(t) = 0, X'(t) = w`;
differentiate at `s = t`: only `ψ` along the path needs to be differentiable (hypothesis), and
`∇_xℓ` is continuous with `X(t) = 0`.  The repo lemmas `IsVlasovCharacteristic.contDiff_one_initial`
and `..differentiableAt_fderiv_initial` carry a harmless hypothesis `ω = ±1` (used only to call
`IsVlasovCharacteristic.continuous`, which is `continuous_aux` without it). -/
theorem taylor_dzero_score (e : PairEnv) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2)) (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z) (t : ℝ) (z : Phase)
    (hψ : DifferentiableAt ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z)) (w : Pos) :
    inner ℝ (fderiv ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, z)
        (1, (z.2, selfField e.ω e.f t z.1))) w =
      -fderiv ℝ (fun p : ℝ × Phase => Real.log (e.g p.1 p.2)) (t, z) (0, (w, 0)) := by
  sorry

end CoulombCutoff
