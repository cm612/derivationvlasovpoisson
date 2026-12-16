module

public import CoulombCutoff.Infra.Flow.Existence
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Group property of Lipschitz flows

Infrastructure I1, node A.I1.2 (PLAN §3). Serves the definition of `F_N` (R4.2.2:
`F_N(t, Z) = ∏ f_in((Φ_{-t} Z)_i)` is constant along the flow), Liouville (A.I2.4) and A.S2.2.
Lean form: for a globally Lipschitz field, any two flows coincide (uniqueness), hence
`Φ (s + t) = Φ s ∘ Φ t`, `Φ t` is bijective with inverse `Φ (-t)`.

Main declarations: `flow_unique`, `flow_zero`, `flow_add`, `flow_neg_comp`, `flow_bijective`.
-/

@[expose] public section

namespace CoulombCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward uniqueness at time `0` for global solutions of `ẏ = F(y)`. -/
theorem ode_forward_unique {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (F (f t)) t) (hg : ∀ t, HasDerivAt g (F (g t)) t)
    (h : f 0 = g 0) {t : ℝ} (ht : 0 ≤ t) : f t = g t := by
  have := dist_le_of_trajectories_ODE (v := fun _ => F) (K := K) (f := f) (g := g) (a := 0)
    (b := t) (δ := 0) (fun _ => hF)
    (fun r _ => (hf r).continuousAt.continuousWithinAt)
    (fun r _ => (hf r).hasDerivWithinAt)
    (fun r _ => (hg r).continuousAt.continuousWithinAt)
    (fun r _ => (hg r).hasDerivWithinAt) (by simp [h]) t ⟨ht, le_rfl⟩
  simpa using this

/-- Two global solutions of `ẏ = F(y)` agreeing at time `0` agree everywhere. -/
theorem ode_global_unique {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (F (f t)) t) (hg : ∀ t, HasDerivAt g (F (g t)) t)
    (h : f 0 = g 0) : f = g := by
  funext t
  rcases le_total 0 t with ht | ht
  · exact ode_forward_unique hF hf hg h ht
  · have hF' : LipschitzWith K (fun y => -F y) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [dist_neg_neg] using hF.dist_le_mul x y
    have key := ode_forward_unique hF' (f := fun r => f (-r)) (g := fun r => g (-r))
      (fun r => by
        have := (hf (-r)).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this)
      (fun r => by
        have := (hg (-r)).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this)
      (by simpa using h) (t := -t) (by linarith)
    simpa using key

/-- A.I1.2 (I1, uniqueness): two flows of a globally Lipschitz field agree. -/
theorem flow_unique {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ Ψ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (hΨ : IsFlow F Ψ) : Φ = Ψ := by
  funext t x
  exact congrFun (ode_global_unique hF (hΦ.deriv x) (hΨ.deriv x)
    ((hΦ.zero x).trans (hΨ.zero x).symm)) t

/-- A.I1.2: `Φ 0 = id`. -/
theorem flow_zero {F : E → E} {Φ : ℝ → E → E} (hΦ : IsFlow F Φ) : Φ 0 = id := by
  funext x
  exact hΦ.zero x

/-- A.I1.2 (I1, group property): `Φ (s + t) x = Φ s (Φ t x)`. -/
theorem flow_add {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (s t : ℝ) (x : E) : Φ (s + t) x = Φ s (Φ t x) := by
  have h := ode_global_unique hF (f := fun r => Φ (r + t) x) (g := fun r => Φ r (Φ t x))
    (fun r => by
      have := (hΦ.deriv x (r + t)).comp_add_const r t
      simpa using this)
    (fun r => hΦ.deriv _ r) (by simp [hΦ.zero])
  exact congrFun h s

/-- A.I1.2: `Φ (-t) (Φ t x) = x` (used for `F_N` constant along the flow, R4.2.2). -/
theorem flow_neg_comp {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (t : ℝ) (x : E) : Φ (-t) (Φ t x) = x := by
  rw [← flow_add hF hΦ (-t) t x, neg_add_cancel, hΦ.zero]

/-- A.I1.2: each time-`t` map is a bijection of `E`. -/
theorem flow_bijective {K : NNReal} {F : E → E} (hF : LipschitzWith K F) {Φ : ℝ → E → E}
    (hΦ : IsFlow F Φ) (t : ℝ) : Function.Bijective (Φ t) := by
  refine Function.bijective_iff_has_inverse.2 ⟨Φ (-t), flow_neg_comp hF hΦ t, fun x => ?_⟩
  simpa using flow_neg_comp hF hΦ (-t) x

end CoulombCutoff
