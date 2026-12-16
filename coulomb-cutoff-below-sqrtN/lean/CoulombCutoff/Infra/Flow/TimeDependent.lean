module

public import CoulombCutoff.Infra.Flow.Group
public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Infra.Flow.GlobalSolution
public import Mathlib.Analysis.ODE.Gronwall

/-!
# Time-dependent flows (evolution families)

Infrastructure I1, node A.I1.3 (PLAN §3). Realises the characteristics `φ_{t,s}` of the Vlasov
field `(x, v) ↦ (v, E_t(x))` used in rev4 §2 (eq:bounds sketch, L279-295) and R4.4.1, R4.4.3.
Lean form: `IsTimeDepFlow F φ` with `φ t s x` the position at time `t` of the solution of
`ẏ = F(r, y)` passing through `x` at time `s`; the Vlasov field is `vlasovField G`.
`IsTimeDepFlow (vlasovField (selfField ω f)) φ` is exactly `IsVlasovCharacteristic ω f φ`.

Main declarations: `IsTimeDepFlow`, `vlasovField`, `exists_flow_of_lipschitz_timedep`,
`timedepFlow_comp`, `timedepFlow_unique`, `isVlasovCharacteristic_iff`, `lipschitzWith_vlasovField`.
-/

@[expose] public section

namespace CoulombCutoff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `φ t s x` is the value at time `t` of the solution of `ẏ = F(r, y)` with `y(s) = x`
(A.I1.3). -/
structure IsTimeDepFlow (F : ℝ → E → E) (φ : ℝ → ℝ → E → E) : Prop where
  /-- `φ_{t,t} = id`. -/
  self : ∀ t x, φ t t x = x
  /-- The ODE in the first time variable. -/
  deriv : ∀ t x s, HasDerivAt (fun r => φ r t x) (F s (φ s t x)) s

/-- Forward Gronwall bound for two global solutions of `ẏ = F(r, y)`. -/
theorem timedep_dist_le_forward {K : NNReal} {F : ℝ → E → E} (hF : ∀ t, LipschitzWith K (F t))
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (F t (f t)) t) (hg : ∀ t, HasDerivAt g (F t (g t)) t)
    {a t : ℝ} (hat : a ≤ t) : dist (f t) (g t) ≤ dist (f a) (g a) * Real.exp (K * (t - a)) :=
  dist_le_of_trajectories_ODE (v := F) (K := K) (f := f) (g := g) (a := a) (b := t)
    (δ := dist (f a) (g a)) hF
    (fun r _ => (hf r).continuousAt.continuousWithinAt) (fun r _ => (hf r).hasDerivWithinAt)
    (fun r _ => (hg r).continuousAt.continuousWithinAt) (fun r _ => (hg r).hasDerivWithinAt)
    le_rfl t ⟨hat, le_rfl⟩

/-- Gronwall bound in both time directions for two global solutions of `ẏ = F(r, y)`. -/
theorem timedep_dist_le {K : NNReal} {F : ℝ → E → E} (hF : ∀ t, LipschitzWith K (F t))
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (F t (f t)) t) (hg : ∀ t, HasDerivAt g (F t (g t)) t)
    (a t : ℝ) : dist (f t) (g t) ≤ dist (f a) (g a) * Real.exp (K * |t - a|) := by
  rcases le_total a t with h | h
  · rw [abs_of_nonneg (by linarith)]
    exact timedep_dist_le_forward hF hf hg h
  · rw [abs_of_nonpos (by linarith)]
    have hF' : ∀ r, LipschitzWith K (fun (y : E) => -F (-r) y) := fun r => by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [dist_neg_neg] using (hF (-r)).dist_le_mul x y
    have key := timedep_dist_le_forward (F := fun r y => -F (-r) y) hF'
      (f := fun r => f (-r)) (g := fun r => g (-r))
      (fun r => by
        have := (hf (-r)).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this)
      (fun r => by
        have := (hg (-r)).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this)
      (a := -a) (t := -t) (by linarith)
    simpa using (by rw [show -t - -a = -(t - a) by ring] at key; simpa using key)

/-- A.I1.3 (uniqueness): two global solutions of `ẏ = F(r, y)` that agree at one time agree. -/
theorem timedep_ode_unique {K : NNReal} {F : ℝ → E → E} (hF : ∀ t, LipschitzWith K (F t))
    {f g : ℝ → E} (hf : ∀ t, HasDerivAt f (F t (f t)) t) (hg : ∀ t, HasDerivAt g (F t (g t)) t)
    {a : ℝ} (h : f a = g a) : f = g := by
  funext t
  have := timedep_dist_le hF hf hg a t
  rw [h, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

/-- A.I1.3 (I1, time-dependent; serves A.I4.1, R4.4.1): a field jointly continuous in `(t, x)`
and uniformly Lipschitz in `x` has a global two-parameter flow. -/
theorem exists_flow_of_lipschitz_timedep [FiniteDimensional ℝ E] {K : NNReal} {F : ℝ → E → E}
    (hcont : Continuous (Function.uncurry F)) (hF : ∀ t, LipschitzWith K (F t)) :
    ∃ φ : ℝ → ℝ → E → E, IsTimeDepFlow F φ := by
  choose y hy0 hy using fun (s : ℝ) (x : E) => exists_global_solution hcont hF s x
  exact ⟨fun t s x => y s x t, ⟨fun t x => hy0 t x, fun t x s => hy t x s⟩⟩

/-- A.I1.3: the evolution property `φ_{r,t} = φ_{r,s} ∘ φ_{s,t}`. -/
theorem timedepFlow_comp {K : NNReal} {F : ℝ → E → E} (hcont : Continuous (Function.uncurry F))
    (hF : ∀ t, LipschitzWith K (F t)) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (r s t : ℝ) (x : E) : φ r t x = φ r s (φ s t x) := by
  have := timedep_ode_unique hF (f := fun r => φ r t x) (g := fun r => φ r s (φ s t x))
    (fun r => hφ.deriv t x r) (fun r => hφ.deriv s _ r) (a := s) (by simp [hφ.self])
  exact congrFun this r

/-- A.I1.3 (uniqueness): two two-parameter flows of the same field agree. -/
theorem timedepFlow_unique {K : NNReal} {F : ℝ → E → E} (hF : ∀ t, LipschitzWith K (F t))
    {φ ψ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (hψ : IsTimeDepFlow F ψ) : φ = ψ := by
  funext r t x
  exact congrFun (timedep_ode_unique hF (f := fun r => φ r t x) (g := fun r => ψ r t x)
    (fun r => hφ.deriv t x r) (fun r => hψ.deriv t x r) (a := t) (by simp [hφ.self, hψ.self])) r

end General

/-- The Vlasov field `(x, v) ↦ (v, G(t, x))` on `Phase` (R4.1.4 characteristics; A.I1.3). -/
def vlasovField (G : ℝ → Pos → Pos) (t : ℝ) (z : Phase) : Phase := (z.2, G t z.1)

/-- A.I1.3 / A.Set.19: `IsVlasovCharacteristic ω f φ` is `IsTimeDepFlow` of
`vlasovField (selfField ω f)`. -/
theorem isVlasovCharacteristic_iff (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) :
    IsVlasovCharacteristic ω f φ ↔ IsTimeDepFlow (vlasovField (selfField ω f)) φ :=
  ⟨fun h => ⟨h.self, h.deriv⟩, fun h => ⟨h.self, h.deriv⟩⟩

/-- A.I1.3: if `G t` is `K`-Lipschitz then `vlasovField G t` is `max 1 K`-Lipschitz for the
product (max) norm of `Phase` (the field is `(v, G)`; used by A.I1.4, A.I2.3, A.I4.1). -/
theorem lipschitzWith_vlasovField {K : NNReal} {G : ℝ → Pos → Pos}
    (hG : ∀ t, LipschitzWith K (G t)) (t : ℝ) : LipschitzWith (max 1 K) (vlasovField G t) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  have h1 : dist z.2 z'.2 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
  have h2 : dist (G t z.1) (G t z'.1) ≤ K * dist z z' :=
    ((hG t).dist_le_mul _ _).trans (by gcongr; rw [Prod.dist_eq]; exact le_max_left _ _)
  have hm : (1 : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_left _ _
  have hK : (K : ℝ) ≤ ((max 1 K : NNReal) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [vlasovField, vlasovField, Prod.dist_eq]
  refine max_le ?_ ?_
  · simp only
    nlinarith [dist_nonneg (x := z) (y := z')]
  · simp only
    nlinarith [dist_nonneg (x := z) (y := z')]

end CoulombCutoff
