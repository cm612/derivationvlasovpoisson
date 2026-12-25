module

public import RieszChaos.ProofsB.MicLagWeak
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Triangular time average along characteristics (M4, triangular case)

For a jointly continuous `β : ℝ → Phase → Phase → ℝ` on `[0,T+1]` and a step `h > 0`, the
triangular time average

  `p r z z' = ∫_0^h (1 - u/h) β(r+u) (Φ_{r+u,r} z) (Φ_{r+u,r} z') du`

satisfies hypothesis (ii) of `MicLagWeak` with the drift
`D₀ s z z' = h⁻¹ ∫_0^h β(s+u)(Φ_{s+u,s} z)(Φ_{s+u,s} z') du - β s z z'`.

Times are clamped to `[0,T+1]` (`micClamp`): for `r ∈ [0,T+1]` and `u ∈ [0,h]` the clamp
changes nothing when `r + u ≤ T+1`, and beyond the interval the boundary value of `β` is used.
This makes the kernel defined for all `r` and gives the derivative at every `s ∈ [0,T+1]`,
including `s + h > T+1`, without requiring `β` outside the interval.

The proof uses the composition law `Φ_{t,r} ∘ Φ_{r,s} = Φ_{t,s}` to rewrite the kernel along a
characteristic as `∫_r^{r+h}(1-(w-r)/h) g(w) dw` with `g(w) = β(w)(Φ_{w,s}z)(Φ_{w,s}z')`,
then differentiates this by the fundamental theorem of calculus.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- Clamp of a time into `[0, T+1]`. -/
noncomputable def micClamp (T w : ℝ) : ℝ := max 0 (min w (T + 1))

lemma micClamp_mem {T : ℝ} (hT : 0 < T) (w : ℝ) : micClamp T w ∈ profileTimeInterval T :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma micClamp_continuous (T : ℝ) : Continuous (micClamp T) := by
  unfold micClamp
  fun_prop

lemma micClamp_of_mem {T w : ℝ} (hw : w ∈ profileTimeInterval T) : micClamp T w = w := by
  unfold micClamp
  rw [min_eq_left hw.2, max_eq_right hw.1]

/-- The triangular time average `p r z z'` with clamped times. -/
noncomputable def micTriKernel (T h : ℝ) (β : ℝ → Phase → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) : ℝ :=
  ∫ u in (0 : ℝ)..h,
    (1 - u / h) * β (micClamp T (r + u)) (Φ (micClamp T (r + u)) r z)
      (Φ (micClamp T (r + u)) r z')

/-- The drift `D₀ s z z' = h⁻¹ ∫_0^h β(s+u)(Φ_{s+u,s} z)(Φ_{s+u,s} z') du - β s z z'`. -/
noncomputable def micTriDrift (T h : ℝ) (β : ℝ → Phase → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) : ℝ :=
  h⁻¹ * (∫ u in (0 : ℝ)..h,
      β (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z) (Φ (micClamp T (s + u)) s z')) -
    β s z z'

/-- Representation of the weighted integral through primitives of `g` and `x g(x)`. -/
lemma mic_tri_repr {g : ℝ → ℝ} (hg : Continuous g) {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ∫ u in (0 : ℝ)..h, (1 - u / h) * g (r + u) =
      h⁻¹ * ((r + h) * ((∫ x in (0 : ℝ)..(r + h), g x) - ∫ x in (0 : ℝ)..r, g x) -
        ((∫ x in (0 : ℝ)..(r + h), x * g x) - ∫ x in (0 : ℝ)..r, x * g x)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable a b
  have hint2 : ∀ a b : ℝ, IntervalIntegrable (fun x => x * g x) volume a b :=
    fun a b => (continuous_id.mul hg).intervalIntegrable a b
  have hne : h ≠ 0 := hh.ne'
  have h1 : ∫ u in (0 : ℝ)..h, (1 - u / h) * g (r + u) =
      ∫ u in (0 : ℝ)..h, (fun w => (1 - (w - r) / h) * g w) (r + u) := by
    congr 1
    funext u
    simp
  rw [h1, intervalIntegral.integral_comp_add_left (fun w => (1 - (w - r) / h) * g w) r,
    add_zero]
  have h2 : ∀ w : ℝ, (1 - (w - r) / h) * g w = h⁻¹ * ((r + h) * g w - w * g w) := by
    intro w
    field_simp
    ring
  have h3 : ∫ w in r..(r + h), (1 - (w - r) / h) * g w =
      ∫ w in r..(r + h), h⁻¹ * ((r + h) * g w - w * g w) :=
    intervalIntegral.integral_congr (fun w _ => h2 w)
  rw [h3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun x => (r + h) * g x) (g := fun x => x * g x)
      ((continuous_const.mul hg).intervalIntegrable _ _) (hint2 r (r + h)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_interval_sub_left (hint 0 (r + h)) (hint 0 r),
    intervalIntegral.integral_interval_sub_left (hint2 0 (r + h)) (hint2 0 r)]

/-- **Triangular average satisfies (ii).** For `β` jointly continuous on `[0,T+1]`, `h > 0` and
`s ∈ [0,T+1]`, the map `r ↦ micTriKernel (r) (Φ r s z) (Φ r s z')` has derivative
`micTriDrift s z z'` at `r = s` within `[0,T+1]`. -/
theorem mic_tri_hasDerivWithinAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ)
    {h : ℝ} (hh : 0 < h) {β : ℝ → Phase → Phase → ℝ}
    (hβ : ContinuousOn (fun w : ℝ × Phase × Phase => β w.1 w.2.1 w.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z z' : Phase) :
    HasDerivWithinAt (fun r => micTriKernel T h β Φ r (Φ r s z) (Φ r s z'))
      (micTriDrift T h β Φ s z z') (profileTimeInterval T) s := by
  have hmem0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hΦs : ∀ c : Phase, ContinuousOn (fun t : ℝ => Φ t s c) (profileTimeInterval T) := by
    intro c
    have h0 : ContinuousOn (fun t : ℝ => Φ t 0 (Φ 0 s c)) (profileTimeInterval T) :=
      hframe.characteristics.contDiffOn.continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) (fun t ht => ⟨ht, mem_univ _⟩)
    exact h0.congr (fun t ht => (hframe.characteristics.composition t ht 0 hmem0 s hs c).symm)
  obtain ⟨g, hg_eq⟩ : ∃ g : ℝ → ℝ, g = fun w =>
      β (micClamp T w) (Φ (micClamp T w) s z) (Φ (micClamp T w) s z') := ⟨_, rfl⟩
  have hgc : Continuous g := by
    have hz : Continuous (fun w : ℝ => Φ (micClamp T w) s z) :=
      (hΦs z).comp_continuous (micClamp_continuous T) (fun w => micClamp_mem hT w)
    have hz' : Continuous (fun w : ℝ => Φ (micClamp T w) s z') :=
      (hΦs z').comp_continuous (micClamp_continuous T) (fun w => micClamp_mem hT w)
    have hmap : Continuous (fun w : ℝ =>
        ((micClamp T w, Φ (micClamp T w) s z, Φ (micClamp T w) s z') : ℝ × Phase × Phase)) :=
      (micClamp_continuous T).prodMk (hz.prodMk hz')
    rw [hg_eq]
    exact hβ.comp_continuous hmap (fun w => ⟨micClamp_mem hT w, mem_univ _⟩)
  have hrep : ∀ r ∈ profileTimeInterval T, micTriKernel T h β Φ r (Φ r s z) (Φ r s z') =
      ∫ u in (0 : ℝ)..h, (1 - u / h) * g (r + u) := by
    intro r hr
    have hc1 : ∀ u : ℝ, Φ (micClamp T (r + u)) r (Φ r s z) = Φ (micClamp T (r + u)) s z :=
      fun u => hframe.characteristics.composition _ (micClamp_mem hT _) r hr s hs z
    have hc2 : ∀ u : ℝ, Φ (micClamp T (r + u)) r (Φ r s z') = Φ (micClamp T (r + u)) s z' :=
      fun u => hframe.characteristics.composition _ (micClamp_mem hT _) r hr s hs z'
    unfold micTriKernel
    simp only [hc1, hc2, hg_eq]
  -- derivative of the primitive expression
  have hG : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, g t) (g x) x :=
    fun x => (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hK : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, t * g t) (x * g x) x :=
    fun x => ((continuous_id.mul hgc).integral_hasStrictDerivAt 0 x).hasDerivAt
  have hpl : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y + h), g t) (g (x + h)) x :=
    fun x => by simpa only [mul_one, Function.comp_def, id_eq] using (hG (x + h)).comp x ((hasDerivAt_id x).add_const h)
  have hKpl : ∀ x : ℝ, HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..(y + h), t * g t)
      ((x + h) * g (x + h)) x :=
    fun x => by simpa only [mul_one, Function.comp_def, id_eq] using (hK (x + h)).comp x ((hasDerivAt_id x).add_const h)
  have hΨ := (((hasDerivAt_id' s).add_const h).mul ((hpl s).sub (hG s))).sub
    ((hKpl s).sub (hK s))
  have hfun : (fun r : ℝ => ∫ u in (0 : ℝ)..h, (1 - u / h) * g (r + u)) =
      fun r : ℝ => h⁻¹ * ((r + h) * ((∫ x in (0 : ℝ)..(r + h), g x) - ∫ x in (0 : ℝ)..r, g x) -
        ((∫ x in (0 : ℝ)..(r + h), x * g x) - ∫ x in (0 : ℝ)..r, x * g x)) :=
    funext fun r => mic_tri_repr hgc hh r
  have hF : HasDerivAt (fun r : ℝ => ∫ u in (0 : ℝ)..h, (1 - u / h) * g (r + u))
      (h⁻¹ * ((∫ x in (0 : ℝ)..(s + h), g x) - ∫ x in (0 : ℝ)..s, g x) - g s) s := by
    rw [hfun]
    refine (hΨ.const_mul h⁻¹).congr_deriv ?_
    beta_reduce
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hgs : g s = β s z z' := by
    rw [hg_eq]
    simp only [micClamp_of_mem hs, hframe.characteristics.identity s hs]
  have hval : micTriDrift T h β Φ s z z' =
      h⁻¹ * ((∫ x in (0 : ℝ)..(s + h), g x) - ∫ x in (0 : ℝ)..s, g x) - g s := by
    have e1 : ∫ u in (0 : ℝ)..h, β (micClamp T (s + u)) (Φ (micClamp T (s + u)) s z)
        (Φ (micClamp T (s + u)) s z') = ∫ u in (0 : ℝ)..h, g (s + u) := by
      rw [hg_eq]
    have e2 : ∫ u in (0 : ℝ)..h, g (s + u) =
        (∫ x in (0 : ℝ)..(s + h), g x) - ∫ x in (0 : ℝ)..s, g x := by
      rw [intervalIntegral.integral_comp_add_left g s, add_zero,
        ← intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable 0 (s + h))
          (hgc.intervalIntegrable 0 s)]
    unfold micTriDrift
    rw [e1, e2, hgs]
  have hev : (fun r => micTriKernel T h β Φ r (Φ r s z) (Φ r s z')) =ᶠ[𝓝[profileTimeInterval T] s]
      (fun r : ℝ => ∫ u in (0 : ℝ)..h, (1 - u / h) * g (r + u)) :=
    eventually_nhdsWithin_of_forall (fun r hr => hrep r hr)
  rw [hval]
  exact hF.hasDerivWithinAt.congr_of_eventuallyEq hev (hrep s hs)

end RieszChaos.ProofsB
