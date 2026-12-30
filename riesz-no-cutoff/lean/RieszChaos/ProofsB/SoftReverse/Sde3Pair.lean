module

public import RieszChaos.ProofsB.SoftReverse.Sde3Chain
public import RieszChaos.ProofsB.SoftReverse.Sde3Pdiff
public import RieszChaos.ProofsB.SoftReverse.Sde3Cont

/-! # Derivative of the two-point kernel along a pair of particle paths (prefix `sde3_`, T3-T4)

* `sde3H`: the Volterra integrand `H_u(z,z') = W_u(z,z') + W_u(z',z) - (T*Q+QT)(z,z')`, `Q = P_{u,t}`;
* `sde3_volterra_diff`: `P_{r',t} - P_{r,t} = -∫_r^{r'} H_u du` (from the Volterra identity);
* `sde3_pair_hasDeriv`: the chain rule for `r ↦ P_{r,t}(x_r, y_r)` at an interior time. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The Volterra integrand `H_u(z,z') = W_u(z,z') + W_u(z',z) - (T*Q+QT)(z,z')` with `Q = P_{u,t}`. -/
noncomputable def sde3H (μ : Measure Phase) (W : ℝ → Phase → Phase → ℝ)
    (P : ℝ → ℝ → Phase → Phase → ℝ) (t u : ℝ) (a : Phase × Phase) : ℝ :=
  W u a.1 a.2 + W u a.2 a.1 - sdeTQ μ W u (P u t) a.1 a.2

/-- Interval integrability of `u ↦ H_u(a)` between two times of `[0,T]`. -/
lemma sde3H_intervalIntegrable {T t : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hHc : ContinuousOn (fun p : ℝ × (Phase × Phase) => sde3H μ W P t p.1 p.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {x y : ℝ} (hx : x ∈ softTimeInterval T) (hy : y ∈ softTimeInterval T) (a : Phase × Phase) :
    IntervalIntegrable (fun u => sde3H μ W P t u a) volume x y := by
  have hsub : uIcc x y ⊆ softTimeInterval T := uIcc_subset_Icc hx hy
  have hc : ContinuousOn (fun u => sde3H μ W P t u a) (uIcc x y) :=
    (hHc.comp (f := fun u : ℝ => (u, a)) (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨hsub hu, mem_univ _⟩)).mono (subset_refl _)
  exact hc.intervalIntegrable

/-- The Volterra difference identity: `P_{r',t} - P_{r,t} = -∫_r^{r'} H_u du` on `[0,T]`. -/
lemma sde3_volterra_diff {T t : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    {P : ℝ → ℝ → Phase → Phase → ℝ}
    (ht : t ∈ softTimeInterval T)
    (hPv : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      P s t z z' = ∫ u in s..t, sde3H μ W P t u (z, z'))
    (hHc : ContinuousOn (fun p : ℝ × (Phase × Phase) => sde3H μ W P t p.1 p.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    {r r' : ℝ} (hr : r ∈ softTimeInterval T) (hr' : r' ∈ softTimeInterval T) (a : Phase × Phase) :
    P r' t a.1 a.2 - P r t a.1 a.2 = -∫ u in r..r', sde3H μ W P t u a := by
  have e1 : P r t a.1 a.2 = ∫ u in r..t, sde3H μ W P t u a := hPv r hr a.1 a.2
  have e2 : P r' t a.1 a.2 = ∫ u in r'..t, sde3H μ W P t u a := hPv r' hr' a.1 a.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (sde3H_intervalIntegrable hHc hr hr' a) (sde3H_intervalIntegrable hHc hr' ht a)
  rw [e1, e2, ← hadd]
  ring

/-- The chain rule for `r ↦ P_{r,t}(x_r, y_r)` at an interior time `r0 ∈ (0,T)`. -/
lemma sde3_pair_hasDeriv {T t : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    {P : ℝ → ℝ → Phase → Phase → ℝ}
    (ht : t ∈ softTimeInterval T)
    (hPv : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      P s t z z' = ∫ u in s..t, sde3H μ W P t u (z, z'))
    (hHc : ContinuousOn (fun p : ℝ × (Phase × Phase) => sde3H μ W P t p.1 p.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hsym : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase, P s t z z' = P s t z' z)
    (hC1 : ∀ s ∈ softTimeInterval T, ContDiff ℝ 1 (fun p : Phase × Phase => P s t p.1 p.2))
    {r0 : ℝ} (hr0 : r0 ∈ Ioo 0 T) {x y : ℝ → Phase} {dx dy : Phase}
    (hx : HasDerivAt x dx r0) (hy : HasDerivAt y dy r0) :
    HasDerivAt (fun r => P r t (x r) (y r))
      (-sde3H μ W P t r0 (x r0, y r0)
        + (sdeD1 (P r0 t) (x r0) (y r0) dx + sdeD1 (P r0 t) (y r0) (x r0) dy)) r0 := by
  have hr0I : r0 ∈ softTimeInterval T := Ioo_subset_Icc_self hr0
  have hJ : Ioo 0 T ∈ 𝓝 r0 := Ioo_mem_nhds hr0.1 hr0.2
  have hJI : ∀ r ∈ Ioo 0 T, r ∈ softTimeInterval T := fun r hr => Ioo_subset_Icc_self hr
  have hQ : Differentiable ℝ (fun p : Phase × Phase => P r0 t p.1 p.2) :=
    fun p => ((hC1 r0 hr0I).differentiable one_ne_zero) p
  have hsymQ : ∀ a b : Phase, P r0 t a b = P r0 t b a := fun a b => hsym r0 hr0I a b
  have hHmem : (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) ∈ 𝓝 (r0, (x r0, y r0)) :=
    prod_mem_nhds (Icc_mem_nhds hr0.1 hr0.2) univ_mem
  have hcont := sde3_chain_gen (E := Phase × Phase) (fun r a => P r t a.1 a.2)
    (sde3H μ W P t) hJ
    (fun r hr r' hr' a => sde3_volterra_diff ht hPv hHc (hJI r hr) (hJI r' hr') a)
    (fun r hr r' hr' a => sde3H_intervalIntegrable hHc (hJI r hr) (hJI r' hr') a)
    (hHc.continuousAt hHmem)
    ((hQ (x r0, y r0)).hasFDerivAt)
    (hx.prodMk hy) rfl
  have hD : fderiv ℝ (fun p : Phase × Phase => P r0 t p.1 p.2) (x r0, y r0) (dx, dy)
      = sdeD1 (P r0 t) (x r0) (y r0) dx + sdeD1 (P r0 t) (y r0) (x r0) dy := by
    have hsplit : ((dx, dy) : Phase × Phase) = (dx, 0) + (0, dy) := by simp
    rw [hsplit, map_add, sde3_fderiv_inl (P r0 t) hQ (x r0) (y r0) dx,
      sde3_fderiv_swap (P r0 t) hsymQ hQ (x r0) (y r0) dy]
  rw [hD] at hcont
  exact hcont

end RieszChaos.ProofsB
