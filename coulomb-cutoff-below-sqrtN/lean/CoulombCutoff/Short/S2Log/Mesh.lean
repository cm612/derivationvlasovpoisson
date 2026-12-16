module

public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Short.S2Log.FixedTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The mesh argument (Theorem 1, step 5)

Realises step 5 of the proof of rev4 Theorem 1 (node A.S2.12): "test `P` also on a sufficiently
fine polynomial mesh starting at `s` and interpolate from the preceding mesh point to obtain
`sup |P| = o(p)` up to the stop".

Lean form: (i) `abs_le_of_mesh`, a deterministic interpolation lemma for a function whose increments are
integrals of an interval-integrable `Q̃` with `|Q̃| ≤ L` (F31: replaces "Lipschitz with derivative
at most `L` where it exists"); (ii) `sup_P_small_on_mesh`, the union bound
over the mesh `u_m = s + m h`, `h = δ p N^{-κ}`: on the event "initial velocities `≤ N`, not yet
stopped", `sup_{[s,T]} |P| > 2δ p` has `initialLaw` measure at most
`(⌈(T-s)/h⌉ + 1) e^{(2β - A) p}`, where the fixed-time smallness (`|P| > δ p` at time `u` lies in the slice `G_u` of a measurable
`G`, of mass `≤ e^{-Ap}`) at the mesh times is the hypothesis, transferred by `eq:transfer` at
level `2β`; the integral identity for `P` along the flow holds for a.e. `Z₀` (hypothesis `hint`,
with `initialLaw ≪ volume`).
The paper does not state the mesh size; the polynomial derivative bound `N^κ` of Proposition 3
(A.S4.23) fixes it.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Interpolation (A.S2.12): if `g` has increments `g y - g x = ∫_x^y Q̃` on `[a,b]` with `Q̃`
interval integrable and `|Q̃| ≤ L` there, and `|g| ≤ δ'` on the mesh `a + m h ≤ b`, then
`|g| ≤ δ' + L h` on `[a,b]`. -/
theorem abs_le_of_mesh {g Qt : ℝ → ℝ} {a b h L δ' : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hint : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc x b,
      IntervalIntegrable Qt volume x y ∧ g y - g x = ∫ r in x..y, Qt r)
    (hQ : ∀ u ∈ Set.Icc a b, |Qt u| ≤ L)
    (hmesh : ∀ m : ℕ, a + m * h ≤ b → |g (a + m * h)| ≤ δ') :
    ∀ u ∈ Set.Icc a b, |g u| ≤ δ' + L * h := by
  intro u hu
  set n : ℕ := ⌊(u - a) / h⌋₊ with hn
  have h0 : 0 ≤ (u - a) / h := div_nonneg (sub_nonneg.2 hu.1) hh.le
  have h1 : (n : ℝ) ≤ (u - a) / h := Nat.floor_le h0
  have h2 : (u - a) / h < n + 1 := Nat.lt_floor_add_one _
  have hm1 : (n : ℝ) * h ≤ u - a := by rwa [le_div_iff₀ hh] at h1
  have hm2 : u - a < (n + 1) * h := by rwa [div_lt_iff₀ hh] at h2
  have hmu : a + n * h ≤ u := by linarith
  have hmb : a + n * h ≤ b := hmu.trans hu.2
  have hma : a ≤ a + n * h := by
    have : (0 : ℝ) ≤ n * h := by positivity
    linarith
  obtain ⟨hI, hEq⟩ := hint (a + n * h) ⟨hma, hmb⟩ u ⟨hmu, hu.2⟩
  have hbd : ‖∫ r in (a + n * h)..u, Qt r‖ ≤ L * |u - (a + n * h)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [Set.uIoc_of_le hmu] at hr
    exact hQ r ⟨hma.trans hr.1.le, hr.2.trans hu.2⟩
  have hlen : |u - (a + n * h)| ≤ h := by
    rw [abs_of_nonneg (by linarith)]; nlinarith
  have hm := hmesh n hmb
  have : |g u| ≤ |g (a + n * h)| + |g u - g (a + n * h)| := by
    have := abs_add_le (g (a + n * h)) (g u - g (a + n * h))
    simpa using this
  rw [hEq] at this
  rw [Real.norm_eq_abs] at hbd
  nlinarith [mul_le_mul_of_nonneg_left hlen hL]

/-- rev4 Theorem 1, step 5 (A.S2.12): `sup_{[s,T]} |P| ≤ 2 δ p` up to the stop, except on an
event of `initialLaw`-measure at most `(⌈(T-s)/h⌉ + 1) e^{(2β - A) p}`. Measurability of `f u`
(implicit in the paper: `f` is a classical solution) is a hypothesis, as in `stopped_failure_prob_le`. -/
theorem sup_P_small_on_mesh {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {ω : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {P Q : ℝ → Config N → ℝ} {G : Set (ℝ × Config N)} {T s β A δ κ h : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hβ : 1 ≤ β)
    (hδ : 0 < δ) (hh : h = δ * pScale N * (N : ℝ) ^ (-κ))
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) →
      |Q t Z| ≤ (N : ℝ) ^ κ)
    (hac : initialLaw fin N ≪ (volume : Measure (Config N)))
    (hint : ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
      ∀ s' ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s' T,
        IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s' t ∧
        P t (Φ t Z₀) - P s' (Φ s' Z₀) = ∫ r in s'..t, Q r (Φ r Z₀))
    (hvel : ∀ Z₀ : Config N, (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, ‖(Φ t Z₀ i).2‖ ≤ (N : ℝ) ^ 2)
    (hpos : ∀ u ∈ Set.Icc s T, ∀ z, 0 < f u z) (hfm : ∀ u ∈ Set.Icc s T, Measurable (f u))
    (hlaw : ∀ u ∈ Set.Icc s T, (initialLaw fin N).map (Φ u) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin u Z)))
    (hG : MeasurableSet G)
    (hmesh : ∀ u ∈ Set.Icc s T, {Z | δ * pScale N < |P u Z|} ⊆ Prod.mk u ⁻¹' G ∧
      Measure.pi (fun _ : Fin N => vlasovMeasure f u) (Prod.mk u ⁻¹' G) ≤
        ENNReal.ofReal (Real.exp (-(A * pScale N)))) :
    initialLaw fin N {Z₀ | (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) ∧
        (∀ u ∈ Set.Icc s T, logRatio Φ f fin u Z₀ < 2 * β * pScale N) ∧
        ∃ u ∈ Set.Icc s T, 2 * δ * pScale N < |P u (Φ u Z₀)|} ≤
      ((⌈(T - s) / h⌉₊ + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp ((2 * β - A) * pScale N)) := by
  sorry

end CoulombCutoff
