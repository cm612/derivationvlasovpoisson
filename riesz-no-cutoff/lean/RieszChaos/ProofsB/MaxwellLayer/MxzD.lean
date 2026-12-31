module

public import RieszChaos.ProofsB.MaxwellLayer.MxzA
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.MaxwellLayer.MxeH
public import RieszChaos.ProofsB.MaxwellLayer.MxkK1
public import RieszChaos.ProofsB.MaxwellLayer.MxkA
public import RieszChaos.Proofs.Mass
public import RieszChaos.ProofsB.TailLocalization

/-! # The truncated energy: elementary facts for the proof of `mxz_one`

Probability of the product laws, the collision set, the chain rule for the truncated logarithm
along the flow, and two real inequalities. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The logarithmic correction `t ↦ -β Λ(W t z) + u P t z` of the energy step. -/
noncomputable def mxzQ {N : ℕ} (Λ : ℝ → ℝ) (β u : ℝ) (Wc P : ConfigObservable N) :
    ConfigObservable N :=
  fun t Z => -β * Λ (Wc t Z) + u * P t Z

/-- The one-particle density measure is a probability measure on the time interval. -/
theorem mxz_prob {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) : IsProbabilityMeasure (vlasovMeasure f s) := by
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  exact mxe_prob h hΦ hs

/-- The product law is a probability measure on the time interval. -/
theorem mxz_prob_prod {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (N : ℕ) : IsProbabilityMeasure (productLaw f s N) := by
  have := mxz_prob h hs
  exact isProbabilityMeasure_productLaw this

/-- Almost every configuration of the product law is collision-free. -/
theorem mxz_ae_free {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (N : ℕ) : ∀ᵐ Z ∂productLaw f s N, IsCollisionFree Z := by
  have hm : Measurable (f s) := (h.schwartz.contDiff s hs).continuous.measurable
  have hnull : productLaw f s N (collisionSet N) = 0 :=
    productMeasure_collisionSet_eq_zero hm N
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro Z hZ
  by_contra hn
  exact hZ ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hn)

/-- The chain rule for the truncated logarithm along the particle flow. -/
theorem mxz_derivWithin_comb {N : ℕ} {T : ℝ} (Λ : ℝ → ℝ) (hΛ : ContDiff ℝ 1 Λ) (β u : ℝ)
    (Wc P : ConfigObservable N) (S : ℝ → Config N → Config N) {s : ℝ}
    (hU : UniqueDiffWithinAt ℝ (profileTimeInterval T) s) (Z : Config N)
    (hW : DifferentiableWithinAt ℝ (fun t => Wc t (S (t - s) Z)) (profileTimeInterval T) s)
    (hP : DifferentiableWithinAt ℝ (fun t => P t (S (t - s) Z)) (profileTimeInterval T) s) :
    derivWithin (fun t => mxzQ Λ β u Wc P t (S (t - s) Z)) (profileTimeInterval T) s =
      -β * (deriv Λ (Wc s (S (s - s) Z)) *
        derivWithin (fun t => Wc t (S (t - s) Z)) (profileTimeInterval T) s) +
        u * derivWithin (fun t => P t (S (t - s) Z)) (profileTimeInterval T) s := by
  have hd : ∀ x, HasDerivAt Λ (deriv Λ x) x := fun x =>
    ((hΛ.differentiable (by norm_num)) x).hasDerivAt
  have h2 : HasDerivWithinAt (fun t => Λ (Wc t (S (t - s) Z)))
      (deriv Λ (Wc s (S (s - s) Z)) *
        derivWithin (fun t => Wc t (S (t - s) Z)) (profileTimeInterval T) s)
      (profileTimeInterval T) s :=
    (hd _).comp_hasDerivWithinAt s hW.hasDerivWithinAt
  have h3 := (h2.const_mul (-β)).add (hP.hasDerivWithinAt.const_mul u)
  unfold mxzQ
  exact h3.derivWithin hU

/-- The truncation minus its derivative at one is controlled by a power of the argument. -/
theorem mxz_one_sub_deriv {Λ : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hΛ1 : ∀ x : ℝ, |x| ≤ 1 → deriv Λ x = 1) (hΛb : ∀ x, |deriv Λ x| ≤ C)
    {q : ℕ} (x : ℝ) : |1 - deriv Λ x| ≤ (1 + C) * |x| ^ q := by
  by_cases hx : |x| ≤ 1
  · rw [hΛ1 x hx, sub_self, abs_zero]
    positivity
  · have hx' : 1 ≤ |x| := le_of_lt (not_le.mp hx)
    have hq' : 1 ≤ |x| ^ q := one_le_pow₀ hx'
    calc |1 - deriv Λ x| ≤ |1| + |deriv Λ x| := abs_sub _ _
      _ ≤ 1 + C := by rw [abs_one]; linarith [hΛb x]
      _ ≤ (1 + C) * |x| ^ q := le_mul_of_one_le_right (by linarith) hq'

/-- Young's inequality in the form used for the product `|w|^q |B|`. -/
theorem mxz_young (a b N : ℝ) (hN : 0 < N) : a * b ≤ (N * a ^ 2 + b ^ 2 / N) / 2 := by
  have key : (N * a ^ 2 + b ^ 2 / N) / 2 - a * b = (N * a - b) ^ 2 / (2 * N) := by
    field_simp
    ring
  have : 0 ≤ (N * a - b) ^ 2 / (2 * N) := div_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- The residual of the logarithmic correction at a collision-free configuration, split into the
velocity part against the potential, the velocity part against the kernel, the contribution of
`c`, and the symbol. -/
theorem mxz_resid_pointwise {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    (hsplit : MxzSplit) (hfield : MxzSplitField) (hE : StepEnergy') (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow 2 S)
    {τ r β u : ℝ} (hr : 0 < r) (hrτ : r ≤ τ) (Λ : ℝ → ℝ) (hΛ : ContDiff ℝ 1 Λ)
    (c : Pos → Pos) (hc : Continuous c) (a : Phase → Pos) (ha : Continuous a) {k : ℕ} {M : ℝ}
    (hcb : ∀ x, ‖c x‖ ≤ M * (1 + ‖x‖) ^ k) (hab : ∀ z, ‖a z‖ ≤ M * japaneseBracket z ^ k)
    (P : ConfigObservable N) (hPT : TransportDifferentiable T S P) {s : ℝ}
    (hsT : s ∈ Icc (0 : ℝ) T) (hvel : ∀ z, velocityScore f s z =
      -β • velocity z + s • c (position z) + u • a z)
    (Z : Config N) (hZ : IsCollisionFree Z) :
    varSupResidualAt T f S (mxzQ Λ β u (Wclamp T f χ τ r N) P) s Z =
      -β * B f s velocity (fun y => rieszKernel 2 y + gradient (Y χ τ r) y) Z +
        β * ((1 - deriv Λ (Wclamp T f χ τ r N s Z)) * B f s velocity (gradient (Y χ τ r)) Z) +
        s * B f s (fun z => c (position z)) (rieszKernel 2) Z +
        u * (particleTransportDerivative T S P s Z + B f s a (rieszKernel 2) Z) := by
  obtain ⟨_, htdW, hderW⟩ := hE hf χ hχ N S hS τ r hr hrτ
  have hs : s ∈ profileTimeInterval T := ⟨hsT.1, by linarith [hsT.2]⟩
  have hU : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith [hf.hT] : (0 : ℝ) < T + 1)) s hs
  have hWd := htdW s hs Z hZ
  have hPd := hPT s hs Z hZ
  have hsplitZ := hsplit hf (β := β) (u := u) hc ha hcb hab s hs hvel Z
  have hfZ := hfield hf χ hχ τ r hr hrτ s hs Z
  have hWder := hderW s hsT Z hZ
  unfold varSupResidualAt
  rw [mxz_derivWithin_comb Λ hΛ β u (Wclamp T f χ τ r N) P S hU Z hWd hPd]
  rw [sub_self, hS.zero] at *
  rw [hsplitZ, hfZ]
  have hPdt : derivWithin (fun t => P t (S (t - s) Z)) (profileTimeInterval T) s =
      particleTransportDerivative T S P s Z := rfl
  have hWdt : derivWithin (fun t => Wclamp T f χ τ r N t (S (t - s) Z)) (profileTimeInterval T) s =
      B f s velocity (gradient (Y χ τ r)) Z := hWder
  rw [hPdt, hWdt]
  ring

end RieszChaos.ProofsB.Mxw
