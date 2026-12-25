module

public import ChaosF.Final.Proofs.ThbN
public import ChaosF.Final.Proofs.ThbR

/-! # Thermal part: statements of B1-B5 (skeleton).

Proved elsewhere (no sorry): B1 (`thb_V_contDiff`, `thb_V_hasGradientAt`, `thb_V_nonneg`, `thb_V_le_C`,
`thb_V_le_inv`, `thb_V_eq_inv`; files ThbA, ThbB), B2 sup bound (`thb_cen_abs_le`, file ThbC), B2 row bound (`thb_row_L2`, file ThbD).

Here: the statements still open.  The row bound of B2 is `thb_row_L2` (file ThbD, proved).  `thb_upper_tail` (B3) and `thb_lower_tail` (B4) need
the moment inequality of Section `sec:log` (not available as a Lean lemma in the library); `thb_B_deriv` (B5) needs the
Vlasov transport identity for the centring. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- B3 (upper tail, `I:coretails`), proved in ThbG (`thb_upper_tail_bound`): for every `a > 0` there are `Ca`, `N0`,
independent of the density `f`, with `P(B_t^N > Ca p) <= exp(-a p)`, `p = likelihoodScale N`. -/
theorem thb_upper_tail {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∀ a : ℝ, 0 < a → ∃ Ca : ℝ, ∃ N0 : ℕ, ∀ f : ℝ → Phase → ℝ, DensData T pad C c f →
      ∀ N : ℕ, N0 ≤ N → ∀ β : ℝ, BetaRange β → ∀ t ∈ Icc (0 : ℝ) T,
      (productLaw f t N {Z : Config N | Ca * likelihoodScale N < thb_B ζ (coreRadius β N) f t Z}).toReal
        ≤ Real.exp (-(a * likelihoodScale N)) :=
  thb_upper_tail_bound hζ

/-- B4 (lower tail, `I:coretails`): for every `a > 0` there is `N0`, independent of the density `f`, with
`P(B_t^N < -p) <= exp(-a p)`.  OPEN (sorry): needs the positive definiteness of the centred `W_r` kernel and the row
`L^2` bound `O(sqrt r)` of `V_eps - W_r`; see ThbH.lean for the proved diagonal restoration. -/
theorem thb_lower_tail {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∀ a : ℝ, 0 < a → ∃ N0 : ℕ, ∀ f : ℝ → Phase → ℝ, DensData T pad C c f →
      ∀ N : ℕ, N0 ≤ N → ∀ β : ℝ, BetaRange β → ∀ t ∈ Icc (0 : ℝ) T,
      (productLaw f t N {Z : Config N | thb_B ζ (coreRadius β N) f t Z < -likelihoodScale N}).toReal
        ≤ Real.exp (-(a * likelihoodScale N)) :=
  thb_lower_tail_bound hζ

/-- B5 (time derivative along the flow, `I:thermal`): on `goodInitial`, the centred sum `B_t^N(Z_t)` has derivative
`-q sum_{i<j} ((v-v') . K_eps(x-x'))°(Z_i(t), Z_j(t))`. -/
theorem thb_B_deriv {N : ℕ} {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {β : ℝ} (Z : Config N) (hZ : Z ∈ goodInitial ζ β) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    HasDerivAt (fun s => thb_B ζ (coreRadius β N) f s (particleFlow ζ β s Z))
      (-(charge N) * pairSum Finset.univ
        (centreKernel (markLaw f t) (fun z z' => inner ℝ (z.2 - z'.2) (coreForce ζ (coreRadius β N) (z.1 - z'.1))))
        (particleFlow ζ β t Z)) t :=
  thb_B_deriv_proof hf hζ Z hZ ht

end ChaosF
