module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A compact set of paths in `C([0,T], H)` (Arzelà–Ascoli; infrastructure I7)

Auxiliary lemma for `CoulombCutoff.isTightMeasureSet_of_modulus` (node B.I7.3).

`isCompact_of_modulus_marginal`: for a dense sequence `q` of times, compact sets `K i ⊆ H` and
moduli `δ k > 0`, the set of paths `f` with `f (q i) ∈ K i` for all `i` and
`‖f t - f s‖ ≤ 1 / (k + 1)` whenever `|t - s| ≤ δ k`, for all `k`, is compact in `C([0,T], H)`
(`H` complete). Proof: the set is equicontinuous, its image in the product space `[0,T] → H` is
closed (all conditions are pointwise) and contained in a product of compact sets (each `f t` is
within `1 / (k + 1)` of some compact `K i`, for every `k`, so `{f t}` is totally bounded), hence
compact by Tychonoff; conclude with Mathlib's `ArzelaAscoli.isCompact_of_equicontinuous`.
-/

@[expose] public section

namespace CoulombCutoff

open Filter Topology

/-- **The Arzelà–Ascoli compact set** (Billingsley, Convergence of Probability Measures, Thm 7.2;
Kallenberg, Foundations of Modern Probability, Thm A5.2): marginal compact sets along a dense
sequence of times and a uniform modulus of continuity give a compact set of `C([0,T], H)`. -/
theorem isCompact_of_modulus_marginal {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {T : ℝ} (q : ℕ → Set.Icc (0 : ℝ) T) (hq : DenseRange q) (K : ℕ → Set H)
    (hK : ∀ i, IsCompact (K i)) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k) :
    IsCompact {f : C(Set.Icc (0 : ℝ) T, H) | (∀ i, f (q i) ∈ K i) ∧
      ∀ k : ℕ, ∀ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ k → ‖f t - f s‖ ≤ 1 / (k + 1)} := by
  set S := {f : C(Set.Icc (0 : ℝ) T, H) | (∀ i, f (q i) ∈ K i) ∧
      ∀ k : ℕ, ∀ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ k → ‖f t - f s‖ ≤ 1 / (k + 1)}
    with hSdef
  set S' : Set (Set.Icc (0 : ℝ) T → H) := {g | (∀ i, g (q i) ∈ K i) ∧
      ∀ k : ℕ, ∀ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ k → ‖g t - g s‖ ≤ 1 / (k + 1)}
    with hS'def
  -- uniform equicontinuity of `S'`
  have hequi : ∀ ε > 0, ∃ η > 0, ∀ x x₀ : Set.Icc (0 : ℝ) T, dist x x₀ < η →
      ∀ g ∈ S', dist (g x₀) (g x) < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨δ k, hδ k, fun x x₀ hx g hg => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at hx
    rw [dist_eq_norm]
    have := hg.2 k x x₀ (by rw [abs_sub_comm]; exact hx.le)
    exact lt_of_le_of_lt this hk
  -- `S` is the set of continuous elements of `S'`, and all elements of `S'` are continuous
  have himage : ContinuousMap.toFun '' S = S' := by
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact hf
    · intro hg
      have hcont : Continuous g := by
        refine Metric.continuous_iff.2 fun x₀ ε hε => ?_
        obtain ⟨η, hη, h⟩ := hequi ε hε
        exact ⟨η, hη, fun x hx => by rw [dist_comm]; exact h x x₀ hx g hg⟩
      exact ⟨⟨g, hcont⟩, hg, rfl⟩
  -- `S'` is closed in the product topology
  have hclosed : IsClosed S' := by
    have h1 : IsClosed {g : Set.Icc (0 : ℝ) T → H | ∀ i, g (q i) ∈ K i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => (hK i).isClosed.preimage (continuous_apply _)
    have h2 : IsClosed {g : Set.Icc (0 : ℝ) T → H | ∀ k : ℕ, ∀ s t : Set.Icc (0 : ℝ) T,
        |(t : ℝ) - s| ≤ δ k → ‖g t - g s‖ ≤ 1 / (k + 1)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_iInter fun _ =>
          isClosed_le ((continuous_apply t).sub (continuous_apply s)).norm continuous_const
    exact h1.inter h2
  -- pointwise relative compactness
  have hpt : ∀ t : Set.Icc (0 : ℝ) T, IsCompact (closure ((fun g => g t) '' S')) := by
    intro t
    have htb : TotallyBounded ((fun g => g t) '' S') := by
      refine Metric.totallyBounded_iff.2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨i, hi⟩ := Metric.denseRange_iff.1 hq t (δ k) (hδ k)
      obtain ⟨F, -, hFfin, hF⟩ := finite_cover_balls_of_compact (hK i) (half_pos hε)
      refine ⟨F, hFfin, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨y, hyF, hy⟩ := Set.mem_iUnion₂.1 (hF (hg.1 i))
      refine Set.mem_iUnion₂.2 ⟨y, hyF, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq] at hi
      have h1 : ‖g t - g (q i)‖ ≤ 1 / (k + 1) := hg.2 k (q i) t hi.le
      rw [Metric.mem_ball] at hy ⊢
      calc dist (g t) y ≤ dist (g t) (g (q i)) + dist (g (q i)) y := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            rw [dist_eq_norm (g t)]
            exact add_lt_add_of_le_of_lt (h1.trans hk.le) hy
        _ = ε := add_halves ε
    exact htb.closure.isCompact_of_isClosed isClosed_closure
  have hS'comp : IsCompact S' :=
    (isCompact_univ_pi hpt).of_isClosed_subset hclosed fun g hg =>
      Set.mem_univ_pi.2 fun t => subset_closure ⟨g, hg, rfl⟩
  refine ArzelaAscoli.isCompact_of_equicontinuous S (by rw [himage]; exact hS'comp) ?_
  intro x₀
  refine Metric.equicontinuousAt_iff.2 fun ε hε => ?_
  obtain ⟨η, hη, h⟩ := hequi ε hε
  exact ⟨η, hη, fun x hx f => h x x₀ hx f f.2⟩

end CoulombCutoff
