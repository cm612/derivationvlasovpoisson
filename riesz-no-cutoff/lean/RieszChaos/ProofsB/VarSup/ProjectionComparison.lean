module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace RieszChaos.ProofsB

open Filter
open scoped Topology

/-- Two projected quantities with a common approximation limit are eventually
within the sum of their approximation errors and any positive slack. -/
theorem varSup_projection_comparison {x y j l g a b : ℕ → ℝ} {J G B ε : ℝ}
    (hj : Tendsto j atTop (𝓝 J)) (hl : Tendsto l atTop (𝓝 J))
    (hg : Tendsto g atTop (𝓝 G)) (ha : Tendsto a atTop (𝓝 B)) (hb : Tendsto b atTop (𝓝 B))
    (hx : ∀ n, |x n - j n| ≤ 1 + g n - 2 * a n)
    (hy : ∀ n, |y n - l n| ≤ 1 + G - 2 * b n)
    (he : 1 + G - 2 * B < ε / 2) :
    ∀ᶠ n in atTop, |x n - y n| < ε := by
  have hmid : Tendsto (fun n => |j n - l n|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hj.sub hl).abs
  have hbound : Tendsto (fun n => (1 + g n - 2 * a n) + |j n - l n| + (1 + G - 2 * b n))
      atTop (𝓝 ((1 + G - 2 * B) + (1 + G - 2 * B))) := by
    simpa only [add_zero] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).add hg).sub
        (tendsto_const_nhds.mul ha)).add hmid).add
        ((tendsto_const_nhds (x := 1 + G)).sub (tendsto_const_nhds.mul hb))
  filter_upwards [hbound.eventually_lt_const (by linarith)] with n hn
  have htri₁ : |x n - l n| ≤ |x n - j n| + |j n - l n| := abs_sub_le _ _ _
  have htri₂ : |x n - y n| ≤ |x n - l n| + |l n - y n| := abs_sub_le _ _ _
  rw [abs_sub_comm (l n) (y n)] at htri₂
  linarith [hx n, hy n]

/-- On a compact parameter space, convergence along all convergent admissible
parameter sequences gives a uniform bound over the admissible sets. -/
theorem varSup_projection_uniform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [FirstCountableTopology X] (A : ℕ → X → Prop) (d : ℕ → X → ℝ)
    (h : ∀ (N : ℕ → ℕ) (x : ℕ → X) (y : X), Tendsto N atTop atTop →
      (∀ n, A (N n) (x n)) → Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => d (N n) (x n)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, A n x → |d n x| < ε := by
  intro ε hε
  by_contra hnot
  have hbad : ∃ᶠ n in atTop, ∃ x, A n x ∧ ε ≤ |d n x| := by
    simpa only [Filter.Frequently, not_exists, not_and, not_le] using hnot
  obtain ⟨N, hN, hNb⟩ := exists_seq_forall_of_frequently hbad
  choose x hAx hdx using hNb
  obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq x
  have hlim := h (N ∘ φ) (x ∘ φ) y (hN.comp hφ.tendsto_atTop) (fun n => hAx (φ n)) hy
  obtain ⟨n, hn⟩ := (hlim.abs.eventually_lt_const (by simpa only [abs_zero] using hε)).exists
  exact (not_lt_of_ge (hdx (φ n))) hn

end RieszChaos.ProofsB
