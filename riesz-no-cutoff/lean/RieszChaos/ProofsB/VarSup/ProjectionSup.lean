module

public import RieszChaos.ProofsB.VarSup.ProjectionComparison
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set
open scoped Topology

/-- A block count no greater than its sample count gives a fraction in `[0, 1]`. -/
theorem varSup_fraction_mem {n k : ℕ} (hk : k ≤ n) :
    (k : ℝ) / (n : ℝ) ∈ Icc 0 1 := by
  refine ⟨by positivity, ?_⟩
  by_cases hn : n = 0
  · simp [hn]
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (by exact_mod_cast hk)

/-- If the error converges to zero along every sequence with convergent time
endpoints and block fractions, its supremum over the admissible choices
converges to zero. -/
theorem varSup_projection_sup {T : ℝ} {X : ℕ → Type*}
    (s t : (n : ℕ) → X n → ↥(Icc (0 : ℝ) T))
    (k : (n : ℕ) → X n → ℕ) (hk : ∀ n x, k n x ≤ n) (D : (n : ℕ) → X n → ℝ)
    (h : ∀ (N : ℕ → ℕ) (x : ∀ n, X (N n)) (u v : ↥(Icc (0 : ℝ) T)) (p : ℝ),
      Tendsto N atTop atTop →
      Tendsto (fun n => s (N n) (x n)) atTop (𝓝 u) →
      Tendsto (fun n => t (N n) (x n)) atTop (𝓝 v) →
      Tendsto (fun n => (k (N n) (x n) : ℝ) / (N n : ℝ)) atTop (𝓝 p) →
      Tendsto (fun n => D (N n) (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => sSup (range (D n))) atTop (𝓝 0) := by
  have huniform (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, |D n x| < ε := by
    by_contra hnot
    have hbad : ∃ᶠ n in atTop, ∃ x, ε ≤ |D n x| := by
      simpa only [Filter.Frequently, not_exists, not_le] using hnot
    obtain ⟨N, hN, hNb⟩ := exists_seq_forall_of_frequently hbad
    choose x hx using hNb
    let z (n : ℕ) : ↥(Icc (0 : ℝ) T) × ↥(Icc (0 : ℝ) T) × ↥(Icc (0 : ℝ) 1) :=
      (s (N n) (x n), t (N n) (x n), ⟨_, varSup_fraction_mem (hk (N n) (x n))⟩)
    obtain ⟨⟨u, v, p⟩, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq z
    have hp := continuous_subtypeVal.continuousAt.tendsto.comp hz.snd_nhds.snd_nhds
    have hlim := h (N ∘ φ) (fun n => x (φ n)) u v p (hN.comp hφ.tendsto_atTop)
      hz.fst_nhds hz.snd_nhds.fst_nhds hp
    obtain ⟨n, hn⟩ := (hlim.abs.eventually_lt_const (by simpa only [abs_zero] using hε)).exists
    exact (not_lt_of_ge (hx (φ n))) hn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [huniform (ε / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero]
  by_cases hne : (range (D n)).Nonempty
  · have hupper (q : ℝ) (hq : q ∈ range (D n)) : q ≤ ε / 2 := by
      obtain ⟨y, rfl⟩ := hq
      exact (le_abs_self _).trans (hn y).le
    have hsup : sSup (range (D n)) ≤ ε / 2 := csSup_le hne hupper
    have hbelow : -(ε / 2) ≤ sSup (range (D n)) := by
      obtain ⟨q, y, rfl⟩ := hne
      exact (le_of_lt (abs_lt.mp (hn y)).1).trans
        (le_csSup ⟨ε / 2, hupper⟩ (mem_range_self y))
    exact (abs_le.mpr ⟨hbelow, hsup⟩).trans_lt (by linarith)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, abs_zero]
    exact hε

end RieszChaos.ProofsB
