module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace RieszChaos.ProofsB

open Filter
open scoped Topology

/-- A vanishing error preserves the zero limit along subsequences on which
the error estimate applies. -/
theorem varSup_shift_error (p q E : ℕ → ℝ) (k : ℕ → ℕ)
    (hp : Tendsto p atTop (𝓝 0)) (hE : Tendsto E atTop (𝓝 0))
    (hb : ∀ n, 1 ≤ k n → |p n - q n| ≤ E n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hk : ∀ n, 1 ≤ k (φ n)) :
    Tendsto (fun n => q (φ n)) atTop (𝓝 0) := by
  have hpφ : Tendsto (fun n => p (φ n)) atTop (𝓝 0) := hp.comp hφ.tendsto_atTop
  have hEφ : Tendsto (fun n => E (φ n)) atTop (𝓝 0) := hE.comp hφ.tendsto_atTop
  have hlo : Tendsto (fun n => p (φ n) - E (φ n)) atTop (𝓝 0) := by
    simpa only [sub_zero] using hpφ.sub hEφ
  have hhi : Tendsto (fun n => p (φ n) + E (φ n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hpφ.add hEφ
  apply hlo.squeeze hhi
  · intro n
    exact sub_le_comm.mp (abs_le.mp (hb (φ n) (hk n))).2
  · intro n
    have hn := (abs_le.mp (hb (φ n) (hk n))).1
    have hupper : q (φ n) - p (φ n) ≤ E (φ n) := by
      simpa only [neg_sub, neg_neg] using neg_le_neg hn
    exact (sub_le_iff_le_add.mp hupper).trans_eq (add_comm _ _)

/-- A vanishing supremum of a family of error bounds controls any attained
error in that family. -/
theorem varSup_shift_error_sup {ι : ℕ → Type} (p q : ℕ → ℝ)
    (E : ∀ n, ι n → ℝ) (k : ℕ → ℕ) (hp : Tendsto p atTop (𝓝 0))
    (hE : Tendsto (fun n => sSup (Set.range (E n))) atTop (𝓝 0))
    (hbounded : ∀ n, BddAbove (Set.range (E n)))
    (hb : ∀ n, 1 ≤ k n → ∃ i : ι n, E n i = |p n - q n|) :
    ∀ φ : ℕ → ℕ, StrictMono φ → (∀ n, 1 ≤ k (φ n)) →
      Tendsto (fun n => q (φ n)) atTop (𝓝 0) := by
  apply varSup_shift_error p q (fun n => sSup (Set.range (E n))) k hp hE
  intro n hn
  obtain ⟨i, hi⟩ := hb n hn
  rw [← hi]
  exact le_csSup (hbounded n) (Set.mem_range_self i)

end RieszChaos.ProofsB
