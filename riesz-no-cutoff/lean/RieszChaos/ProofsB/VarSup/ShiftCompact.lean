module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

namespace RieszChaos.ProofsB

open Asymptotics Filter Set
open scoped Topology

/-- Extract simultaneous limits of the endpoints and a positive limit of the
sample fraction when the sample size fails to be little-o of the population. -/
theorem varSup_shift_compact {T δ : ℝ} (s t : ℕ → ℝ)
    (hs : ∀ n, s n ∈ Icc 0 T) (ht : ∀ n, t n ∈ Icc 0 T)
    (hgap : ∀ n, δ ≤ t n - s n) (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (hbad : ¬ (fun n => (k n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ))) :
    ∃ (φ : ℕ → ℕ) (a b c : ℝ), StrictMono φ ∧ (∀ n, 1 ≤ k (φ n)) ∧
      a ∈ Icc 0 T ∧ b ∈ Icc 0 T ∧ δ ≤ b - a ∧ 0 < c ∧
      Tendsto (fun n => s (φ n)) atTop (𝓝 a) ∧
      Tendsto (fun n => t (φ n)) atTop (𝓝 b) ∧
      Tendsto (fun n => (k (φ n) : ℝ) / (φ n : ℝ)) atTop (𝓝 c) := by
  have hfreq : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop, ε * (n : ℝ) < (k n : ℝ) := by
    by_contra hnone
    apply hbad
    refine isLittleO_iff.mpr fun ε hε => ?_
    have hn : ¬ ∃ᶠ n : ℕ in atTop, ε * (n : ℝ) < (k n : ℝ) :=
      fun he => hnone ⟨ε, hε, he⟩
    filter_upwards [not_frequently.mp hn] with n hn
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k n)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using le_of_not_gt hn
  obtain ⟨ε, hε, he⟩ := hfreq
  let q (n : ℕ) : ℝ := (k n : ℝ) / (n : ℝ)
  let rect : Set (ℝ × ℝ × ℝ) :=
    Icc (0 : ℝ) T ×ˢ (Icc (0 : ℝ) T ×ˢ Icc ε 1)
  have hrect : IsCompact rect := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let p (n : ℕ) : ℝ × ℝ × ℝ := (s n, t n, q n)
  have hp : ∃ᶠ n : ℕ in atTop, p n ∈ rect := by
    refine (he.and_eventually (eventually_ge_atTop (1 : ℕ))).mono ?_
    intro n ⟨hl, hn⟩
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨hs n, ht n, ?_, ?_⟩
    · exact (le_div_iff₀ hn').mpr hl.le
    · exact (div_le_one hn').mpr (by exact_mod_cast hk n)
  obtain ⟨⟨a, b, c⟩, hpLim, ψ, hψ, hLim⟩ := hrect.isSeqCompact.subseq_of_frequently_in hp
  have ha : a ∈ Icc 0 T := hpLim.1
  have hb : b ∈ Icc 0 T := hpLim.2.1
  have hc : 0 < c := hε.trans_le hpLim.2.2.1
  change Tendsto (fun n => (s (ψ n), t (ψ n), q (ψ n))) atTop (𝓝 (a, b, c)) at hLim
  have hLa : Tendsto (fun n => s (ψ n)) atTop (𝓝 a) := hLim.fst_nhds
  have hLb : Tendsto (fun n => t (ψ n)) atTop (𝓝 b) := hLim.snd_nhds.fst_nhds
  have hLc : Tendsto (fun n => q (ψ n)) atTop (𝓝 c) := hLim.snd_nhds.snd_nhds
  have hg : δ ≤ b - a := ge_of_tendsto' (hLb.sub hLa) fun n => hgap (ψ n)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hLc.eventually_const_lt hc)
  let shift (n : ℕ) := n + N
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h N
  refine ⟨ψ ∘ shift, a, b, c, hψ.comp hshift, ?_, ha, hb, hg, hc,
    hLa.comp hshift.tendsto_atTop, hLb.comp hshift.tendsto_atTop, hLc.comp hshift.tendsto_atTop⟩
  intro n
  have hpos : 0 < q (ψ (shift n)) := hN _ (by dsimp [shift]; omega)
  by_contra! hz
  have hz' : k (ψ (shift n)) = 0 := by simpa only [Function.comp_apply] using Nat.lt_one_iff.mp hz
  simp [q, hz'] at hpos

end RieszChaos.ProofsB
