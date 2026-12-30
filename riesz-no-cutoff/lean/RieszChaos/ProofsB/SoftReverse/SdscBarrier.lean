module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Order.Interval.Set.Basic

/-! # Deterministic barrier argument (prefix `sdsc_`, item (6), part c4)

If `Λ` is continuous on `[0,T]` with `Λ 0 = 0`, and `b ≤ L/2` on `[0,T]` while `|Λ t - b t| ≤ L/4` at every `t`
where `Λ ≤ L` on `[0,t]`, then `Λ < L` on `[0,T]`.  Here `0 < L` is needed (for `L = 0` the claim fails at `t = 0`). -/

@[expose] public section

open Set Filter Topology

namespace RieszChaos.ProofsB

/-- **Item (6), deterministic barrier.** -/
theorem sdsc_barrier {Λ b : ℝ → ℝ} {L T : ℝ} (hL : 0 < L) (hΛc : ContinuousOn Λ (Icc 0 T))
    (hΛ0 : Λ 0 = 0) (hb : ∀ t ∈ Icc 0 T, b t ≤ L / 2)
    (hbar : ∀ t ∈ Icc 0 T, (∀ u ∈ Icc 0 t, Λ u ≤ L) → |Λ t - b t| ≤ L / 4) :
    ∀ t ∈ Icc 0 T, Λ t < L := by
  intro t₀ ht₀
  by_contra hcon
  push Not at hcon
  -- the set of times in `[0,T]` where `Λ ≥ L` is closed, hence compact
  set A : Set ℝ := Icc 0 T ∩ Λ ⁻¹' Ici L with hAdef
  have hAc : IsClosed A := hΛc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAcpt : IsCompact A := isCompact_Icc.of_isClosed_subset hAc inter_subset_left
  have hAne : A.Nonempty := ⟨t₀, ht₀, hcon⟩
  set τ := sInf A with hτdef
  have hτA : τ ∈ A := hAcpt.sInf_mem hAne
  have hbdd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  have hτ0 : 0 ≤ τ := hτA.1.1
  have hτT : τ ≤ T := hτA.1.2
  have hΛτ : L ≤ Λ τ := hτA.2
  -- before `τ`, `Λ < L`
  have hbefore : ∀ u ∈ Ico 0 τ, Λ u < L := by
    intro u hu
    by_contra hh
    push Not at hh
    have huA : u ∈ A := ⟨⟨hu.1, hu.2.le.trans hτT⟩, hh⟩
    have := csInf_le hbdd huA
    exact absurd hu.2 (not_lt.mpr this)
  -- there `Λ ≤ 3L/4`
  have hle34 : ∀ u ∈ Ico 0 τ, Λ u ≤ 3 * L / 4 := by
    intro u hu
    have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.le.trans hτT⟩
    have hsub : ∀ v ∈ Icc 0 u, Λ v ≤ L := fun v hv =>
      (hbefore v ⟨hv.1, lt_of_le_of_lt hv.2 hu.2⟩).le
    have h1 := hbar u huT hsub
    have h2 := hb u huT
    have h3 : Λ u - b u ≤ L / 4 := (abs_le.mp h1).2
    linarith
  -- `τ = 0` is impossible, and for `τ > 0` the left limit gives `Λ τ ≤ 3L/4`
  rcases hτ0.eq_or_lt with h0 | hpos
  · rw [← h0, hΛ0] at hΛτ
    linarith
  · have hcl : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hpos.ne]
      exact ⟨hτ0, le_rfl⟩
    have hcw : ContinuousWithinAt Λ (Ico 0 τ) τ :=
      (hΛc.continuousWithinAt ⟨hτ0, hτT⟩).mono (fun v hv => ⟨hv.1, hv.2.le.trans hτT⟩)
    have hconst : ContinuousWithinAt (fun _ : ℝ => 3 * L / 4) (Ico 0 τ) τ := continuousWithinAt_const
    have := ContinuousWithinAt.closure_le hcl hcw hconst (fun u hu => hle34 u hu)
    linarith
