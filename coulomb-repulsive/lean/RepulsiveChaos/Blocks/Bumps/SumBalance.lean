module
public import RepulsiveChaos.Blocks.Bumps.SumTrigger
public import RepulsiveChaos.Blocks.Endgame.EntryImpulse

/-! # Part BE, balance: the per-pair identity (BS7) of the encounter bumps along a block. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- An integral of a function gated by a measurable predicate is the integral over the set where the predicate holds. -/
theorem ite_integral_inter (D : ℝ → ℝ) (s : Set ℝ) (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {u | P u}) :
    ∫ u in s, (if P u then D u else 0) = ∫ u in s ∩ {u | P u}, D u := by
  have h : (fun u => if P u then D u else 0) = {u | P u}.indicator D := by
    funext u
    simp [Set.indicator_apply]
  rw [h, setIntegral_indicator hP]

/-- (BS7) Pair balance: for `t ∈ [0,len]`, `i ∈ B t`, `(e,j) ∈ encList es` (with `N ≥ N₀`):
the value of the trigger-and-removal terms of the pair `(i, e)` equals the integral of the pair derivative over `[0,t]`
gated by `a_i ≤ u < e.time`. Route: `t < e.time` (FTC from `a_i` with `bumpAt = 0` at `a_i` by BS5), `e.time ≤ t`, `a_i < e.time`
(FTC from `a_i` to `e.time`), and `e.time ≤ a_i` (both sides zero). -/
theorem pair_balance (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1)
    (hC₀ : 0 < C₀) (ψ : Pos → ℝ) (hψ : EntryBump ψ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N → ∀ b : PhysicalBlock N, b.δ = δ → b.σ = σ → b.C₀ = C₀ →
      b.initial ∈ goodInitial b.δ b.σ → 0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len, ∀ i ∈ blockActive b es t, ∀ p ∈ encList es,
        (if t < p.1.time then bumpAt ψ b p.2 t (blockPath b t i) else 0) +
          (if p.1.time ≤ t ∧ enterMoment b es i < p.1.time then
            bumpAt ψ b p.2 p.1.time (blockPath b p.1.time i) else 0) =
        ∫ u in Icc 0 t, (if enterMoment b es i ≤ u ∧ u < p.1.time then bumpDeriv ψ b p.2 i u else 0) := by
  obtain ⟨N₁, h5⟩ := bump_zero_at_entry δ C₀ hδ hδ' hC₀ ψ hψ
  refine ⟨N₁, fun N hN hN1 b hδb hσb hC0b hg hlen0 hlen es hes t ht i hi p hp => ?_⟩
  obtain ⟨e, j⟩ := p
  obtain ⟨he, i', hc'⟩ := mem_encList.1 hp
  dsimp only at he hc' ⊢
  have hσb_pos : 0 < b.σ := hσb ▸ hσ
  have hσb_lt : b.σ < 1 := hσb ▸ hσ'
  have hA := mem_blockActive_iff_enterMoment' b es hes hlen0 i
  set a := enterMoment b es i with ha_def
  have hat : a ≤ t := ((hA.2 t ht).1 hi).2
  have hi_len : i ∈ blockActive b es b.len := ((hA.2 t ht).1 hi).1
  have hi_a : i ∈ blockActive b es a := (hA.2 a hA.1).2 ⟨hi_len, le_rfl⟩
  -- BS5: the bump of `(e,j)` vanishes at `a` whenever `a < e.time`
  have hzero : a < e.time → bumpAt ψ b j a (blockPath b a i) = 0 := by
    intro hlt
    have hnot : i ∉ e.labels := fun hmem => ec2_not_active b es hes e he a hlt i hmem hi_a
    have := h5 N hN b hδb hC0b hg hlen0 hlen es hes e he i' j hc' i hi_len hnot hlt
    exact this
  have hD := hA.1
  have hIcc_a : 0 ≤ a := hA.1.1
  by_cases hTt : t < e.time
  · -- case `t < e.time`
    have hset : Icc 0 t ∩ {u | a ≤ u ∧ u < e.time} = Icc a t := by
      ext u
      simp only [mem_inter_iff, mem_Icc, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨-, hut⟩, hau, -⟩
        exact ⟨hau, hut⟩
      · rintro ⟨hau, hut⟩
        exact ⟨⟨le_trans hIcc_a hau, hut⟩, hau, lt_of_le_of_lt hut hTt⟩
    have hmeas : MeasurableSet {u : ℝ | a ≤ u ∧ u < e.time} :=
      (measurableSet_le measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const)
    rw [ite_eq_left hTt, ite_eq_right (fun h => absurd h.1 (not_le.2 hTt)), add_zero,
      ite_integral_inter (bumpDeriv ψ b j i) (Icc 0 t) (fun u => a ≤ u ∧ u < e.time) hmeas, hset]
    have hF := bumpAt_pair_ftc ψ hψ b hg hσb_pos hσb_lt hN1 j i a t hat
    rw [← hF, hzero (lt_of_le_of_lt hat hTt), sub_zero]
  · by_cases haT : a < e.time
    · -- case `e.time ≤ t`, `a < e.time`
      have hTle : e.time ≤ t := not_lt.1 hTt
      have hset : Icc 0 t ∩ {u | a ≤ u ∧ u < e.time} = Ico a e.time := by
        ext u
        simp only [mem_inter_iff, mem_Icc, mem_Ico, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨-, -⟩, hau, hut⟩
          exact ⟨hau, hut⟩
        · rintro ⟨hau, hut⟩
          exact ⟨⟨le_trans hIcc_a hau, le_trans hut.le hTle⟩, hau, hut⟩
      have hmeas : MeasurableSet {u : ℝ | a ≤ u ∧ u < e.time} :=
        (measurableSet_le measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const)
      rw [ite_eq_right hTt, ite_eq_left ⟨hTle, haT⟩, zero_add,
        ite_integral_inter (bumpDeriv ψ b j i) (Icc 0 t) (fun u => a ≤ u ∧ u < e.time) hmeas, hset,
        ← integral_Icc_eq_integral_Ico]
      have hF := bumpAt_pair_ftc ψ hψ b hg hσb_pos hσb_lt hN1 j i a e.time haT.le
      rw [← hF, hzero haT, sub_zero]
    · -- `e.time ≤ a`: both sides vanish
      have hz : ∀ u, ¬ (a ≤ u ∧ u < e.time) := fun u h => haT (lt_of_le_of_lt h.1 h.2)
      rw [ite_eq_right hTt, ite_eq_right (fun h => haT h.2), zero_add]
      simp [hz]

end RepulsiveChaos.BlockTestSplit
