module
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.Selection
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Blocks.Growing.Packing

/-! (LW2-15) Inputs from the geometry for `block_work_comparison` (plan `BlockTestSplit.lean`, Part LW):
packages `regular_block_geometry` (far row, occupation) and `regular_crossing` (crossing impulse and work)
for a block satisfying `LWCtx`, with the ball-count transfer `j ∉ B u ⇒ j ∉ omitted` (`omitted_subset_active`).
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

/-- `RegularOccupation` is monotone in its constant (`logScale N ≥ 0` for `N ≥ 2`). -/
theorem lw_cons_occ_mono {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (t C C' : ℝ)
    (hN : 2 ≤ N) (hC : C ≤ C') (h : RegularOccupation b es t C) : RegularOccupation b es t C' := by
  unfold RegularOccupation at h ⊢
  have hL0 : 0 ≤ logScale N := by
    unfold logScale
    apply Real.log_nonneg
    have : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hL : 0 ≤ (logScale N)^4 := by positivity
  intro u hu x
  exact (h u hu x).trans (mul_le_mul_of_nonneg_right hC hL)

/-- (LW2-15) The inputs from the geometry (consumers): for `N ≥ N₀`, under `LWCtx`, the far row is bounded by `Cfarrow`
(`regular_block_geometry`, all `u ∈ [0,len]`), and the regular cross-group impulse and work of `regular_crossing`
(with `Cocc = Cfarrow + Cfar`, the occupation, ball and far-row hypotheses being derived here). -/
theorem lw_consumers (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hCfar : 0 < Cfar) (hC₀ : 0 < C₀) (hCs : 0 < Cstar) :
    ∃ Cfarrow Ccr Cimp : ℝ, ∃ K N₀ : ℕ, 0 < Cfarrow ∧ 0 < Ccr ∧ 0 < Cimp ∧ ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)),
      LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es →
      (∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide tuning N ≤ pairDist (blockPath b u) i j),
        physicalPairForce δ σ (blockPath b u) i j ≤ Cfarrow) ∧
      (∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
        regularCrossImpulse b es a v i ≤ Cimp*logScale N^K*(scatterS δ N)^2*((bumpW δ N)⁻¹+(v-a)/groupRadius N) ∧
        regularCrossWork b es a v i ≤ Ccr*logScale N^K*(scatterS δ N)^2*(1+(v-a)/groupRadius N)) := by
  obtain ⟨Cg, hCg, hgeo⟩ := regular_block_geometry δ σ Cfar tuning ht hδ hδ' hσ hσ' hCfar
  obtain ⟨Cc, hCc, K, hcr⟩ := regular_crossing δ σ T pad Cdata cdata (Cg + Cfar) tuning ht hδ hδ' hσ hσ'
    (by linarith)
  obtain ⟨N₁, hN₁⟩ := hgeo C₀ Cstar hC₀ hCs
  obtain ⟨N₂, hN₂⟩ := hcr C₀ Cstar hC₀ hCs
  refine ⟨Cg, Cc, Cc, K, N₁ + N₂, hCg, hCc, hCc, fun N hN hN2 f β b es h => ?_⟩
  obtain ⟨hbδ, hbσ, hbf, hbt, hbC₀, hbCs, -⟩ := h.fields
  have hlen : b.len ≤ blockH N := h.time.2.2.2
  have hL0 : 0 ≤ logScale N := by
    unfold logScale
    apply Real.log_nonneg
    have : (2:ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hL3 : 0 ≤ (logScale N)^3 := by positivity
  -- ball counts on `[0, len]`
  have hballsG : ∀ u ∈ Icc 0 b.len, ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
      ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3 :=
    fun u hu x => h.balls u ⟨hu.1, hu.2.trans hlen⟩ x
  have hgeoN := hN₁ N (by omega) hN2 b hbδ hbσ hbC₀ hbCs hbt h.good h.time.2.2.1 hlen hballsG es h.trace
  have hgeoL := hgeoN b.len ⟨h.time.2.2.1, le_rfl⟩ (h.cap b.len ⟨h.time.2.2.1, le_rfl⟩)
  -- far row (from `regular_block_geometry`, constant `Cg`)
  have hfarG : ∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
      stepSide tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cg := by
    intro u hu i
    have := hgeoL.2.2 u hu i
    rw [hbt] at this
    exact this
  have hCfarle : Cfar ≤ Cg + Cfar := by linarith
  have hfar : ∀ u ∈ Icc 0 b.len, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
      stepSide tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cg + Cfar :=
    fun u hu i => (hfarG u hu i).trans (by linarith)
  -- occupation and ball counts for `regular_crossing`
  have hocc : RegularOccupation b es b.len (Cg + Cfar) :=
    lw_cons_occ_mono b es b.len Cg (Cg + Cfar) hN2 (by linarith) hgeoL.1
  have hballsC : ∀ u ∈ Icc 0 b.len, ∀ x : Pos,
      ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ (Cg + Cfar)*(logScale N)^3 := by
    intro u hu x
    have hc : (Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card ≤
        (Finset.univ.filter (fun i => i ∉ b.omitted ∧
          ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card := by
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun ho => hj.1 ((omitted_subset_active b es u).2 ((omitted_subset_active b es u).1 ho)), hj.2⟩
    have hc' : ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
        ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card : ℝ) ≤
        ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
          ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card : ℝ) := by
      exact_mod_cast hc
    exact hc'.trans ((hballsG u hu x).trans (mul_le_mul_of_nonneg_right hCfarle hL3))
  -- the crossing bounds of `regular_crossing`
  have hbfD : RepulsiveData T pad Cdata cdata b.f := by
    rw [hbf]; exact h.data
  have hcrN := hN₂ N (by omega) hN2 b hbδ hbσ hbC₀ hbCs hbt hbfD h.good h.time.1 h.time.2.1
    h.time.2.2.1 hlen es h.trace b.len ⟨h.time.2.2.1, le_rfl⟩ hocc (h.cap b.len ⟨h.time.2.2.1, le_rfl⟩)
    hballsC (by
      intro u hu i
      exact hfar u hu i)
  exact ⟨hfarG, hcrN.1⟩
