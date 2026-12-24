module
public import RepulsiveChaos.Blocks.Comparison.Decomposition
public import RepulsiveChaos.Blocks.Comparison.WorkDef
public import RepulsiveChaos.Blocks.Comparison.Steps
public import RepulsiveChaos.Blocks.PairBins

/-! (LW2-3) Block form of both sums over a chain of steps (plan `BlockTestSplit.lean`, Part LW).
Uses `largeStepWork_eq` (LW2-1), `steps_facts` (LW2-4), `lw_chain_facts` (Chain) and the
signed-slice decomposition file. Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- Translation of a step integral to block time `u = t - t₀`. -/
theorem lw_translate (g : ℝ → ℝ) (t₀ a a₂ : ℝ) (h : a ≤ a₂) :
    ∫ t in Icc a a₂, g t = ∫ u in Icc (a - t₀) (a₂ - t₀), g (t₀ + u) := by
  have h' : a - t₀ ≤ a₂ - t₀ := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h',
    intervalIntegral.integral_comp_add_left]
  have e1 : t₀ + (a - t₀) = a := by ring
  have e2 : t₀ + (a₂ - t₀) = a₂ := by ring
  rw [e1, e2]

/-- Difference of primitives on `[p,q] ⊆ [0,L]`. -/
theorem lw_icc_sub (g : ℝ → ℝ) (L p q : ℝ) (hg : IntegrableOn g (Icc 0 L)) (hp : 0 ≤ p)
    (hpq : p ≤ q) (hq : q ≤ L) :
    ∫ u in Icc p q, g u = (∫ u in (0:ℝ)..q, g u) - ∫ u in (0:ℝ)..p, g u := by
  have hi : ∀ r, 0 ≤ r → r ≤ L → IntervalIntegrable g volume 0 r := by
    intro r hr0 hrL
    apply IntegrableOn.intervalIntegrable
    exact hg.mono_set (Set.uIcc_subset_Icc ⟨le_rfl, hr0.trans hrL⟩ ⟨hr0, hrL⟩)
  have hq0 : 0 ≤ q := hp.trans hpq
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpq]
  exact (intervalIntegral.integral_interval_sub_left (hi q hq0 hq) (hi p hp (hpq.trans hq))).symm

/-- Continuity of the (signed) pair integrand `lwQc` on a window inside the block. -/
theorem lw_qc_contOn {T pad C c : ℝ} (b : PhysicalBlock N) (hf : RepulsiveData T pad C c b.f)
    (hN1 : 1 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ0 : 0 < b.σ) (hσ1 : b.σ < 1) (i j : Fin N)
    (a v : ℝ) (hsub : Icc a v ⊆ Icc 0 b.len) (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad) :
    ContinuousOn (fun u : ℝ => lwQc b u i j) (Icc a v) := by
  unfold lwQc lwSc lwDx
  have hcont : Continuous (blockPath b) := (blockPath_regular b hg).1
  have hε : 0 < coreRadius b.δ N := by unfold coreRadius; positivity
  have hcf : Continuous (coreForce (coreRadius b.δ N) b.σ) := (coreForce_bound hε hσ0 hσ1).1
  have hpi : ∀ k : Fin N, Continuous (fun u => blockPath b u k) := fun k => (continuous_apply k).comp hcont
  have hpos : ∀ k : Fin N, Continuous (fun u => (blockPath b u k).1) := fun k => continuous_fst.comp (hpi k)
  have hdiff : Continuous (fun u : ℝ => (blockPath b u i).1 - (blockPath b u j).1) := (hpos i).sub (hpos j)
  have hF : ContinuousOn (fun u : ℝ => coreForce (coreRadius b.δ N) b.σ
      ((blockPath b u i).1 - (blockPath b u j).1)) (Icc a v) := (hcf.comp hdiff).continuousOn
  have hSc : ∀ k : Fin N, ContinuousOn (fun u : ℝ => score b.f (b.t₀ + u) (blockPath b u k)) (Icc a v) := by
    intro k
    have hmap : Continuous (fun u : ℝ => (b.t₀ + u, blockPath b u k)) :=
      (continuous_const.add continuous_id).prodMk (hpi k)
    have hmaps : MapsTo (fun u : ℝ => (b.t₀ + u, blockPath b u k)) (Icc a v)
        (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
      fun u hu => ⟨ht u (hsub hu), mem_univ _⟩
    exact ContinuousOn.comp (g := fun p : ℝ × Phase => score b.f p.1 p.2)
      (f := fun u : ℝ => (b.t₀ + u, blockPath b u k)) (tp_score_continuousOn hf) hmap.continuousOn hmaps
  exact ContinuousOn.inner ((hSc i).sub (hSc j)) hF

/-- The signed slice is integrable on `[0, len]`. -/
theorem lw_signed_integrableOn {T pad C c : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hf : RepulsiveData T pad C c b.f) (hN1 : 1 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ) (hσ0 : 0 < b.σ)
    (hσ1 : b.σ < 1) (ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad) :
    IntegrableOn (signedSlice b es) (Icc 0 b.len) := by
  have hpair : ∀ i j : Fin N, IntegrableOn (fun u : ℝ => if i ∈ blockActive b es u ∧
      j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0) (Icc 0 b.len) := by
    intro i j
    have hK : IntegrableOn (fun u : ℝ => lwQc b u i j) (Icc 0 b.len) :=
      ContinuousOn.integrableOn_compact isCompact_Icc
        (lw_qc_contOn b hf hN1 hg hσ0 hσ1 i j 0 b.len subset_rfl ht)
    have hset : MeasurableSet {u : ℝ | i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j} := by
      have e : {u : ℝ | i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j} =
          ({u : ℝ | i ∈ blockActive b es u} ∩ {u : ℝ | j ∈ blockActive b es u}) ∩ {_u : ℝ | i < j} := by
        ext u; simp [and_assoc]
      rw [e]
      exact ((measurableSet_mem_blockActive b es i).inter
        (measurableSet_mem_blockActive b es j)).inter (MeasurableSet.const _)
    have e2 : (fun u : ℝ => if i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0)
        = {u : ℝ | i ∈ blockActive b es u ∧ j ∈ blockActive b es u ∧ i < j}.indicator (fun u => lwQc b u i j) := by
      funext u
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [e2]
    exact hK.indicator hset
  have hsum : IntegrableOn (fun u : ℝ => ∑ i, ∑ j, (if i ∈ blockActive b es u ∧
      j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0)) (Icc 0 b.len) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hpair i j))
  have e3 : signedSlice b es = fun u => charge N * ∑ i, ∑ j, (if i ∈ blockActive b es u ∧
      j ∈ blockActive b es u ∧ i < j then lwQc b u i j else 0) := funext (signedSlice_eq b es)
  rw [e3]
  exact Integrable.const_mul hsum (charge N)

/-- (LW2-3) Block form of both sums over a chain of steps (`β` consecutive, from `t₀` to `t₀+len`): `∑_{ab∈β} largeStepWork … = ∑_{ab∈β} ∫_{Icc (ab.1-t₀) (ab.2-t₀)} largeSlice χ b ab (t₀+u) du` (translation of the integration variable,
`integral_comp_add_left`-type lemma for `Icc`) and `blockSigned b es b.len (score) = ∑_{ab∈β} ∫_{Icc (ab.1-t₀) (ab.2-t₀)} signedSlice b es u du` (the intervals cover `[0,len]` and overlap only at endpoints: `intervalIntegral.sum_integral_adjacent_intervals`
for the chain, `Icc` vs `Ioc` a.e. equal).  Integrability of both slices: bounded by `N² q core⁻² C` and measurable (`physicalPairForce_measurable`, `blockActive_indicator_measurable`, continuity of `score` in `(t,z)` from `RepulsiveData`).  [~70 lines] -/
theorem work_block_form (χ : ℝ → ℝ) (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1) :
    (β.map (fun ab => largeStepWork χ (⟨δ,σ,tuning,f,φ,b.initial,ab.1,ab.2⟩ : PhysicalStep N))).sum =
        (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), largeSlice χ b ab (b.t₀+u))).sum ∧
      blockSigned b es b.len (fun u => score f (b.t₀+u)) =
        (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), signedSlice b es u)).sum := by
  obtain ⟨hδ, hσb, hfb, htun, -, -, -⟩ := h.fields
  subst hδ hσb hfb htun
  have hfacts := steps_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have hsub : ∀ ab ∈ β, ab.1 ≤ ab.2 := fun ab hab => (hfacts.1 ab hab).1
  have hlen0 : 0 ≤ b.len := h.time.2.2.1
  have ht : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad := by
    intro u hu
    have hpad := h.data.pad_pos
    simp only [paddedWindow, Set.mem_Ioo]
    constructor
    · linarith [h.time.1.1, hu.1]
    · linarith [h.time.2.1, hu.2]
  -- first equation: translate each step
  have part1 : (β.map (fun ab => largeStepWork χ (⟨b.δ,b.σ,b.tuning,b.f,φ,b.initial,ab.1,ab.2⟩ : PhysicalStep N))).sum =
      (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), largeSlice χ b ab (b.t₀+u))).sum := by
    congr 1
    apply List.map_congr_left
    intro ab hab
    rw [largeStepWork_eq, lw_translate (fun t => largeSlice χ b (ab.1, ab.2) t) b.t₀ ab.1 ab.2 (hsub ab hab)]
  -- second equation: telescoping over the chain
  have hint : IntegrableOn (signedSlice b es) (Icc 0 b.len) :=
    lw_signed_integrableOn b es h.data (by have := h.n2; omega) h.good hσ hσ' ht
  have hstep : ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), signedSlice b es u =
      (∫ u in (0:ℝ)..(ab.2-b.t₀), signedSlice b es u) - ∫ u in (0:ℝ)..(ab.1-b.t₀), signedSlice b es u := by
    intro ab hab
    obtain ⟨h1, -, h3, h4⟩ := hfacts.1 ab hab
    exact lw_icc_sub (signedSlice b es) b.len _ _ hint h3 (by linarith) h4
  have hchain := (lw_chain_facts β h.steps.1 h.steps.2.1 hsub).2
    (fun x => ∫ u in (0:ℝ)..(x - b.t₀), signedSlice b es u)
  rw [h.steps.2.2.2.1, h.steps.2.2.1] at hchain
  have part2 : blockSigned b es b.len (fun u => score b.f (b.t₀+u)) =
      (β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), signedSlice b es u)).sum := by
    have hmap : β.map (fun ab => ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), signedSlice b es u) =
        β.map (fun ab => (∫ u in (0:ℝ)..(ab.2-b.t₀), signedSlice b es u) -
          ∫ u in (0:ℝ)..(ab.1-b.t₀), signedSlice b es u) :=
      List.map_congr_left (fun ab hab => hstep ab hab)
    rw [hmap, hchain]
    show (∫ u in Icc 0 b.len, signedSlice b es u) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlen0]
    simp only [add_sub_cancel_left, sub_self, intervalIntegral.integral_same, sub_zero]
  exact ⟨part1, part2⟩

end RepulsiveChaos.BlockTestSplit
