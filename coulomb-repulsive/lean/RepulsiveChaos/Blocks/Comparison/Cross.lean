module
public import RepulsiveChaos.Blocks.Comparison.Steps
public import RepulsiveChaos.Blocks.Comparison.Defs
public import RepulsiveChaos.Blocks.ImpulseDefs
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.Score
public import RepulsiveChaos.Likelihood.TransportProof
public import RepulsiveChaos.Infra.Flow

/-! (LW2-11) Cross-group pairs (plan `BlockTestSplit.lean`, Part LW): on a step, `∫ crossSlice` is the sum over `i ∈ 𝓛`
of the integrals of the `regularCrossWork` integrands, each bounded by the input `hcross`; `|𝓛| ≤ Csize L`.
Integrability: the score is measurable and bounded (cut to the padded window, `tp_score_continuousOn`).
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical

variable {N : ℕ}

/-- The score cut to the padded window (zero outside it); it is measurable and agrees with `score` on the window. -/
noncomputable def lwCutScore (T pad : ℝ) (f : ℝ → Phase → ℝ) (p : ℝ × Phase) : Pos :=
  (paddedWindow T pad ×ˢ (univ : Set Phase)).piecewise (fun q => score f q.1 q.2) (fun _ => 0) p

/-- The absolute pair work with the cut score (equal to `pairAbs` on the window). -/
noncomputable def lwCutPair (T pad : ℝ) (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : ℝ :=
  |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
    (lwCutScore T pad b.f (b.t₀+u, blockPath b u i) - lwCutScore T pad b.f (b.t₀+u, blockPath b u j))|

/-- The integrand of `regularCrossWork` (with the cut score) for the label `i`. -/
noncomputable def lwCutSummand (T pad : ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (i : Fin N) (u : ℝ) : ℝ :=
  if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
      pairDist (blockPath b u) i j ≤ groupRadius N), lwCutPair T pad b u i j

/-- The integrand of `regularCrossWork` for the label `i`, as a function of block time. -/
noncomputable def lwCrossSummand (b : PhysicalBlock N) (es : List (GroupEntry N)) (i : Fin N) (u : ℝ) : ℝ :=
  if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
      pairDist (blockPath b u) i j ≤ groupRadius N), pairAbs b u i j

theorem lwCut_measurable {T pad Cdata cdata : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad Cdata cdata f) :
    Measurable (lwCutScore T pad f) := by
  unfold lwCutScore
  refine ContinuousOn.measurable_piecewise (tp_score_continuousOn hf) continuousOn_const ?_
  exact measurableSet_Ioo.prod MeasurableSet.univ

theorem lwCut_eq_of_mem {T pad : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    lwCutScore T pad f (t, z) = score f t z := by
  unfold lwCutScore
  exact Set.piecewise_eq_of_mem _ _ _ ⟨ht, mem_univ z⟩

theorem lwCut_eq_zero {T pad : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (ht : t ∉ paddedWindow T pad) (z : Phase) :
    lwCutScore T pad f (t, z) = 0 := by
  unfold lwCutScore
  apply Set.piecewise_eq_of_notMem
  intro h
  exact ht h.1

theorem lwCut_diff_le {T pad C : ℝ} {f : ℝ → Phase → ℝ} (hC : 0 ≤ C)
    (hsd : ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase, ‖score f t z - score f t z'‖ ≤ C) (t : ℝ) (z z' : Phase) :
    ‖lwCutScore T pad f (t, z) - lwCutScore T pad f (t, z')‖ ≤ C := by
  by_cases ht : t ∈ paddedWindow T pad
  · rw [lwCut_eq_of_mem ht, lwCut_eq_of_mem ht]
    exact hsd t ht z z'
  · rw [lwCut_eq_zero ht, lwCut_eq_zero ht, sub_zero, norm_zero]
    exact hC

theorem lwCutPair_nonneg {T pad : ℝ} (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : 0 ≤ lwCutPair T pad b u i j :=
  abs_nonneg _

theorem lwCutPair_le {T pad C : ℝ} (b : PhysicalBlock N) (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    {f : ℝ → Phase → ℝ} (hC : 0 ≤ C)
    (hsd : ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase, ‖score f t z - score f t z'‖ ≤ C)
    (hf : f = b.f) (u : ℝ) (i j : Fin N) :
    lwCutPair T pad b u i j ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) * C := by
  have hε : 0 < coreRadius b.δ N := coreRadius_pos hN b.δ
  have hq : 0 ≤ charge N := by unfold charge; positivity
  unfold lwCutPair
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hq]
  have h1 : ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1)‖ ≤
      (coreRadius b.δ N)^(-2:ℝ) := (RepulsiveChaos.coreForce_bound hε hσ hσ').2 _
  have h2 := lwCut_diff_le (f := b.f) hC (by rw [← hf]; exact hsd) (b.t₀+u) (blockPath b u i) (blockPath b u j)
  calc charge N * ‖coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1)‖ *
        ‖lwCutScore T pad b.f (b.t₀+u, blockPath b u i) - lwCutScore T pad b.f (b.t₀+u, blockPath b u j)‖
      ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) *
        ‖lwCutScore T pad b.f (b.t₀+u, blockPath b u i) - lwCutScore T pad b.f (b.t₀+u, blockPath b u j)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hq) (norm_nonneg _)
    _ ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) * C :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

theorem blockPath_meas (b : PhysicalBlock N) (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (i : Fin N) :
    Measurable (fun u : ℝ => blockPath b u i) := by
  have hj := particleFlow_joint_measurable (N := N) hN (δ := b.δ) (σ := b.σ) hσ hσ'
  have hp : Measurable (fun u : ℝ => ((b.t₀ + u, b.initial) : ℝ × Config N)) :=
    (measurable_const.add measurable_id).prodMk measurable_const
  have hc : Measurable (fun u : ℝ => particleFlow b.δ b.σ (b.t₀ + u) b.initial) := hj.comp hp
  exact (measurable_pi_apply i).comp hc

theorem lwCutPair_meas {T pad Cdata cdata : ℝ} (b : PhysicalBlock N) (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1)
    (hf : RepulsiveData T pad Cdata cdata b.f) (i j : Fin N) :
    Measurable (fun u => lwCutPair T pad b u i j) := by
  have hε : 0 < coreRadius b.δ N := coreRadius_pos hN b.δ
  have hdiff : ∀ k : Fin N, Measurable (fun u : ℝ => lwCutScore T pad b.f (b.t₀+u, blockPath b u k)) :=
    fun k => (lwCut_measurable hf).comp ((measurable_const.add measurable_id).prodMk (blockPath_meas b hN hσ hσ' k))
  have hA : Measurable (fun u : ℝ => charge N • coreForce (coreRadius b.δ N) b.σ
      ((blockPath b u i).1-(blockPath b u j).1)) := by
    have hx : Measurable (fun u : ℝ => (blockPath b u i).1-(blockPath b u j).1) :=
      (blockPath_coord_measurable b hN hσ hσ' i).sub (blockPath_coord_measurable b hN hσ hσ' j)
    exact ((RepulsiveChaos.coreForce_bound hε hσ hσ').1.measurable.comp hx).const_smul (charge N)
  unfold lwCutPair
  exact continuous_abs.measurable.comp (hA.inner ((hdiff i).sub (hdiff j)))

theorem lwCutSummand_meas {T pad Cdata cdata : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 1 ≤ N)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hf : RepulsiveData T pad Cdata cdata b.f) (i : Fin N) :
    Measurable (lwCutSummand T pad b es i) := by
  unfold lwCutSummand
  refine Measurable.ite (measurableSet_mem_blockActive b es i) measurable_const ?_
  refine measurable_filter_sum (fun u j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
    pairDist (blockPath b u) i j ≤ groupRadius N) ?_ (fun j u => lwCutPair T pad b u i j)
    (fun j => lwCutPair_meas b hN hσ hσ' hf i j)
  intro j
  have e : {u : ℝ | j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
      pairDist (blockPath b u) i j ≤ groupRadius N} =
      ({u : ℝ | j ∈ blockActive b es u}ᶜ ∩ {_u : ℝ | ¬ sameLaunchGroup b.δ (blockInitial b) i j}) ∩
        {u : ℝ | pairDist (blockPath b u) i j ≤ groupRadius N} := by
    ext u
    simp [and_assoc]
  rw [e]
  exact ((measurableSet_mem_blockActive b es j).compl.inter (MeasurableSet.const _)).inter
    (measurableSet_le (measurable_pairDist b hN hσ hσ' i j) measurable_const)

theorem lwCutSummand_bounds {T pad C : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N)) (hN : 1 ≤ N)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hC : 0 ≤ C)
    (hsd : ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase, ‖score b.f t z - score b.f t z'‖ ≤ C) (u : ℝ) (i : Fin N) :
    0 ≤ lwCutSummand T pad b es i u ∧
      lwCutSummand T pad b es i u ≤ (N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ) * C) := by
  have hε : 0 < coreRadius b.δ N := coreRadius_pos hN b.δ
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hM : 0 ≤ charge N * (coreRadius b.δ N)^(-2:ℝ) * C := by positivity
  unfold lwCutSummand
  split_ifs
  · exact ⟨le_rfl, mul_nonneg (Nat.cast_nonneg N) hM⟩
  · exact ⟨Finset.sum_nonneg fun j _ => lwCutPair_nonneg b u i j,
      sum_le_N_mul _ _ _ (fun j => lwCutPair_le b hN hσ hσ' hC hsd rfl u i j) hM⟩

/-- Integrability of the `regularCrossWork` integrand of the label `i` on a window `[a,v]` of block time
whose absolute times lie in the padded window. -/
theorem lwCrossSummand_integrableOn {T pad Cdata cdata C : ℝ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (hN : 1 ≤ N) (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hf : RepulsiveData T pad Cdata cdata b.f) (hC : 0 ≤ C)
    (hsd : ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase, ‖score b.f t z - score b.f t z'‖ ≤ C)
    (a v : ℝ) (hwin : ∀ u ∈ Icc a v, b.t₀ + u ∈ paddedWindow T pad) (i : Fin N) :
    IntegrableOn (lwCrossSummand b es i) (Icc a v) := by
  have hmeas : Measurable (lwCutSummand T pad b es i) := lwCutSummand_meas b es hN hσ hσ' hf i
  have hbd : ∀ u, ‖lwCutSummand T pad b es i u‖ ≤ (N:ℝ) * (charge N * (coreRadius b.δ N)^(-2:ℝ) * C) := by
    intro u
    obtain ⟨h0, h1⟩ := lwCutSummand_bounds b es hN hσ hσ' hC hsd u i
    rw [Real.norm_of_nonneg h0]
    exact h1
  have hint : IntegrableOn (lwCutSummand T pad b es i) (Icc a v) :=
    Measure.integrableOn_of_bounded (measure_Icc_lt_top.ne) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hbd)
  refine hint.congr_fun ?_ measurableSet_Icc
  intro u hu
  have hw := hwin u hu
  unfold lwCutSummand lwCrossSummand
  split_ifs
  · rfl
  · apply Finset.sum_congr rfl
    intro j _
    simp only [lwCutPair, pairAbs, lwCut_eq_of_mem hw]

/-- (LW2-11) Cross-group pairs: `∫_{step} crossSlice ≤ |𝓛| · sup_i regularCrossWork b es (ab.1-t₀) (ab.2-t₀) i ≤ Csize p Ccr L^K s² (1 + ℓ/gR)`, from the input
`hcross: ∀ a v ∈ [0,len], a ≤ v, ∀ i, regularCrossWork b es a v i ≤ Ccr L^K s² (1 + (v-a)/gR)` (second clause of `regular_crossing`), `crossSlice` is the integrand of `regularCrossWork` summed over `i ∈ 𝓛`
(definition-chasing: `if i ∈ B then 0 else ∑_{j ∉ B, ¬same group, dist ≤ gR} |P_ij|`, `|P_ij| = pairAbs`), integrability of each term as in GB3-8, `|𝓛| ≤ Csize p`.  [~40 lines] -/
theorem cross_bound (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar Ccr : ℝ) (K : ℕ) (m₀ : ℕ) (tuning : StepTuning) (f : ℝ → Phase → ℝ)
    (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) (h : LWCtx δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es) (hσ : 0 < σ) (hσ' : σ < 1)
    (hcross : ∀ a v, a ∈ Icc 0 b.len → v ∈ Icc a b.len → ∀ i,
      regularCrossWork b es a v i ≤ Ccr*logScale N^K*(scatterS δ N)^2*(1+(v-a)/groupRadius N)) :
    ∀ ab ∈ β, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), crossSlice b es ab u ≤
      Csize*likelihoodScale δ N*(Ccr*logScale N^K*(scatterS δ N)^2*(1+(ab.2-ab.1)/groupRadius N)) := by
  intro ab hab
  obtain ⟨hsteps, -, -⟩ := steps_facts δ σ T pad Cdata cdata Csize Cfar C₀ Cstar m₀ tuning f β b es h
  obtain ⟨hle, -, ha0, hv1⟩ := hsteps ab hab
  obtain ⟨hbδ, hbσ, hbf, hbt, -, -, -⟩ := h.fields
  have hN2 : 2 ≤ N := h.n2
  have hN : 1 ≤ N := by omega
  have hfD : RepulsiveData T pad Cdata cdata b.f := by rw [hbf]; exact h.data
  have hσb : 0 < b.σ := by rw [hbσ]; exact hσ
  have hσb' : b.σ < 1 := by rw [hbσ]; exact hσ'
  obtain ⟨C, hC, hsd0⟩ := score_difference_bound T pad Cdata cdata
  have hsd : ∀ t ∈ paddedWindow T pad, ∀ z z' : Phase, ‖score b.f t z - score b.f t z'‖ ≤ C :=
    fun t ht z z' => (hsd0 b.f hfD t ht z z').trans (mul_le_of_le_one_right hC.le (min_le_left _ _))
  have hwin : ∀ u ∈ Icc (ab.1-b.t₀) (ab.2-b.t₀), b.t₀ + u ∈ paddedWindow T pad := by
    intro u hu
    have h0 : 0 ≤ u := le_trans ha0 hu.1
    have h1 : u ≤ b.len := le_trans hu.2 hv1
    have ht0 : 0 ≤ b.t₀ := h.time.1.1
    have hT : b.t₀ + b.len ≤ T := h.time.2.1
    unfold paddedWindow
    rw [Set.mem_Ioo]
    constructor <;> linarith [hfD.pad_pos]
  -- the integral of the sum over the large labels
  have hsum : ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), crossSlice b es ab u =
      ∑ i ∈ stepL b ab, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), lwCrossSummand b es i u :=
    integral_finsetSum _ (fun i _ => lwCrossSummand_integrableOn b es hN hσb hσb' hfD hC.le hsd
      (ab.1-b.t₀) (ab.2-b.t₀) hwin i)
  rw [hsum]
  have hreg : ∀ i ∈ stepL b ab, ∫ u in Icc (ab.1-b.t₀) (ab.2-b.t₀), lwCrossSummand b es i u =
      regularCrossWork b es (ab.1-b.t₀) (ab.2-b.t₀) i := fun i _ => rfl
  rw [Finset.sum_congr rfl hreg]
  have hdiff : (ab.2-b.t₀) - (ab.1-b.t₀) = ab.2 - ab.1 := by ring
  have hbound : ∀ i, regularCrossWork b es (ab.1-b.t₀) (ab.2-b.t₀) i ≤
      Ccr*logScale N^K*(scatterS δ N)^2*(1+(ab.2-ab.1)/groupRadius N) := by
    intro i
    have := hcross (ab.1-b.t₀) (ab.2-b.t₀) ⟨ha0, (sub_le_sub_right hle _).trans hv1⟩
      ⟨sub_le_sub_right hle _, hv1⟩ i
    rw [hdiff] at this
    exact this
  have hnonneg : ∀ i, 0 ≤ regularCrossWork b es (ab.1-b.t₀) (ab.2-b.t₀) i := by
    intro i
    unfold regularCrossWork
    apply setIntegral_nonneg measurableSet_Icc
    intro u _
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun j _ => abs_nonneg _
  have hX0 : 0 ≤ Ccr*logScale N^K*(scatterS δ N)^2*(1+(ab.2-ab.1)/groupRadius N) :=
    (hnonneg ⟨0, by omega⟩).trans (hbound ⟨0, by omega⟩)
  have hcardB : ((stepL b ab).card:ℝ) ≤ Csize*likelihoodScale δ N := by
    have := h.size ab hab
    unfold stepL
    rw [hbt, hbδ, hbσ]
    exact this
  calc ∑ i ∈ stepL b ab, regularCrossWork b es (ab.1-b.t₀) (ab.2-b.t₀) i
      ≤ ∑ i ∈ stepL b ab, Ccr*logScale N^K*(scatterS δ N)^2*(1+(ab.2-ab.1)/groupRadius N) :=
        Finset.sum_le_sum (fun i _ => hbound i)
    _ = ((stepL b ab).card:ℝ) * (Ccr*logScale N^K*(scatterS δ N)^2*(1+(ab.2-ab.1)/groupRadius N)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Csize*likelihoodScale δ N) * (Ccr*logScale N^K*(scatterS δ N)^2*(1+(ab.2-ab.1)/groupRadius N)) :=
        mul_le_mul_of_nonneg_right hcardB hX0

end RepulsiveChaos.BlockTestSplit
