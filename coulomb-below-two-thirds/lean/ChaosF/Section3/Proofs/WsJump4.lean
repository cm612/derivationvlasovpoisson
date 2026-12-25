module

public import ChaosF.Section3.Proofs.WsJumpAC

/-! # Part F, `sel:signed`: one-sided limits at the jumps and the ramp averages (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {n : ℕ}

/-- The right limit of the kernel at a jump `τ` is the right piece at `τ`. -/
theorem ws_lim_right [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {τ : ℝ} (hτ : τ ∈ J) (j : Fin n) :
    Tendsto (M j) (𝓝[>] τ) (𝓝 (K τ (ws_gapR p.T J τ) j τ)) := by
  have hJ := hPK.jumps τ hτ
  obtain ⟨-, -, -, -, -, -, hRt, hRT, hRgt, hRd⟩ :=
    ws_gap_props hPK.jumps ⟨hJ.1.le, hJ.2.le⟩
  have hlt : τ < ws_gapR p.T J τ := hRgt hJ.2
  obtain ⟨hder, -, heq⟩ := hK τ (ws_gapR p.T J τ) hJ.1.le hlt hRT hRd j
  have hcont : ContinuousWithinAt (K τ (ws_gapR p.T J τ) j) (Icc τ (ws_gapR p.T J τ)) τ :=
    (hder τ ⟨le_rfl, hlt.le⟩).continuousWithinAt
  have h1 : Tendsto (K τ (ws_gapR p.T J τ) j) (𝓝[Ioo τ (ws_gapR p.T J τ)] τ)
      (𝓝 (K τ (ws_gapR p.T J τ) j τ)) := (hcont.mono Ioo_subset_Icc_self).tendsto
  rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
  exact h1.congr' (eventually_nhdsWithin_of_forall fun s hs => heq hs)

/-- The left limit of the kernel at a jump `τ` is the left piece at `τ`. -/
theorem ws_lim_left [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {τ : ℝ} (hτ : τ ∈ J) (j : Fin n) :
    Tendsto (M j) (𝓝[<] τ) (𝓝 (ws_Lft p.T J K j τ)) := by
  have hJ := hPK.jumps τ hτ
  obtain ⟨-, hL0, hLt, hLlt, hLd, -⟩ :=
    ws_gap_props hPK.jumps ⟨hJ.1.le, hJ.2.le⟩
  have hlt : ws_gapL p.T J τ < τ := hLlt hJ.1
  obtain ⟨hder, -, heq⟩ := hK (ws_gapL p.T J τ) τ hL0 hlt hJ.2.le hLd j
  have hcont : ContinuousWithinAt (K (ws_gapL p.T J τ) τ j) (Icc (ws_gapL p.T J τ) τ) τ :=
    (hder τ ⟨hLt, le_rfl⟩).continuousWithinAt
  have h1 : Tendsto (K (ws_gapL p.T J τ) τ j) (𝓝[Ioo (ws_gapL p.T J τ) τ] τ)
      (𝓝 (K (ws_gapL p.T J τ) τ j τ)) := (hcont.mono Ioo_subset_Icc_self).tendsto
  rw [← nhdsWithin_Ioo_eq_nhdsLT hlt]
  exact h1.congr' (eventually_nhdsWithin_of_forall fun s hs => heq hs)

/-- The norm of the jump of the kernel at a jump time is the norm of the difference of the two pieces. -/
theorem ws_jumpNorm_eq [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {τ : ℝ} (hτ : τ ∈ J) (j : Fin n) :
    ws_jumpNorm M j τ = ‖K τ (ws_gapR p.T J τ) j τ - ws_Lft p.T J K j τ‖ := by
  unfold ws_jumpNorm
  rw [(ws_lim_right hPK hK hτ j).limUnder_eq, (ws_lim_left hPK hK hτ j).limUnder_eq]

/-- The average of a function continuous at an interior point tends to its value. -/
theorem ws_avg_limit {f : ℝ → ℝ} {T τ : ℝ} (hf : ContinuousOn f (Icc 0 T)) (hτ : τ ∈ Ioo 0 T) :
    Tendsto (fun δ : ℝ => (∫ t in τ..τ + δ, f t) / δ) (𝓝[>] (0 : ℝ)) (𝓝 (f τ)) := by
  have hO : ContinuousOn f (Ioo 0 T) := hf.mono Ioo_subset_Icc_self
  have hca : ContinuousAt f τ := hO.continuousAt (Ioo_mem_nhds hτ.1 hτ.2)
  have hii : IntervalIntegrable f volume τ τ :=
    (hO.mono (by rw [Set.uIcc_self]; exact singleton_subset_iff.mpr hτ)).intervalIntegrable
  have hD : HasDerivAt (fun u => ∫ x in τ..u, f x) (f τ) τ :=
    intervalIntegral.integral_hasDerivAt_right hii (hO.stronglyMeasurableAtFilter isOpen_Ioo τ hτ) hca
  have hsl := hasDerivAt_iff_tendsto_slope.mp hD
  have hmap : Tendsto (fun δ : ℝ => τ + δ) (𝓝[>] (0 : ℝ)) (𝓝[≠] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id : Continuous fun δ : ℝ => τ + δ).tendsto' 0 τ
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (by simpa using ne_of_gt (show (0:ℝ) < δ from hδ))
  refine (hsl.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [Function.comp, slope_def_field, intervalIntegral.integral_same, sub_zero,
    add_sub_cancel_left]

/-- The right piece at a jump `τ` is continuous at `τ` along the ramp `τ + δ`. -/
theorem ws_rgt_tendsto [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') {τ : ℝ} (hτ : τ ∈ J) (j : Fin n) :
    Tendsto (fun δ : ℝ => K τ (ws_gapR p.T J τ) j (τ + δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (K τ (ws_gapR p.T J τ) j τ)) := by
  have hJ := hPK.jumps τ hτ
  obtain ⟨-, -, -, -, -, -, -, hRT, hRgt, hRd⟩ :=
    ws_gap_props hPK.jumps ⟨hJ.1.le, hJ.2.le⟩
  have hlt : τ < ws_gapR p.T J τ := hRgt hJ.2
  obtain ⟨hder, -, -⟩ := hK τ (ws_gapR p.T J τ) hJ.1.le hlt hRT hRd j
  have hcont : ContinuousWithinAt (K τ (ws_gapR p.T J τ) j) (Icc τ (ws_gapR p.T J τ)) τ :=
    (hder τ ⟨le_rfl, hlt.le⟩).continuousWithinAt
  have hmap : Tendsto (fun δ : ℝ => τ + δ) (𝓝[>] (0 : ℝ)) (𝓝[Icc τ (ws_gapR p.T J τ)] τ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id : Continuous fun δ : ℝ => τ + δ).tendsto' 0 τ
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with δ hδ
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  exact hcont.tendsto.comp hmap

/-- The average of the cost of the jumps: the ramp averages tend to the jump cost `ws_Jsum`. -/
theorem ws_avg_tendsto [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hd : StressData p a) (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') (m : ℝ → Finset (Fin n)) :
    Tendsto (ws_avg p a m J K) (𝓝[>] (0 : ℝ)) (𝓝 (ws_Jsum p a m M J)) := by
  unfold ws_avg ws_Jsum
  apply tendsto_finsetSum
  intro τ hτ
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro l hl
  have hil : i ≠ l := (Finset.mem_filter.mp hl).2.ne
  have hμ : ContinuousOn (fun t => stressMu (relR a t i l)) (Icc 0 p.T) :=
    (StressRest.budget_pair_cont p a hd i l hil).2.1
  have h1 := ws_avg_limit hμ (hPK.jumps τ hτ)
  have h2 : Tendsto (fun δ : ℝ => ‖ws_Rgt p.T J K l τ δ - ws_Lft p.T J K l τ‖) (𝓝[>] (0 : ℝ))
      (𝓝 ‖K τ (ws_gapR p.T J τ) l τ - ws_Lft p.T J K l τ‖) :=
    ((ws_rgt_tendsto hPK hK hτ l).sub_const _).norm
  have h3 := ((tendsto_const_nhds (x := p.lam)).mul h1).mul h2
  rw [ws_jumpNorm_eq hPK hK hτ l]
  exact h3

end ChaosF.Proofs
