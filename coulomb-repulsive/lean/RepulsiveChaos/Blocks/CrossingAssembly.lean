module
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.PairBins
public import RepulsiveChaos.Blocks.PartnerInactive
public import RepulsiveChaos.Blocks.Score
public import RepulsiveChaos.Blocks.Regular.Fast
public import RepulsiveChaos.Blocks.Regular.Scale
public import RepulsiveChaos.Blocks.CrossingScale

/-! Assembly of `regular_crossing` (RC8): the crossing impulse and work bounds from the speed
bins (RC6) with the RC3 inactive-partner count, and the exterior bound from RC7. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- (RC8) Assembly of `regular_crossing` (statement copied from the blueprint). -/
theorem regular_crossing_assembly (δ σ T pad Cdata cdata Cocc : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hocc : 0 < Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
      RepulsiveData T pad Cdata cdata b.f → b.initial ∈ goodInitial δ σ →
      b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      RegularOccupation b es t Cocc → (blockActive b es t).card ≤ blockBudget b →
      (∀ u ∈ Icc 0 t, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3) →
      (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
        stepSide tuning N ≤ pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ Cocc) →
      (∀ a v, a ∈ Icc 0 t → v ∈ Icc a t → ∀ i,
        regularCrossImpulse b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          ((bumpW δ N)⁻¹+(v-a)/groupRadius N) ∧
        regularCrossWork b es a v i ≤ C*logScale N^K*(scatterS δ N)^2*
          (1+(v-a)/groupRadius N)) ∧
      blockExterior b es t ≤ C*(blockBudget b*blockH N+mixedImpulse b es t) := by
  obtain ⟨C4, hC4, hsc⟩ := score_difference_bound T pad Cdata cdata
  have hCR : (0:ℝ) ≤ 8*|Cocc|+1 := by positivity
  set Cbig : ℝ := max (max (48*(8*|Cocc|+1)+8) ((128*(8*|Cocc|+1)+8)*C4)) (2*Cocc+2) with hCbig
  have hCbig_pos : 0 < Cbig := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hK1 : 48*(8*|Cocc|+1)+8 ≤ Cbig := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : (128*(8*|Cocc|+1)+8)*C4 ≤ Cbig := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK3 : 2*Cocc+2 ≤ Cbig := le_max_right _ _
  refine ⟨Cbig, hCbig_pos, 4, ?_⟩
  intro C₀ Cstar hC₀ hCstar
  obtain ⟨N₁, hN₁⟩ := regular_groups_fast δ C₀ hδ hδ'
  obtain ⟨N₂, hN₂⟩ := crossing_partner_count_inactive δ Cocc C₀ hδ hδ'
  obtain ⟨N₃, hN₃⟩ := block_scale_facts δ hδ hδ' C₀ Cstar tuning.c₀ ht.1
  obtain ⟨N₄, hN₄⟩ := groupRadius_le_bumpW δ hδ hδ'
  obtain ⟨N₅, hN₅⟩ := hscale_eventual δ Cbig hδ hδ' hCbig_pos.le
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ 2), ?_⟩
  intro N hN h2N b hbδ hbσ hbC hbCs htun hf hgood ht0 htT hlen0 hlenH es hes t htm hoccR hbud hball hfar
  have hN1 : N₁ ≤ N := by omega
  have hN2 : N₂ ≤ N := by omega
  have hN3 : N₃ ≤ N := by omega
  have hN4 : N₄ ≤ N := by omega
  have hN5 : N₅ ≤ N := by omega
  subst hbδ hbσ hbC hbCs htun
  have hδ0 : 0 < b.δ := hδ
  have hσ0 : 0 < b.σ := hσ
  have hσ1 : b.σ < 1 := by linarith
  have hg : b.initial ∈ goodInitial b.δ b.σ := hgood
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1' : 1 ≤ N := by omega
  have hWpos : 0 < bumpW b.δ N := by unfold bumpW; exact Real.rpow_pos_of_pos hNpos _
  have hW1 : bumpW b.δ N ≤ 1 := bumpW_le_one b.δ hδ0 N hN1'
  have hL0 : 0 ≤ logScale N := by linarith [logScale_ge_one N h2N]
  have hL1 : 1 ≤ logScale N := logScale_ge_one N h2N
  have hsp : 0 < spacingD N := by unfold spacingD; exact Real.rpow_pos_of_pos hNpos _
  have hGpos : 0 < groupRadius N := by unfold groupRadius; exact mul_pos (by linarith) hsp
  have hGW : groupRadius N ≤ bumpW b.δ N := hN₄ N hN4 h2N
  have hWs : 8 * (b.C₀ * blockH N) ≤ bumpW b.δ N := by
    have h := (hN₃ N hN3).2.1
    have e : 8 * (b.C₀ * blockH N) = 8 * b.C₀ * blockH N := by ring
    rw [e]; exact le_of_lt h
  have hRC1 : ∀ u ∈ Icc 0 b.len, ∀ i j : Fin N, i ∉ blockActive b es u → j ∉ blockActive b es u →
      ¬ sameLaunchGroup b.δ (blockInitial b) i j → pairDist (blockPath b u) i j ≤ groupRadius N →
      bumpW b.δ N < pairSpeed (blockInitial b) i j := fun u hu i j h1 h2 h3 h4 =>
    (hN₁ N hN1 b rfl rfl hg hlenH es hes u hu i j h1 h2 h3 h4).1
  have hsc' : ∀ t' ∈ paddedWindow T pad, ∀ z z' : Phase,
      ‖score b.f t' z - score b.f t' z'‖ ≤ C4 * min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖) :=
    fun t' ht' z z' => hsc b.f hf t' ht' z z'
  have ht' : ∀ u ∈ Icc 0 b.len, b.t₀ + u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [ht0.1, hu.1, hf.pad_pos], by linarith [hu.2, htT, hf.pad_pos]⟩
  have hcrossAll : ∀ a v, a ∈ Icc 0 t → v ∈ Icc a t → ∀ i,
      regularCrossImpulse b es a v i ≤ Cbig*logScale N^4*(scatterS b.δ N)^2*
          ((bumpW b.δ N)⁻¹+(v-a)/groupRadius N) ∧
      regularCrossWork b es a v i ≤ Cbig*logScale N^4*(scatterS b.δ N)^2*
          (1+(v-a)/groupRadius N) := by
    intro a v ha hv i
    have hat : a ∈ Icc 0 b.len := ⟨ha.1, le_trans ha.2 htm.2⟩
    have hvb : v ≤ b.len := le_trans hv.2 htm.2
    have hav : a ≤ v := hv.1
    have hva : 0 ≤ v - a := by linarith [hv.1]
    have hvt : v ≤ t := hv.2
    obtain ⟨Mb, hMb1, hMb2⟩ := exists_Mb b.δ hδ0 hδ' N h2N
    have hballv : ∀ u ∈ Icc 0 v, ∀ x : Pos,
        ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
          ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cocc*(logScale N)^3 :=
      fun u hu x => hball u ⟨hu.1, le_trans hu.2 hvt⟩ x
    obtain ⟨Cf, hCf⟩ : ∃ Cf : ℕ → Finset (Fin N), ∀ m, Cf m = Finset.univ.filter (fun j =>
        ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧ (2:ℝ)^m * bumpW b.δ N ≤ pairSpeed (blockInitial b) i j ∧
        pairSpeed (blockInitial b) i j < 2*((2:ℝ)^m * bumpW b.δ N) ∧
        ∃ u ∈ Icc a v, j ∉ blockActive b es u ∧ i ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N) :=
      ⟨_, fun m => rfl⟩
    obtain ⟨Tf, hTf⟩ : ∃ T' : Finset (Fin N), ∀ k, k ∈ T' ↔ (¬ sameLaunchGroup b.δ (blockInitial b) i k ∧
        (2:ℝ)^Mb * bumpW b.δ N ≤ pairSpeed (blockInitial b) i k ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ k ∉ blockActive b es u ∧ pairDist (blockPath b u) i k ≤ groupRadius N) :=
      ⟨Finset.univ.filter (fun k => ¬ sameLaunchGroup b.δ (blockInitial b) i k ∧
        (2:ℝ)^Mb * bumpW b.δ N ≤ pairSpeed (blockInitial b) i k ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ k ∉ blockActive b es u ∧ pairDist (blockPath b u) i k ≤ groupRadius N),
        fun k => by
          rw [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩⟩
    have hC : ∀ m k, k ∈ Cf m ↔ (¬ sameLaunchGroup b.δ (blockInitial b) i k ∧
        (2:ℝ)^m * bumpW b.δ N ≤ pairSpeed (blockInitial b) i k ∧
        pairSpeed (blockInitial b) i k < 2*((2:ℝ)^m * bumpW b.δ N) ∧
        ∃ u ∈ Icc a v, i ∉ blockActive b es u ∧ k ∉ blockActive b es u ∧ pairDist (blockPath b u) i k ≤ groupRadius N) := by
      intro m k
      rw [hCf m, Finset.mem_filter]
      refine ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩, fun h => ⟨Finset.mem_univ _, h.1, h.2.1, h.2.2.1, ?_⟩⟩
      · obtain ⟨u, hu, h1, h2, h3⟩ := h.2.2.2.2
        exact ⟨u, hu, h2, h1, h3⟩
      · obtain ⟨u, hu, h1, h2, h3⟩ := h.2.2.2
        exact ⟨u, hu, h2, h1, h3⟩
    have hcount : ∀ m ∈ Finset.range Mb, ((Cf m).card : ℝ) ≤
        (8*|Cocc|+1) * (logScale N)^3 * (1 + (v-a)*((2:ℝ)^m * bumpW b.δ N)/groupRadius N) := by
      intro m _
      rw [hCf m]
      exact hN₂ N hN2 b rfl rfl hg hlenH es hes i a v hat ⟨hav, hvb⟩ hballv _
        (mul_pos (pow_pos two_pos m) hWpos)
    have hI := impulse_bins_bound b es hg hes hlenH hσ0 hσ1 h2N i a v hat hav hvb hWs hRC1 Mb
      (by linarith [hMb1]) Cf Tf hC hTf (8*|Cocc|+1) hCR hcount
    have hImp := impulse_arith (8*|Cocc|+1) (bumpW b.δ N) (groupRadius N) (logScale N)
      ((scatterS b.δ N)^2) (v-a) Mb hWpos hW1 hGpos hL1 hMb2 hCR (sq_nonneg _) hva
    have hX0 : 0 ≤ (logScale N)^4 * (scatterS b.δ N)^2 *
        ((bumpW b.δ N)⁻¹ + (v-a)/groupRadius N) :=
      mul_nonneg (mul_nonneg (pow_nonneg hL0 4) (sq_nonneg _))
        (add_nonneg (inv_nonneg.2 hWpos.le) (div_nonneg hva hGpos.le))
    have himp : regularCrossImpulse b es a v i ≤ Cbig*logScale N^4*(scatterS b.δ N)^2*
        ((bumpW b.δ N)⁻¹+(v-a)/groupRadius N) := by
      have h1 := le_trans hI hImp
      calc regularCrossImpulse b es a v i
          ≤ (48*(8*|Cocc|+1)+8)*(logScale N)^4*(scatterS b.δ N)^2*
              ((bumpW b.δ N)⁻¹+(v-a)/groupRadius N) := h1
        _ = (48*(8*|Cocc|+1)+8) * ((logScale N)^4 * (scatterS b.δ N)^2 *
              ((bumpW b.δ N)⁻¹ + (v-a)/groupRadius N)) := by ring
        _ ≤ Cbig * ((logScale N)^4 * (scatterS b.δ N)^2 *
              ((bumpW b.δ N)⁻¹ + (v-a)/groupRadius N)) := mul_le_mul_of_nonneg_right hK1 hX0
        _ = Cbig*logScale N^4*(scatterS b.δ N)^2*((bumpW b.δ N)⁻¹+(v-a)/groupRadius N) := by ring
    have hWk := work_bins_bound b es hf hg hes hlenH hσ0 hσ1 h2N i a v hat hav hvb hWs hRC1 Mb
      (by linarith [hMb1]) Cf Tf hC hTf C4 hC4.le hsc' ht' (8*|Cocc|+1) hCR hcount
    have hWA := work_arith (8*|Cocc|+1) C4 (bumpW b.δ N) (groupRadius N) (logScale N)
      ((scatterS b.δ N)^2) (v-a) Mb hWpos hW1 hGpos hGW hL1 hMb2 hCR hC4.le (sq_nonneg _) hva
    have hX2 : 0 ≤ (logScale N)^4 * (scatterS b.δ N)^2 * (1 + (v-a)/groupRadius N) :=
      mul_nonneg (mul_nonneg (pow_nonneg hL0 4) (sq_nonneg _))
        (by have := div_nonneg hva hGpos.le; linarith)
    have hwork : regularCrossWork b es a v i ≤ Cbig*logScale N^4*(scatterS b.δ N)^2*
        (1+(v-a)/groupRadius N) := by
      have h1 := le_trans hWk hWA
      calc regularCrossWork b es a v i
          ≤ (128*(8*|Cocc|+1)+8)*C4*(logScale N)^4*(scatterS b.δ N)^2*(1+(v-a)/groupRadius N) := h1
        _ = ((128*(8*|Cocc|+1)+8)*C4) * ((logScale N)^4 * (scatterS b.δ N)^2 *
              (1+(v-a)/groupRadius N)) := by ring
        _ ≤ Cbig * ((logScale N)^4 * (scatterS b.δ N)^2 * (1+(v-a)/groupRadius N)) :=
              mul_le_mul_of_nonneg_right hK2 hX2
        _ = Cbig*logScale N^4*(scatterS b.δ N)^2*(1+(v-a)/groupRadius N) := by ring
    exact ⟨himp, hwork⟩
  have hcross0 : ∀ i, regularCrossImpulse b es 0 t i ≤ Cbig*logScale N^4*(scatterS b.δ N)^2*
      ((bumpW b.δ N)⁻¹+t/groupRadius N) := by
    intro i
    have h := (hcrossAll 0 t ⟨le_rfl, htm.1⟩ ⟨htm.1, le_rfl⟩ i).1
    rwa [sub_zero] at h
  have hscale' : Cbig*logScale N^4*(scatterS b.δ N)^2*
      ((bumpW b.δ N)⁻¹+blockH N/groupRadius N) ≤ blockH N := hN₅ N hN5 h2N
  have hstep : stepSide b.tuning N ≤ groupRadius N := by
    unfold stepSide groupRadius
    exact mul_le_mul_of_nonneg_right (le_trans ht.2.1 hL1) hsp.le
  have hext := exterior_from_crossing b.δ b.σ Cbig Cocc 4 b es t htm hσ0 hσ1 ⟨rfl, rfl⟩ hlenH hes
    hcross0 hfar hscale' hstep
  have hmix : 0 ≤ mixedImpulse b es t := by
    unfold mixedImpulse
    exact setIntegral_nonneg measurableSet_Icc (fun u _ => Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => physicalPairForce_nonneg _ _ _ _ _)))
  have hcardR : ((blockActive b es t).card : ℝ) ≤ (blockBudget b : ℝ) := by exact_mod_cast hbud
  have hH0 : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hBm : ((blockActive b es t).card : ℝ) * blockH N + mixedImpulse b es t ≤
      (blockBudget b : ℝ) * blockH N + mixedImpulse b es t := by
    have := mul_le_mul_of_nonneg_right hcardR hH0
    linarith
  have hBn : 0 ≤ (blockBudget b : ℝ) * blockH N + mixedImpulse b es t :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hH0) hmix
  have hfinal : blockExterior b es t ≤ Cbig * ((blockBudget b : ℝ) * blockH N + mixedImpulse b es t) :=
    calc blockExterior b es t
        ≤ (2*Cocc+2)*(((blockActive b es t).card : ℝ)*blockH N + mixedImpulse b es t) := hext
      _ ≤ (2*Cocc+2)*((blockBudget b : ℝ)*blockH N + mixedImpulse b es t) :=
          mul_le_mul_of_nonneg_left hBm (by linarith)
      _ ≤ Cbig * ((blockBudget b : ℝ)*blockH N + mixedImpulse b es t) :=
          mul_le_mul_of_nonneg_right hK3 hBn
  exact ⟨hcrossAll, hfinal⟩

end RepulsiveChaos
