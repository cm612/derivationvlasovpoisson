module

public import ChaosF.Section7.Proofs.StgSrcC
public import ChaosF.Section7.Proofs.MktFourCls

public import ChaosF.Section7.Proofs.StgSrcD
public import ChaosF.Section7.Proofs.HatStrongAdditive

/-! # Four-label translated source test -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The class predicate of the source clause (quadruple `w`, near pair `(2,3)`, visit `(0,2)` of radius `Y`). -/
theorem w2_hat_source_four (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a)
    (q₀ : ℕ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
        ∀ (t₁ t₂ r U Y : ι → ℝ),
          (∀ e, F.α ≤ t₁ e ∧ t₁ e ≤ t₂ e ∧ t₂ e ≤ F.α + scTau N ∧ 0 < r e ∧ 0 < U e ∧
            r e ≤ (t₂ e - t₁ e) * U e ∧ scRf N ≤ Y e ∧ Y e ≤ scTau N) →
          F.OffGood N L.I.a a fun Zh ξ =>
            let Z := shift Zh ξ
            ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin 4 → Fin N),
              (∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O) ∧ Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e) (fun k => Z (τ k))) →
              ∀ D : ℕ, (∀ τ ∈ 𝒮, ((𝒮.filter fun σ => ∃ a b, σ a = τ b).card : ℕ) ≤ D) →
                (𝒮.card : ℝ) ≤ C * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
                  (scTau N * Y e ^ 2) * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) +
                  C * likelihoodScale N * (D + 1) := by
  obtain ⟨Cs, hCs, m, N₁, hcl⟩ := w2_hat_strong_additive P hP Bs T pad Cf cf κ hκ 2 a ha q₀ χ hχ
  obtain ⟨Cq, hCq, N₂, hquad⟩ := sts_quad_mass P hP Bs T pad Cf cf
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  obtain ⟨N₅, hR⟩ := tasm_pow_le 20 (-501919) (-100194) (by norm_num)
  refine ⟨Cs * (Cq + 1), mul_pos hCs (by linarith), m, N₁ + N₂ + N₃ + N₄ + N₅ + 3, ?_⟩
  intro F N L hN hS hout ι _ hι t₁ t₂ r U Y hpar
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N L.I.a (by omega) hS).1
  have hsmall := (hscales N (by omega) hS.two).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hRf.le hτ.le
    linarith
  have h20 : 20 * scRf N ≤ scTau N := hR N (by omega)
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have hs : L.I.a ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hI : ∀ e, Icc (t₁ e) (t₂ e) ⊆ paddedWindow F.E.T pad := fun e t ht => by
    have hp := hS.env.data.pad_pos
    obtain ⟨h1, _, h2, _⟩ := hpar e
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  have hImw : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    have ht' := hwin ht
    exact ⟨by linarith [hS.ok.start, ht'.1], by linarith [hS.ok.order, hS.ok.stop, ht'.2]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, M = fun e => (N : ℝ) ^ 4 * (Cq * logScale N ^ 4 *
      (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := ⟨_, rfl⟩
  have hMe : ∀ e, M e = (N : ℝ) ^ 4 * (Cq * logScale N ^ 4 *
      (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := by
    intro e; subst hMdef; rfl
  have hfac : ∀ e, 0 ≤ (t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)) := fun e => by
    obtain ⟨h1, h2, -, -, hU, -, -, -⟩ := hpar e
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le 3)))
  have hcond : ∀ e : ι, MeasurableSet {w | sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e) w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e) w →
        sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e)
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (2 + 2) * (Measure.pi fun _ : Fin (2 + 2) => RepulsiveChaos.markLaw F.E.f L.I.a)
        {w | sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal (M e) := by
    intro e
    obtain ⟨h1, h2, h3', h4, hU, hru, hY1, hY2⟩ := hpar e
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : MeasurableSet {w : Fin 4 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} := by
        have : {w : Fin 4 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} =
            ⋂ k, {w | ‖(w k).2‖ ≤ logScale N ^ 2} := by
          ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun k =>
          measurableSet_le (measurable_pi_apply k).snd.norm measurable_const
      have htube : MeasurableSet {w : Fin 4 → Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
          ‖(F.E.φ t L.I.a (w 2)).1 - (F.E.φ t L.I.a (w 3)).1‖ ≤ r e ∧
          ‖(F.E.φ t L.I.a (w 2)).2 - (F.E.φ t L.I.a (w 3)).2‖ ≤ U e} := by
        have hm := tcl_visit_meas hS.env.flow hs (t₁ e) (t₂ e) (r e) (U e) (hI e)
        have hmeas : Measurable (fun w : Fin 4 → Phase => (w 2, w 3)) :=
          (measurable_pi_apply (2 : Fin 4)).prodMk (measurable_pi_apply 3)
        refine (congrArg MeasurableSet ?_).mp (hm.preimage hmeas)
        ext w
        rfl
      have hmw : MeasurableSet {w : Fin 4 → Phase | ∃ t ∈ Icc F.α F.θ,
          ‖(F.E.φ t L.I.a (w 0)).1 - (F.E.φ t L.I.a (w 2)).1‖ ≤ Y e} := by
        have hm : ∀ n : ℕ, MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc F.α F.θ,
            ‖(F.E.φ t L.I.a x.1).1 - (F.E.φ t L.I.a x.2).1‖ ≤ Y e ∧
            ‖(F.E.φ t L.I.a x.1).2 - (F.E.φ t L.I.a x.2).2‖ ≤ n} := fun n =>
          tcl_visit_meas hS.env.flow hs F.α F.θ (Y e) n hImw
        have hU' : MeasurableSet (⋃ n : ℕ, {x : Phase × Phase | ∃ t ∈ Icc F.α F.θ,
            ‖(F.E.φ t L.I.a x.1).1 - (F.E.φ t L.I.a x.2).1‖ ≤ Y e ∧
            ‖(F.E.φ t L.I.a x.1).2 - (F.E.φ t L.I.a x.2).2‖ ≤ n}) :=
          MeasurableSet.iUnion hm
        have h02 : Measurable (fun w : Fin 4 → Phase => (w (0 : Fin 4), w (2 : Fin 4))) :=
          (measurable_pi_apply (0 : Fin 4)).prodMk (measurable_pi_apply (2 : Fin 4))
        refine (congrArg MeasurableSet ?_).mp (hU'.preimage h02)
        ext w
        simp only [Set.preimage_iUnion, Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨n, t, ht, h1, -⟩
          exact ⟨t, ht, h1⟩
        · rintro ⟨t, ht, h1⟩
          obtain ⟨n, hn⟩ := exists_nat_ge
            ‖(F.E.φ t L.I.a (w 0)).2 - (F.E.φ t L.I.a (w 2)).2‖
          exact ⟨n, t, ht, h1, hn⟩
      unfold sts_Q4
      rw [Set.ofPred_and, Set.ofPred_and]
      exact hsp.inter (htube.inter hmw)
    · rintro w ξ - ⟨hsp, ⟨t, ht, hx, hv⟩, ⟨t', ht', hm⟩⟩
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
        Function.update_of_ne (by decide) _ _
      have h2' : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 2 = w 2 :=
        Function.update_of_ne (by decide) _ _
      have h3'' : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 3 = w 3 :=
        Function.update_of_ne (by decide) _ _
      refine ⟨fun k => ?_, ⟨t, ht, by rwa [h2', h3''], by rwa [h2', h3'']⟩, ⟨t', ht', by rwa [h0, h2']⟩⟩
      by_cases hk : k = 1
      · subst hk; rw [Function.update_self]; exact hsp 1
      · rw [Function.update_of_ne hk]; exact hsp k
    · rw [hMe e]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCq.le
        (pow_nonneg hL0 _)) (mul_nonneg hτ.le (sq_nonneg _))) (mul_nonneg hτ.le (sq_nonneg _)))
        (hfac e))
    · have hsub : {w : Fin 4 → Phase | sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N} ⊆
          sts_quad_set F N L.I.a F.α (F.α + scTau N) F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e)
            (Y e) 2 := by
        rintro w ⟨⟨hsp, ⟨t, ht, hx, hv⟩, ⟨t', ht', hm⟩⟩, -, t'', ht'', -, -, hx01⟩
        have ht'2 : t' ∈ Icc F.α (F.α + scTau N) := hwin ht'
        have ht''2 : t'' ∈ Icc F.α (F.α + scTau N) := hwin ht''
        refine ⟨⟨t'', ht''2, hx01, ?_⟩, ⟨t', ht'2, hm, ?_⟩, ⟨t, ht, hx, hv⟩⟩
        · have h0 := tasm_speed L.I.a P Bs T pad Cf cf hS (w 0) t'' ht''2 hτpad
          have h1' := tasm_speed L.I.a P Bs T pad Cf cf hS (w 1) t'' ht''2 hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 1])
        · have h0 := tasm_speed L.I.a P Bs T pad Cf cf hS (w 0) t' ht'2 hτpad
          have h2'' := tasm_speed L.I.a P Bs T pad Cf cf hS (w 2) t' ht'2 hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 2])
      have hyA : 20 * scRf N ≤ (F.α + scTau N - F.α) * (8 * logScale N ^ 2) := by
        rw [add_sub_cancel_left]; nlinarith
      have hyB : Y e ≤ (F.α + scTau N - F.α) * (8 * logScale N ^ 2) := by
        rw [add_sub_cancel_left]; nlinarith
      have hYpos : 0 < Y e := lt_of_lt_of_le hRf hY1
      have hm := (hquad F N L.I.a F.α (F.α + scTau N) F.α (F.α + scTau N) (t₁ e) (t₂ e) (r e) (U e)
        (Y e) 2 (by omega) hS (Or.inr rfl) le_rfl (by linarith) le_rfl le_rfl (by linarith) le_rfl h1 h2 h3'
        h4 hU hru hYpos hyB hyA).2
      rw [add_sub_cancel_left] at hm
      have hN4 : (N : ℝ≥0∞) ^ (2 + 2) = ENNReal.ofReal ((N : ℝ) ^ 4) := by
        rw [ENNReal.ofReal_pow hN0.le, ENNReal.ofReal_natCast]
      have hmu := (measure_mono hsub).trans hm
      have hb0 : 0 ≤ Cq * logScale N ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
          ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))) := by
        have hl4 : 0 ≤ logScale N ^ 4 := by positivity
        have hl5 : 0 ≤ scTau N * scRf N ^ 2 := mul_nonneg hτ.le (sq_nonneg _)
        have hlt : 0 ≤ scTau N * Y e ^ 2 := mul_nonneg hτ.le (sq_nonneg _)
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCq.le hl4) hl5) hlt) (hfac e)
      have hfinal : ENNReal.ofReal (Cq * logScale N ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
          ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) * (N : ℝ≥0∞) ^ (2 + 2) = ENNReal.ofReal (M e) := by
        rw [hN4, ← ENNReal.ofReal_mul hb0, hMe e]
        congr 1
        ring
      rw [mul_comm]
      calc _ ≤ ENNReal.ofReal (Cq * logScale N ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
            ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) * (N : ℝ≥0∞) ^ (2 + 2) := by gcongr
        _ = ENNReal.ofReal (M e) := hfinal
  have H := hcl F N L (by omega) hS hout ι hι
    (fun e w => sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e) w)
    (fun e w => sts_Q4 F N L.I.a (t₁ e) (t₂ e) (r e) (U e) (Y e) w) M hcond
  refine arr_hat_mono H ?_
  intro Zh ξ H
  obtain ⟨O,hO,hO'⟩ := H
  have hp := (tut_log_le_p N (by omega)).2
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hCs.le (by linarith)) (pow_nonneg hL0 _)) (zero_le_one.trans hp)),?_⟩
  intro e z hz 𝒮 hlab D hD
  have key := hO' e z hz 𝒮 hlab D hD
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hX0 : 0 ≤ (N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (mul_nonneg hτ.le (sq_nonneg _)))
      (mul_nonneg hτ.le (sq_nonneg _))) (hfac e)
  have hXe : 0 ≤ (z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := mul_nonneg (sq_nonneg _) hX0
  have hl4 : logScale N ^ 4 ≤ logScale N ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
  have hA : Cs * ((z / scRf N) ^ 2 * M e) = Cs * Cq * logScale N ^ 4 * ((z / scRf N) ^ 2 *
      ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * (scTau N * Y e ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) := by
    rw [hMe e]; ring
  have h1 : Cs * Cq ≤ Cs * (Cq + 1) := mul_le_mul_of_nonneg_left (by linarith) hCs.le
  have h2 : Cs * Cq * logScale N ^ 4 ≤ Cs * (Cq + 1) * logScale N ^ 8 :=
    mul_le_mul h1 hl4 (pow_nonneg hL0 4) (mul_nonneg hCs.le (by linarith))
  have hB := mul_le_mul_of_nonneg_right h2 hXe
  have hC : Cs * likelihoodScale N * (D + 1) ≤ Cs * (Cq + 1) * likelihoodScale N * (D + 1) := by
    have : Cs ≤ Cs * (Cq + 1) := le_mul_of_one_le_right hCs.le (by linarith)
    have hD1 : (0 : ℝ) ≤ (D : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hp0) hD1
  calc ((𝒮.card : ℕ) : ℝ) ≤ Cs * ((z / scRf N) ^ 2 * M e + likelihoodScale N * (D + 1)) := key
    _ = Cs * ((z / scRf N) ^ 2 * M e) + Cs * likelihoodScale N * (D + 1) := by ring
    _ ≤ Cs * (Cq + 1) * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
          (scTau N * Y e ^ 2) * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) +
          Cs * (Cq + 1) * likelihoodScale N * (D + 1) := by
        rw [hA]; linarith [hB, hC]
    _ = Cs * (Cq + 1) * logScale N ^ 8 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
          (scTau N * Y e ^ 2) * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) +
          Cs * (Cq + 1) * likelihoodScale N * (D + 1) := rfl

end ChaosF.Proofs
