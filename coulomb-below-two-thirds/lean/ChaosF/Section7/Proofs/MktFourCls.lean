module

public import ChaosF.Section7.Proofs.TasmBase
public import ChaosF.Section7.Proofs.MktQuad
public import ChaosF.Section7.Proofs.MktNearTube

/-! # Job MKt, step (2) of `mkt_fourth`: the class lemma for quadruples

A quadruple `τ : Fin 4 → Fin N` of one class `e` has: a near pair `(τ c, τ 3)` (`c = c e ∈ {0,2}`) in the tube
of radius `r e`, speed bound `U e` on `[t₁ e, t₂ e]`; a marked visit `(τ 0, τ 2)` within `5R` on the fixed window
`[mw₁, mw₂]`; and all speeds `≤ L²`.  The fine pair `(τ 0, τ 1)` is only used in the mass (`mkt_quad_set`).
The count is `C (z/R)² N⁴ τR² (mw₂-mw₁)R² (t₂-t₁) r² U min(1,U³) L⁴ D` (`tcl_class` with `n = 2`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- The class predicate of a quadruple: speeds, the near tube of `(c, 3)`, and the marked visit `(0, 2)`. -/
def mkt_Q4 (F : Pred) (N : ℕ) (s t₁ t₂ r U mw₁ mw₂ : ℝ) (c : Fin 4) (w : Fin 4 → Phase) : Prop :=
  (∀ k, ‖(w k).2‖ ≤ logScale N ^ 2) ∧
    (∃ t ∈ Icc t₁ t₂, ‖(F.E.φ t s (w c)).1 - (F.E.φ t s (w 3)).1‖ ≤ r ∧
      ‖(F.E.φ t s (w c)).2 - (F.E.φ t s (w 3)).2‖ ≤ U) ∧
    (∃ t ∈ Icc mw₁ mw₂, ‖(F.E.φ t s (w 0)).1 - (F.E.φ t s (w 2)).1‖ ≤ 5 * scRf N)

set_option maxHeartbeats 800000 in
/-- **Class lemma for quadruples** (step (2)): after removal of `C L^m p` labels, the family of quadruples of a class
`e` with degree bound `D` has at most `C L⁴ (z/R)² N⁴ τR² (mw₂-mw₁)R² (t₂-t₁) r² U min(1,U³) D` members. -/
theorem mkt_four_class (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (q₀ : ℕ) (C₁ : ℝ) (m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' →
      L.T' ≤ F.θ →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
        (Fintype.card ι : ℝ) ≤ C₁ * (Real.log N) ^ m₁ →
        ∀ (c : ι → Fin 4) (t₁ t₂ r U : ι → ℝ) (mw₁ mw₂ : ℝ), (∀ e, c e = 0 ∨ c e = 2) →
          F.α ≤ mw₁ → mw₁ ≤ mw₂ → mw₂ ≤ F.α + scTau N → 5 * scRf N ≤ (mw₂ - mw₁) * (8 * logScale N ^ 2) →
          (∀ e, F.α ≤ t₁ e ∧ t₁ e ≤ t₂ e ∧ t₂ e ≤ F.α + scTau N ∧ 0 < r e ∧ 0 < U e ∧
            r e ≤ (t₂ e - t₁ e) * U e) →
          ∃ G : Set (Config N), SampleGood a 1 (productLaw F.E.f (L.I.from' back) N) G ∧
            ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * (Real.log N) ^ m * likelihoodScale N ∧
              ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin 4 → Fin N),
                (∀ τ ∈ 𝒮, ∀ i, τ i ∉ O) →
                (∀ τ ∈ 𝒮, Function.Injective τ ∧ Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧
                  mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e) (fun k => Z (τ k))) →
                ∀ D : ℕ, (∀ v : Fin N, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ D) →
                  (𝒮.card : ℝ) ≤ C * logScale N ^ 4 * ((z / scRf N) ^ 2 *
                    ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) * ((mw₂ - mw₁) * scRf N ^ 2) *
                      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) * D := by
  obtain ⟨Ct, hCt, m, N₁, hcl⟩ := tcl_class P hP Bs T pad Cf cf κ hκ 2 a ha q₀ C₁ m₁
  obtain ⟨Cq, hCq, N₂, hquad⟩ := mkt_quad_mass P hP Bs T pad Cf cf
  obtain ⟨N₃, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨N₄, hscales⟩ := pth_work_scales Cf
  obtain ⟨N₅, hR⟩ := tasm_pow_le 20 (-501919) (-100194) (by norm_num)
  refine ⟨Ct * (Cq + 1), mul_pos hCt (by linarith), m, N₁ + N₂ + N₃ + N₄ + N₅ + 3, ?_⟩
  intro F N L back hN hS ha1 hab hbT hTθ ι _ hι hιlog c t₁ t₂ r U mw₁ mw₂ hc hmw1 hmw2 hmw3 hmw4 hpar
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hτ1 : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
  have hRf : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτpad := (hpad F N (L.I.from' back) (by omega) hS).1
  have hsmall := (hscales N (by omega) hS.two).1
  have hCf := hS.env.data.C_pos
  have hCτ : Cf * scTau N ≤ 1 / 4 := by
    have hB1 : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta])
    have : 0 ≤ scRf N / scTau N := div_nonneg hRf.le hτ.le
    linarith
  have hCτ2 : Cf * scTau N ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hτ1 (mul_nonneg hCf.le hτ.le)
    nlinarith
  have h20 : 20 * scRf N ≤ scTau N := hR N (by omega)
  have hwin : Icc F.α F.θ ⊆ Icc F.α (F.α + scTau N) :=
    fun _ ht => ⟨ht.1, by linarith [ht.2, hS.ok.length]⟩
  have hs : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hI : ∀ e, Icc (t₁ e) (t₂ e) ⊆ paddedWindow F.E.T pad := fun e t ht => by
    have hp := hS.env.data.pad_pos
    obtain ⟨h1, _, h2, _⟩ := hpar e
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  have hImw : Icc mw₁ mw₂ ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ι → ℝ, M = fun e => (N : ℝ) ^ 4 * (Cq * logScale N ^ 4 *
      (scTau N * scRf N ^ 2) * ((mw₂ - mw₁) * scRf N ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := ⟨_, rfl⟩
  have hMe : ∀ e, M e = (N : ℝ) ^ 4 * (Cq * logScale N ^ 4 *
      (scTau N * scRf N ^ 2) * ((mw₂ - mw₁) * scRf N ^ 2) *
      ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)))) := by
    intro e; subst hMdef; rfl
  have hfac : ∀ e, 0 ≤ (t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3)) := fun e => by
    obtain ⟨_, h12, _, _, hU, _⟩ := hpar e
    exact mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (mul_nonneg hU.le (le_min zero_le_one (pow_nonneg hU.le 3)))
  have hcond : ∀ e : ι, MeasurableSet {w | mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e) w} ∧
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e) w →
        mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e)
          (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
      0 ≤ M e ∧
      (N : ℝ≥0∞) ^ (2 + 2) * (Measure.pi fun _ : Fin (2 + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
        {w | mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N}
        ≤ ENNReal.ofReal (M e) := by
    intro e
    obtain ⟨h1, h2, h3', h4, hU, hru⟩ := hpar e
    have hc1 : c e ≠ 1 := by rcases hc e with h | h <;> rw [h] <;> decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsp : MeasurableSet {w : Fin 4 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} := by
        have : {w : Fin 4 → Phase | ∀ k, ‖(w k).2‖ ≤ logScale N ^ 2} =
            ⋂ k, {w | ‖(w k).2‖ ≤ logScale N ^ 2} := by
          ext w; simp
        rw [this]
        exact MeasurableSet.iInter fun k =>
          measurableSet_le (measurable_pi_apply k).snd.norm measurable_const
      have htube : MeasurableSet {w : Fin 4 → Phase | ∃ t ∈ Icc (t₁ e) (t₂ e),
          ‖(F.E.φ t (L.I.from' back) (w (c e))).1 - (F.E.φ t (L.I.from' back) (w 3)).1‖ ≤ r e ∧
          ‖(F.E.φ t (L.I.from' back) (w (c e))).2 - (F.E.φ t (L.I.from' back) (w 3)).2‖ ≤ U e} := by
        have hm := tcl_visit_meas hS.env.flow hs (t₁ e) (t₂ e) (r e) (U e) (hI e)
        have hmeas : Measurable (fun w : Fin 4 → Phase => (w (c e), w 3)) :=
          (measurable_pi_apply (c e)).prodMk (measurable_pi_apply 3)
        refine (congrArg MeasurableSet ?_).mp (hm.preimage hmeas)
        ext w
        rfl
      have hmw : MeasurableSet {w : Fin 4 → Phase | ∃ t ∈ Icc mw₁ mw₂,
          ‖(F.E.φ t (L.I.from' back) (w 0)).1 - (F.E.φ t (L.I.from' back) (w 2)).1‖ ≤ 5 * scRf N} := by
        have hm : ∀ n : ℕ, MeasurableSet {x : Phase × Phase | ∃ t ∈ Icc mw₁ mw₂,
            ‖(F.E.φ t (L.I.from' back) x.1).1 - (F.E.φ t (L.I.from' back) x.2).1‖ ≤ 5 * scRf N ∧
            ‖(F.E.φ t (L.I.from' back) x.1).2 - (F.E.φ t (L.I.from' back) x.2).2‖ ≤ n} := fun n =>
          tcl_visit_meas hS.env.flow hs mw₁ mw₂ (5 * scRf N) n hImw
        have hU' : MeasurableSet (⋃ n : ℕ, {x : Phase × Phase | ∃ t ∈ Icc mw₁ mw₂,
            ‖(F.E.φ t (L.I.from' back) x.1).1 - (F.E.φ t (L.I.from' back) x.2).1‖ ≤ 5 * scRf N ∧
            ‖(F.E.φ t (L.I.from' back) x.1).2 - (F.E.φ t (L.I.from' back) x.2).2‖ ≤ n}) :=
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
            ‖(F.E.φ t (L.I.from' back) (w 0)).2 - (F.E.φ t (L.I.from' back) (w 2)).2‖
          exact ⟨n, t, ht, h1, hn⟩
      unfold mkt_Q4
      rw [Set.ofPred_and, Set.ofPred_and]
      exact hsp.inter (htube.inter hmw)
    · rintro w ξ - ⟨hsp, ⟨t, ht, hx, hv⟩, ⟨t', ht', hm⟩⟩
      have h0 : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 0 = w 0 :=
        Function.update_of_ne (by decide) _ _
      have h2' : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 2 = w 2 :=
        Function.update_of_ne (by decide) _ _
      have h3'' : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) 3 = w 3 :=
        Function.update_of_ne (by decide) _ _
      have hce : Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2) (c e) = w (c e) :=
        Function.update_of_ne hc1 _ _
      refine ⟨fun k => ?_, ⟨t, ht, by rwa [hce, h3''], by rwa [hce, h3'']⟩, ⟨t', ht', by rwa [h0, h2']⟩⟩
      by_cases hk : k = 1
      · subst hk; rw [Function.update_self]; exact hsp 1
      · rw [Function.update_of_ne hk]; exact hsp k
    · rw [hMe e]
      exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCq.le
        (pow_nonneg hL0 _)) (mul_nonneg hτ.le (sq_nonneg _))) (mul_nonneg (by linarith) (sq_nonneg _)))
        (hfac e))
    · have hsub : {w : Fin 4 → Phase | mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e) w ∧
          scBf N / 4 ≤ ‖(F.E.φ F.α (L.I.from' back) (w 0) - F.E.φ F.α (L.I.from' back) (w 1)).2‖ ∧
          ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
          ‖(F.E.φ t (L.I.from' back) (w 0) - F.E.φ t (L.I.from' back) (w 1)).1‖ ≤ 20 * scRf N} ⊆
          mkt_quad_set F N (L.I.from' back) F.α (F.α + scTau N) mw₁ mw₂ (t₁ e) (t₂ e) (r e) (U e) (c e) := by
        rintro w ⟨⟨hsp, ⟨t, ht, hx, hv⟩, ⟨t', ht', hm⟩⟩, -, t'', ht'', -, -, hx01⟩
        have ht'2 : t' ∈ Icc F.α (F.α + scTau N) := ⟨hmw1.trans ht'.1, ht'.2.trans hmw3⟩
        have hC4 : Cf * scTau N ≤ 1 / 4 := hCτ
        refine ⟨⟨t'', hwin ht'', hx01, ?_⟩, ⟨t', ht', hm, ?_⟩, ⟨t, ht, hx, hv⟩⟩
        · have h0 := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 0) t'' (hwin ht'') hτpad
          have h1' := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 1) t'' (hwin ht'') hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 1])
        · have h0 := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 0) t' ht'2 hτpad
          have h2'' := tasm_speed (L.I.from' back) P Bs T pad Cf cf hS (w 2) t' ht'2 hτpad
          exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 2])
      have hyA : 20 * scRf N ≤ (F.α + scTau N - F.α) * (8 * logScale N ^ 2) := by
        rw [add_sub_cancel_left]; nlinarith
      have hm := (hquad F N (L.I.from' back) F.α (F.α + scTau N) mw₁ mw₂ (t₁ e) (t₂ e) (r e) (U e) (c e)
        (by omega) hS (hc e) le_rfl (by linarith) le_rfl hmw1 hmw2 hmw3 h1 h2 h3' h4 hU hru hyA hmw4).2
      rw [add_sub_cancel_left] at hm
      have hm' := mul_le_mul_right ((measure_mono hsub).trans hm) ((N : ℝ≥0∞) ^ (2 + 2))
      refine hm'.trans (le_of_eq ?_)
      rw [hMe e]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _)]
  obtain ⟨G, hG, hGp⟩ := hcl F N L back (by omega) hS ha1 hab hbT hTθ ι hι hιlog
    (fun e w => mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e) w)
    (fun e w => mkt_Q4 F N (L.I.from' back) (t₁ e) (t₂ e) (r e) (U e) mw₁ mw₂ (c e) w) M hcond
  refine ⟨G, hG, fun Z hZ => ?_⟩
  obtain ⟨O, hO, hcount⟩ := hGp Z hZ
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans (tcl_log_ge_one N h3)
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hCC : Ct ≤ Ct * (Cq + 1) := le_mul_of_one_le_right hCt.le (by linarith)
  refine ⟨O, hO.trans ?_, fun e z hz 𝒮 hlab hmem D hD => ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (pow_nonneg hlog0 m)) hp0
  · refine (hcount e z hz 𝒮 hlab hmem D hD).trans ?_
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (scTau N * scRf N ^ 2) * ((mw₂ - mw₁) * scRf N ^ 2) *
        ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))) := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by
      rw [hY]
      exact mul_nonneg (mul_nonneg (mul_nonneg hτ.le (sq_nonneg _)) (mul_nonneg (by linarith) (sq_nonneg _)))
        (hfac e)
    have hM : M e = (N : ℝ) ^ 4 * (Cq * logScale N ^ 4 * Y) := by
      rw [hMe e, hY]; ring
    have hW : 0 ≤ logScale N ^ 4 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * Y) * (D : ℝ)) := by
      have : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg _
      positivity
    have e1 : Ct * ((z / scRf N) ^ 2 * M e) * (D : ℝ) = (Ct * Cq) * (logScale N ^ 4 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * Y) * (D : ℝ))) := by
      rw [hM]; ring
    have e2 : Ct * (Cq + 1) * logScale N ^ 4 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * (scTau N * scRf N ^ 2) *
        ((mw₂ - mw₁) * scRf N ^ 2) * ((t₂ e - t₁ e) * r e ^ 2 * (U e * min 1 (U e ^ 3))))) * (D : ℝ)
        = (Ct * (Cq + 1)) * (logScale N ^ 4 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * Y) * (D : ℝ))) := by
      rw [hY]; ring
    have key : (Ct * Cq) * (logScale N ^ 4 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * Y) * (D : ℝ))) ≤
        (Ct * (Cq + 1)) * (logScale N ^ 4 * ((z / scRf N) ^ 2 * ((N : ℝ) ^ 4 * Y) * (D : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCt.le) hW
    linarith [e1, e2, key]

end ChaosF.Proofs
