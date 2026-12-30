module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MksClauses
public import ChaosF.Section7.Proofs.MksSlowClass
public import ChaosF.Section7.Proofs.TasmForest

/-! # The clause `slow` of `MarkSums` (TeX L8140-8200)

Cases for the partner `l` of the slow endpoint: `l` one of the three labels (classes of triples, the launch velocities of
two of them are within `2 u_m`), or a fourth label (classes of four labels).  The column bound `tasm_forest` gives the
degree of the slow relation; the labels with a slow partner in the omitted sets of the class lemmas are omitted too. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- **Slow** (L8140-8200): the marked pairs with a slow endpoint. -/
theorem mks_slow (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S => mks_SlowP F L back Z (ypos F L back Z) κ Λ₁ S₀ S := by
  have hκ0 : 0 < κ := by linarith
  refine tasm_onArray P hP Bs T pad Cf cf a ha _ fun Cl ml C₀ m₀ hC₀ => ?_
  obtain ⟨Cc1, hCc1, mc1, N₁, hcl1⟩ := tcl_class P hP Bs T pad Cf cf κ hκ0 1 (a + 3) (by linarith) 1 3 0
  obtain ⟨Cc2, hCc2, mc2, N₂, hcl2⟩ := tcl_class P hP Bs T pad Cf cf κ hκ0 2 (a + 3) (by linarith) 1 2 0
  obtain ⟨Cfo, hCfo, hforest⟩ := tasm_forest 10 (1 / 5) (by norm_num) (a + 2) (by linarith)
  obtain ⟨A, A', hA0, hA'0, N₃, hms⟩ := mks_slow_mass P hP Bs T pad Cf cf
  obtain ⟨N₆, hlev⟩ := tasm_level (10 * Cf)
  obtain ⟨N₇, hκρ⟩ := tasm_pow_le κ (-565751) (-501919) (by norm_num)
  obtain ⟨N₈, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = 9 * Cc1 * A * (C₀ + 2) ^ 2 + 220 * Cc2 * A' * (C₀ + 2) ^ 3 := ⟨_, rfl⟩
  have hB00 : 0 < B0 := by rw [hB0]; positivity
  obtain ⟨CC, hCC⟩ : ∃ CC : ℝ, CC = 11 * (Cc1 + Cc2 + Cfo) + 2 * B0 := ⟨_, rfl⟩
  have hCC0 : 0 < CC := by rw [hCC]; positivity
  refine ⟨CC, hCC0, mc1 + mc2 + 5 + 3 * m₀, N₁ + N₂ + N₃ + N₆ + N₇ + N₈ + 10,
    fun F N L back hN hS hL => ?_⟩
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hsp : L.I.from' back ∈ paddedWindow F.E.T pad := by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, hS.mem.1], by linarith [hS.ok.stop, hS.mem.2]⟩
  have hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f (L.I.from' back)) :=
    (dns_markLaw_facts hS.env.data.toDensData _ hsp).1
  have hpN : IsProbabilityMeasure (productLaw F.E.f (L.I.from' back) N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
    infer_instance
  by_cases hOut : L.Outer
  swap
  · refine ⟨Set.univ, ?_, fun Z _ S₀ _ _ => ⟨∅, ?_, fun S S' _ _ _ _ Λ Λ₁ c _ h => absurd h hOut⟩⟩
    · refine ⟨MeasurableSet.univ, ?_⟩
      rw [compl_univ, measure_empty]
      exact zero_le
    · rw [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hCC0.le (pow_nonneg (zero_le_one.trans (tasm_logScale N h3).1) _))
        (zero_le_one.trans (tut_log_le_p N (by omega)).2)
  -- scales
  obtain ⟨hL1, hlogL, -⟩ := tasm_logScale N h3
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hlog1 := tcl_log_ge_one N h3
  have hlog0 : 0 ≤ Real.log N := zero_le_one.trans hlog1
  obtain ⟨hh'0, hhh, h8, hRh, -⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hρ : κ * scRho N ≤ scRf N := hκρ N (by omega)
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  obtain ⟨um, hum⟩ : ∃ um : ℝ, um = scum N := ⟨_, rfl⟩
  have hu0 : 0 < um := by
    rw [hum]; unfold scum scu0 powScale
    exact mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hN0 _)
  have hh0 : 0 < L.I.h := by rw [show L.I.h = powScale (-219583) N from hOut.1]; exact Real.rpow_pos_of_pos hN0 _
  have hd0 : 0 < L.I.d := by rw [show L.I.d = powScale (-390269) N from hOut.2.1]; exact Real.rpow_pos_of_pos hN0 _
  have hdI : L.I.d = powScale (-390269) N := hOut.2.1
  have hab : L.I.a ≤ L.I.b := hL.order
  have haθ : L.I.a ∈ Icc F.α F.θ := ⟨hL.start, (hab.trans hL.suffix).trans hL.stop⟩
  -- the window of the marked label
  obtain ⟨t₁, ht1, ht2, hwin⟩ := tasm_window F L _ hL h8 hhh hS.ok.length hh'0
  obtain ⟨hfE, hmass1, hmass2⟩ := hms F N L back _ t₁ (by omega) hS hL hOut ht1 ht2
  have hI : Icc L.I.a L.I.b ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, haθ.1, ht.1], by linarith [hS.ok.stop, ht.2, hL.suffix.trans hL.stop]⟩
  have hτpad := (hpad F N (L.I.from' back) (by omega) hS).1
  have hJ2 : Icc t₁ (t₁ + 8 * L.h') ⊆ paddedWindow F.E.T pad := fun t ht => by
    have hp := hS.env.data.pad_pos
    exact ⟨by linarith [hS.ok.start, ht.1], by linarith [hS.ok.order, hS.ok.stop, ht.2]⟩
  -- the pair event of a slow encounter
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : Set (Phase × Phase), E₂ =
      {x | mks_E F (L.I.from' back) L.I.a L.I.b L.I.h L.I.d um (mks_K N) x.1 x.2} := ⟨_, rfl⟩
  have hE₂m : MeasurableSet E₂ := hE₂ ▸ mks_E_meas hS.env.flow hsp _ _ _ _ _ _ hI
  obtain ⟨Gf, hGf, hGfp⟩ := hforest N h3 F.E.f (L.I.from' back) E₂ hE₂m (fun w => by
    rw [hE₂, hum]
    exact hfE w) hprob
  -- the class lemmas
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = scTau N * scRf N ^ 2 * L.h' * scRf N ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (mul_nonneg (mul_nonneg hτ.le (sq_nonneg _)) hh'0.le) (sq_nonneg _)
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = (N : ℝ) ^ 3 * (A * (logScale N ^ 4 * X * um ^ 3)) := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = (N : ℝ) ^ 4 *
      (A' * (logScale N ^ 5 * X * (L.I.h * um ^ 4 * L.I.d ^ 2))) := ⟨_, rfl⟩
  have hM10 : 0 ≤ M1 := by
    rw [hM1]
    exact mul_nonneg (pow_nonneg hN0.le _) (mul_nonneg hA0.le
      (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) hX0) (pow_nonneg hu0.le _)))
  have hM20 : 0 ≤ M2 := by
    rw [hM2]
    exact mul_nonneg (pow_nonneg hN0.le _) (mul_nonneg hA'0.le (mul_nonneg (mul_nonneg (pow_nonneg hL0 _) hX0)
      (mul_nonneg (mul_nonneg hh0.le (pow_nonneg hu0.le _)) (sq_nonneg _))))
  obtain ⟨Q1, hQ1⟩ : ∃ Q1 : Fin 3 → (Fin (1 + 2) → Phase) → Prop,
      Q1 = mks_Q1 F N (L.I.from' back) t₁ L.h' um := ⟨_, rfl⟩
  obtain ⟨Q2, hQ2⟩ : ∃ Q2 : Fin 2 → (Fin (2 + 2) → Phase) → Prop,
      Q2 = mks_Q2 F N (L.I.from' back) t₁ L.h' L.I.a L.I.b L.I.h L.I.d um := ⟨_, rfl⟩
  have hcond1 := fun e : Fin 3 => mks_cond1 hS.env.flow L (um := um) hsp hJ2 hM10 _ hM1.symm e
    (by rw [hX, hum]; exact hmass1 e)
  have hcond2 := fun e : Fin 2 => mks_cond2 hS.env.flow L (um := um) hsp hJ2 hI hM20 _ hM2.symm e
    (by rw [hX, hum]; exact hmass2 e)
  rw [← hQ1] at hcond1
  rw [← hQ2] at hcond2
  obtain ⟨G1, hG1, hG1p⟩ := hcl1 F N L back (by omega) hS haθ hab hL.suffix hL.stop (Fin 3)
    (by rw [Fintype.card_fin, pow_one]; exact_mod_cast h3) (by rw [Fintype.card_fin]; simp) Q1 Q1
    (fun _ => M1) hcond1
  obtain ⟨G2, hG2, hG2p⟩ := hcl2 F N L back (by omega) hS haθ hab hL.suffix hL.stop (Fin 2)
    (by rw [Fintype.card_fin, pow_one]; exact_mod_cast (show 2 ≤ N by omega))
    (by rw [Fintype.card_fin]; simp) Q2 Q2 (fun _ => M2) hcond2
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp1
  have hG12 : SampleGood (a + 2) 1 (productLaw F.E.f (L.I.from' back) N) (G1 ∩ G2) := by
    have e3 : a + 2 + 1 = a + 3 := by ring
    exact tasm_sampleGood_inter (a + 2) hp1 _ _ _ (e3.symm ▸ hG1) (e3.symm ▸ hG2)
  have hGG : SampleGood (a + 1) 1 (productLaw F.E.f (L.I.from' back) N) (G1 ∩ G2 ∩ Gf) := by
    have e2 : a + 1 + 1 = a + 2 := by ring
    exact tasm_sampleGood_inter (a + 1) hp1 _ _ _ (e2.symm ▸ hG12) (e2.symm ▸ hGf)
  refine ⟨G1 ∩ G2 ∩ Gf, hGG, fun Z hZ S₀ _ _ => ?_⟩
  obtain ⟨O1, hO1, hcount1⟩ := hG1p Z hZ.1.1
  obtain ⟨O2, hO2, hcount2⟩ := hG2p Z hZ.1.2
  obtain ⟨Of, hOf, hdegf⟩ := hGfp Z hZ.2
  -- the slow partners
  obtain ⟨Pn, hPn⟩ : ∃ Pn : Fin N → Finset (Fin N), Pn = fun r =>
      Finset.univ.filter fun k => k ∉ Of ∧ k ≠ r ∧ (Z r, Z k) ∈ E₂ := ⟨_, rfl⟩
  have hPc : ∀ r, (Pn r).card ≤ 10 := fun r => by
    rw [hPn]; exact (hdegf r).le
  obtain ⟨O0, hO0⟩ : ∃ O0 : Finset (Fin N), O0 = O1 ∪ O2 ∪ Of := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin N), O = O0 ∪ O0.biUnion Pn := ⟨_, rfl⟩
  have hOcard : (O.card : ℝ) ≤ CC * logScale N ^ (mc1 + mc2 + 5 + 3 * m₀) * likelihoodScale N := by
    have h1 : O.card ≤ 11 * O0.card := by
      have h2 : (O0.biUnion Pn).card ≤ O0.card * 10 :=
        Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 10 fun r _ => hPc r)
      have h4 := Finset.card_union_le O0 (O0.biUnion Pn)
      rw [hO]; omega
    have h2 : O0.card ≤ O1.card + O2.card + Of.card := by
      rw [hO0]
      have h4 := Finset.card_union_le (O1 ∪ O2) Of
      have h5 := Finset.card_union_le O1 O2
      omega
    have h3' : (O.card : ℝ) ≤ 11 * ((O1.card : ℝ) + O2.card + Of.card) := by
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 11 h2)
    have hLm : ∀ k ≤ mc1 + mc2 + 5 + 3 * m₀, Real.log N ^ k ≤ logScale N ^ (mc1 + mc2 + 5 + 3 * m₀) :=
      fun k hk => (pow_le_pow_left₀ hlog0 hlogL k).trans (pow_le_pow_right₀ hL1 hk)
    obtain ⟨Lm, hLm'⟩ : ∃ Lm : ℝ, Lm = logScale N ^ (mc1 + mc2 + 5 + 3 * m₀) := ⟨_, rfl⟩
    have hLm1 : 1 ≤ Lm := hLm' ▸ one_le_pow₀ hL1
    have b1 : (O1.card : ℝ) ≤ Cc1 * Lm * likelihoodScale N :=
      hO1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLm' ▸ hLm mc1 (by omega)) hCc1.le) hp0)
    have b2 : (O2.card : ℝ) ≤ Cc2 * Lm * likelihoodScale N :=
      hO2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLm' ▸ hLm mc2 (by omega)) hCc2.le) hp0)
    have b3 : (Of.card : ℝ) ≤ Cfo * Lm * likelihoodScale N :=
      hOf.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCfo.le hLm1) hp0)
    rw [← hLm']
    have h0 : 0 ≤ 2 * B0 * Lm * likelihoodScale N :=
      mul_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hLm1)) hp0
    have e1 : CC * Lm * likelihoodScale N = 11 * (Cc1 * Lm * likelihoodScale N + Cc2 * Lm * likelihoodScale N +
        Cfo * Lm * likelihoodScale N) + 2 * B0 * Lm * likelihoodScale N := by rw [hCC]; ring
    rw [e1]
    linarith
  refine ⟨O, hOcard, fun S S' _ hSO hSS hCo Λ Λ₁ c hΛ _ z hz => ?_⟩
  have hSO0 : ∀ r ∈ S, r ∉ O0 := fun r hr h => hSO r hr (hO ▸ Finset.mem_union_left _ h)
  have hSOf : ∀ r ∈ S, r ∉ Of := fun r hr h => hSO0 r hr (hO0 ▸ Finset.mem_union_right _ h)
  have hsw : ∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi => hCo.speed _ (hSS hi)
  -- a slow endpoint has a slow partner outside `O0`
  have hslow : ∀ r ∈ S, SlowAt F L back Z S₀ r → ∃ l, l ≠ r ∧ l ∉ O0 ∧ (Z r, Z l) ∈ E₂ ∧
      ‖(Z r).2 - (Z l).2‖ ≤ 2 * um := by
    rintro r hr ⟨l, -, hlr, y, hy, hpr, hmax⟩
    have hyK : ∃ e < mks_K N, L.I.d * 2 ^ e ≤ y ∧ y ≤ L.I.d * 2 ^ (e + 1) := by
      unfold mks_K
      refine tasm_dyadic N h3 1 L.I.d y hd0 hy.1 (hy.2.trans ?_)
      rw [Real.rpow_one]
      have hD1 : scD N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      have h4 : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
      have h5 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        have e4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact e4.symm.le.trans (Real.rpow_le_rpow (by norm_num) h4 (by norm_num))
      have h6 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ L.I.d * N := by
        have e5 : L.I.d * N = (N : ℝ) ^ ((-390269 : ℝ) * eta + 1) := by
          rw [hdI, Real.rpow_add hN0, Real.rpow_one]
          unfold powScale
          push_cast
          rfl
        rw [e5]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
      linarith
    have h := mks_slow_E F L back (Z r) (Z l) y um (mks_K N) hd0 hh0 hu0.le hab hy.1 hyK hpr (hum ▸ hmax)
    have hE : (Z r, Z l) ∈ E₂ := by rw [hE₂]; exact h.1
    refine ⟨l, hlr, fun hl => ?_, hE, h.2⟩
    refine hSO r hr (hO ▸ Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hl, ?_⟩))
    rw [hPn]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hSOf r hr, hlr.symm, ?_⟩
    rw [hE₂]
    exact mks_E_symm F _ _ _ _ _ _ _ _ _ h.1
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  have hq0 : 0 ≤ 2 * (charge N / z') := by rw [hq]; positivity
  refine (tasm_sum_shell F L back Z κ hκ0.le (ypos F L back Z) z z' hz0 (Icc L.I.b L.T') hzz hz'z S
    (fun i j => ((((S.erase i).erase j).filter fun k => Marked' F L back Z i k ∧
      (SlowAt F L back Z S₀ i ∨ SlowAt F L back Z S₀ k)).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯, 𝒯 = tasm_tri S (Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T'))
      (fun i _ k => Marked' F L back Z i k ∧ (SlowAt F L back Z S₀ i ∨ SlowAt F L back Z S₀ k)) := ⟨_, rfl⟩
  have hsum : (∑ i ∈ S, ∑ j ∈ S.erase i, if Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') i j then
      ((((S.erase i).erase j).filter fun k => Marked' F L back Z i k ∧
        (SlowAt F L back Z S₀ i ∨ SlowAt F L back Z S₀ k)).card : ℝ) else 0) = (𝒯.card : ℝ) := by
    rw [h𝒯, ← tasm_card_triples]
    push_cast
    congr!
  refine (mul_le_mul_of_nonneg_left (le_of_eq (?_ : _ = (𝒯.card : ℝ))) hq0).trans ?_
  · rw [← hsum]
  -- the classes
  obtain ⟨V, hV⟩ : ∃ V : Fin 3 → (Fin N → Fin N → Fin N → Prop), V = fun e i j k => Marked' F L back Z i k ∧
      ‖(Z (if e = 0 then i else if e = 1 then i else j)).2 - (Z (if e = 0 then j else k)).2‖ ≤ 2 * um := ⟨_, rfl⟩
  obtain ⟨As, hAs⟩ : ∃ As : Fin 3 → Finset (Fin 3 → Fin N), As = fun e =>
      tasm_tri S (Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T')) (V e) := ⟨_, rfl⟩
  obtain ⟨Bs4, hBs⟩ : ∃ Bs4 : Fin 2 → Finset (Fin 4 → Fin N), Bs4 = fun e => Finset.univ.filter fun τ =>
      Function.Injective τ ∧ (τ 0 ∈ S ∧ τ 1 ∈ S ∧ τ 2 ∈ S) ∧ τ 3 ∉ O0 ∧
      Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Marked' F L back Z (τ 0) (τ 2) ∧
      (Z (τ (if e = 0 then 0 else 2)), Z (τ 3)) ∈ E₂ := ⟨_, rfl⟩
  have hcover : 𝒯 ⊆ Finset.univ.biUnion As ∪
      Finset.univ.biUnion (fun e => (Bs4 e).image fun τ => fun i : Fin 3 => τ i.castSucc) := by
    intro τ hτ
    rw [h𝒯] at hτ
    obtain ⟨hinj, hmem, hfine, hmk, hsl⟩ := tasm_mem_tri.1 hτ
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    have hA : ∀ e : Fin 3, ‖(Z (if e = 0 then τ 0 else if e = 1 then τ 0 else τ 1)).2 -
        (Z (if e = 0 then τ 1 else τ 2)).2‖ ≤ 2 * um → ∃ e ∈ Finset.univ, τ ∈ As e := by
      intro e he
      refine ⟨e, Finset.mem_univ _, ?_⟩
      rw [hAs]
      refine tasm_mem_tri.2 ⟨hinj, hmem, hfine, ?_⟩
      rw [hV]
      exact ⟨hmk, he⟩
    have hB : ∀ (e : Fin 2) (l : Fin N), l ≠ τ 0 → l ≠ τ 1 → l ≠ τ 2 → l ∉ O0 →
        (Z (τ (if e = 0 then 0 else 2)), Z l) ∈ E₂ →
        ∃ e ∈ Finset.univ, τ ∈ (Bs4 e).image fun τ => fun i : Fin 3 => τ i.castSucc := by
      intro e l l0 l1 l2 lO hE
      have c0 : (Fin.snoc τ l : Fin 4 → Fin N) 0 = τ 0 := Fin.snoc_castSucc (α := fun _ => Fin N) l τ 0
      have c1 : (Fin.snoc τ l : Fin 4 → Fin N) 1 = τ 1 := Fin.snoc_castSucc (α := fun _ => Fin N) l τ 1
      have c2 : (Fin.snoc τ l : Fin 4 → Fin N) 2 = τ 2 := Fin.snoc_castSucc (α := fun _ => Fin N) l τ 2
      have c3 : (Fin.snoc τ l : Fin 4 → Fin N) 3 = l := Fin.snoc_last (α := fun _ => Fin N) l τ
      refine ⟨e, Finset.mem_univ _, Finset.mem_image.2 ⟨Fin.snoc τ l, ?_, ?_⟩⟩
      swap
      · funext i; exact Fin.snoc_castSucc (α := fun _ => Fin N) l τ i
      rw [hBs]
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine Fin.snoc_injective_iff.2 ⟨hinj, ?_⟩
        rintro ⟨i, hi⟩
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        exacts [l0 hi.symm, l1 hi.symm, l2 hi.symm]
      · rw [c0, c1, c2]; exact ⟨hmem 0, hmem 1, hmem 2⟩
      · rw [c3]; exact lO
      · rw [c0, c1]; exact hfine
      · rw [c0, c2]; exact hmk
      · rw [c3]
        have : (Fin.snoc τ l : Fin 4 → Fin N) (if e = 0 then 0 else 2) = τ (if e = 0 then 0 else 2) := by
          split_ifs
          exacts [c0, c2]
        rw [this]; exact hE
    rcases hsl with hsl | hsl
    · obtain ⟨l, l0, lO, hE, hv⟩ := hslow _ (hmem 0) hsl
      by_cases l1 : l = τ 1
      · exact Or.inl (hA 0 (by simpa [l1] using hv))
      by_cases l2 : l = τ 2
      · exact Or.inl (hA 1 (by simpa [l2] using hv))
      exact Or.inr (hB 0 l l0 l1 l2 lO (by simpa using hE))
    · obtain ⟨l, l2, lO, hE, hv⟩ := hslow _ (hmem 2) hsl
      by_cases l0 : l = τ 0
      · refine Or.inl (hA 1 ?_)
        rw [l0, norm_sub_rev] at hv
        simpa using hv
      by_cases l1 : l = τ 1
      · refine Or.inl (hA 2 ?_)
        rw [l1, norm_sub_rev] at hv
        have h20 : (2 : Fin 3) ≠ 0 := by decide
        have h21 : (2 : Fin 3) ≠ 1 := by decide
        simpa [h20, h21] using hv
      refine Or.inr (hB 1 l l0 l1 l2 lO ?_)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simpa [h10] using hE
  -- degrees of the triples
  obtain ⟨D3, hD3⟩ : ∃ D3 : ℕ, D3 = 3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 := ⟨_, rfl⟩
  have hAc : ∀ e : Fin 3, ((As e).card : ℝ) ≤ Cc1 * ((z' / scRf N) ^ 2 * M1) * D3 := by
    intro e
    have hmemA : ∀ τ ∈ As e, Function.Injective τ ∧ (∀ i, τ i ∈ S) ∧
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧ V e (τ 0) (τ 1) (τ 2) := by
      intro τ hτ
      rw [hAs] at hτ
      exact tasm_mem_tri.1 hτ
    refine hcount1 e z' hz' (As e) (fun τ hτ i h => hSO0 _ ((hmemA τ hτ).2.1 i)
      (hO0 ▸ Finset.mem_union_left _ (Finset.mem_union_left _ h))) (fun τ hτ => ?_) D3 (fun v => ?_)
    · obtain ⟨hinj, hmem, hfine, hv⟩ := hmemA τ hτ
      rw [hV] at hv
      obtain ⟨⟨t, ht, hta, htb, hx⟩, hv⟩ := hv
      refine ⟨hinj, hfine, ?_⟩
      have h01 := norm_sub_le (Z (τ 0)).2 (Z (τ 1)).2
      have h02 := hsw _ (hmem 0)
      have h12 := hsw _ (hmem 1)
      rw [hQ1]
      unfold mks_Q1
      refine ⟨⟨h02, h12, ?_⟩, ?_, ?_⟩
      · by_cases he : e = 0
        · simpa [he] using hv
        · simp only [he, if_false]; linarith
      · exact ⟨h02, hsw _ (hmem 2), t, hwin t ht hta htb, hx⟩
      · by_cases he : e = 0
        · exact Or.inl he
        refine Or.inr ?_
        simp only [he, if_false] at hv
        split_ifs at hv ⊢ <;> exact hv
    · rw [hD3, hAs]
      exact (tasm_tri_degree F L back Z P Bs T pad Cf cf κ z' C₀ _ m₀ hS hL hκ0.le hρ hz'ρ hC₀.le hL1 S' hCo S hSS
        (V e) (fun i j k h => by
          rw [hV] at h
          obtain ⟨⟨t, ht, _, _, hx⟩, _⟩ := h
          exact ⟨t, ht, hx.trans (by linarith)⟩) v).1
  -- degrees of the four-label families
  obtain ⟨q4, hq4⟩ : ∃ q4 : ℕ, q4 = ⌈C₀ * logScale N ^ m₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨Ac, hAcdef⟩ : ∃ Ac : Fin N → Finset (Fin N), Ac = fun r =>
      if r ∈ S' then F.ccomp (L.I.from' back) Z 20 r else ∅ := ⟨_, rfl⟩
  have hAcc : ∀ r, (Ac r).card ≤ q4 := by
    intro r
    rw [hAcdef, hq4]
    simp only
    split_ifs with h
    · have := (hCo.comp r h).trans (Nat.le_ceil _)
      exact_mod_cast this
    · simp
  obtain ⟨D4, hD4⟩ : ∃ D4 : ℕ, D4 = ((q4 + 1) * (10 + 1)) * (q4 * q4 * 10) := ⟨_, rfl⟩
  have hBc : ∀ e : Fin 2, ((Bs4 e).card : ℝ) ≤ Cc2 * ((z' / scRf N) ^ 2 * M2) * D4 := by
    intro e
    have hmemB : ∀ τ ∈ Bs4 e, Function.Injective τ ∧ (τ 0 ∈ S ∧ τ 1 ∈ S ∧ τ 2 ∈ S) ∧ τ 3 ∉ O0 ∧
        Fine F L back Z (ypos F L back Z) κ z' (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Marked' F L back Z (τ 0) (τ 2) ∧
        (Z (τ (if e = 0 then 0 else 2)), Z (τ 3)) ∈ E₂ := by
      intro τ hτ
      rw [hBs] at hτ
      exact (Finset.mem_filter.1 hτ).2
    refine hcount2 e z' hz' (Bs4 e) (fun τ hτ i h => ?_) (fun τ hτ => ?_) D4 (fun v => ?_)
    · obtain ⟨-, hm, h3O, -⟩ := hmemB τ hτ
      have h2 : ∀ i : Fin 4, τ i ∉ O0 :=
        Fin.forall_fin_succ.2 ⟨hSO0 _ hm.1, Fin.forall_fin_succ.2 ⟨hSO0 _ hm.2.1,
          Fin.forall_fin_succ.2 ⟨hSO0 _ hm.2.2, Fin.forall_fin_succ.2 ⟨h3O, fun j => j.elim0⟩⟩⟩⟩
      exact h2 i (hO0 ▸ Finset.mem_union_left _ (Finset.mem_union_right _ h))
    · obtain ⟨hinj, hm, -, hfine, ⟨t, ht, hta, htb, hx⟩, hE⟩ := hmemB τ hτ
      refine ⟨hinj, hfine, ?_⟩
      have h01 := norm_sub_le (Z (τ 0)).2 (Z (τ 1)).2
      have h02 := hsw _ hm.1
      have h12 := hsw _ hm.2.1
      rw [hQ2]
      unfold mks_Q2
      refine ⟨⟨h02, h12, by linarith⟩, ?_, ?_⟩
      · exact ⟨h02, hsw _ hm.2.2, t, hwin t ht hta htb, hx⟩
      · rw [hE₂] at hE
        exact hE
    · rw [hD4]
      refine tasm_deg4 Ac Pn q4 10 (if e = 0 then 0 else 2) (by
        split_ifs
        exacts [Or.inl rfl, Or.inr rfl]) (Bs4 e) (fun τ hτ => ?_) hAcc hPc v
      obtain ⟨hinj, hm, h3O, hfine, ⟨t, ht, _, _, hx⟩, hE⟩ := hmemB τ hτ
      have hfa := tasm_fine_adj F L back Z P Bs T pad Cf cf κ z' _ hS hL hκ0.le hρ hz'ρ _ _ hfine
      have h02 : τ 0 ≠ τ 2 := fun h => absurd (hinj h) (by decide)
      have hadj : (F.cgraph (L.I.from' back) Z 20).Adj (τ 0) (τ 2) :=
        (SimpleGraph.fromRel_adj _ _ _).2 ⟨h02, Or.inl ⟨t, ht, hx.trans (by linarith)⟩⟩
      have hS0 := hSS hm.1
      have hS1 := hSS hm.2.1
      have hS2 := hSS hm.2.2
      have hcS : τ (if e = 0 then 0 else 2) ∈ S := by
        split_ifs
        exacts [hm.1, hm.2.2]
      have hc3 : τ 3 ≠ τ (if e = 0 then 0 else 2) := by
        intro h
        have := hinj h
        split_ifs at this <;> exact absurd this (by decide)
      have h3f : τ 3 ∉ Of := fun h => h3O (hO0 ▸ Finset.mem_union_right _ h)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hAcdef]; simp only [hS0, if_true]; exact hfa.1
      · rw [hAcdef]; simp only [hS1, if_true]; exact hfa.2
      · rw [hAcdef]; simp only [hS0, if_true]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.reachable⟩
      · rw [hAcdef]; simp only [hS2, if_true]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.reachable.symm⟩
      · rw [hPn]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3f, hc3, hE⟩
      · rw [hPn]
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hSOf _ hcS, hc3.symm, ?_⟩
        rw [hE₂] at hE ⊢
        exact mks_E_symm F _ _ _ _ _ _ _ _ _ hE
  have htot : (𝒯.card : ℝ) ≤ 3 * (Cc1 * ((z' / scRf N) ^ 2 * M1) * D3) +
      2 * (Cc2 * ((z' / scRf N) ^ 2 * M2) * D4) := by
    have h1 : 𝒯.card ≤ (∑ e, (As e).card) + ∑ e, (Bs4 e).card := by
      refine (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (add_le_add
        Finset.card_biUnion_le (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => Finset.card_image_le))))
    have h2 : (𝒯.card : ℝ) ≤ (∑ e, ((As e).card : ℝ)) + ∑ e, ((Bs4 e).card : ℝ) := by exact_mod_cast h1
    refine h2.trans (add_le_add ?_ ?_)
    · refine (Finset.sum_le_sum fun e _ => hAc e).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    · refine (Finset.sum_le_sum fun e _ => hBc e).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  refine (mul_le_mul_of_nonneg_left htot hq0).trans ?_
  have ht := mks_arith N q4 m₀ (mc1 + mc2 + 5 + 3 * m₀) Cc1 Cc2 A A' C₀ (scTau N) L.h' (scRf N) z' (scRho N) L.I.h
    L.I.d um X M1 M2 D3 D4 (logScale N) B0 Λ₁ (charge N) hN0 hq hCc1 hCc2 hA0 hA'0 hC₀ hτ hh'0 hR hz'0 hz'ρ hh0.le
    hu0.le hL1 hX hM1 hM2 (by rw [hD3, ← hq4]; push_cast; ring) (by rw [hD4]; push_cast; ring)
    (by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ C₀ * logScale N ^ m₀ from mul_nonneg hC₀.le (pow_nonneg hL0 _))).le
      have h2 : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hL1
      rw [hq4]; linarith) (by omega) (by omega) hB0
    (by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hL0 _)) hΛ
      rw [hCC]
      exact le_add_of_nonneg_left (by positivity))
  rw [hum] at ht
  exact ht

end ChaosF.Proofs
