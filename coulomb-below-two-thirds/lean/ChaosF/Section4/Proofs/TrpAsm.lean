module
public import ChaosF.Section4.Proofs.TrpTop
public import ChaosF.Section4.Proofs.MissPath
public import ChaosF.Section4.Proofs.CappedMean

/-! # `triple_sum_test`: measurability of the ingredients and the assembly -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} {I : Step N} {E : Env} {pad Cf cf T CK : ℝ} {χ : ℝ → ℝ} {K : Pos → Pos} {g : Phase → Phase → ℝ}

theorem trp_clamp_mem (ht : I.InTime E.T) (back : Bool) (t : ℝ) :
    ro_cl (I.from' back) (I.to' back) t ∈ uIcc (I.from' back) (I.to' back) ∧
    ro_cl (I.from' back) (I.to' back) t ∈ Icc 0 E.T := by
  have h : ro_cl (I.from' back) (I.to' back) t ∈ uIcc (I.from' back) (I.to' back) :=
    ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  obtain ⟨_, _, he, _⟩ := price_step_ends ht back
  refine ⟨h, ?_⟩
  rw [he] at h
  exact ⟨ht.start.trans h.1, h.2.trans ht.stop⟩

theorem trpM_meas (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hχ : RadialCutoff χ) (back : Bool)
    (hg : Measurable (Function.uncurry g)) :
    Measurable fun x : ℝ × Phase × Phase => trpM I E χ K back g x.1 x.2.1 x.2.2 := by
  obtain ⟨ha, _, _, _⟩ := price_step_ends ht back
  have hφ := ro_joint hE.flow hE.data.pad_pos ha (price_step_ends ht back).2.1
  set k := ro_cl (I.from' back) (I.to' back) with hk
  have hkc : Continuous k := ro_cont _ _
  have hp1 : Continuous (fun x : ℝ × Phase × Phase => I.path E back (k x.1) x.2.1) :=
    hφ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hp2 : Continuous (fun x : ℝ × Phase × Phase => I.path E back (k x.1) x.2.2) :=
    hφ.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hsc : ∀ p : ℝ × Phase × Phase → Phase, Continuous p →
      Continuous (fun x => score E.f (k x.1) (p x)) := by
    intro p hp
    refine (RepulsiveChaos.tp_score_continuousOn hE.data.toRepulsive).comp_continuous
      (f := fun x : ℝ × Phase × Phase => (k x.1, p x))
      ((show Continuous fun x : ℝ × Phase × Phase => k x.1 from hkc.comp continuous_fst).prodMk hp) fun x => ⟨?_, trivial⟩
    exact RepulsiveChaos.stop_padded hE.data.toRepulsive (trp_clamp_mem ht back x.1).2
  have hdx : Continuous (fun x : ℝ × Phase × Phase =>
      (I.path E back (k x.1) x.2.1).1 - (I.path E back (k x.1) x.2.2).1) := hp1.fst.sub hp2.fst
  have hA : Measurable (fun x : ℝ × Phase × Phase => (g x.2.1 x.2.2 * (charge N *
      (1 - χ (‖(I.path E back (k x.1) x.2.1).1 - (I.path E back (k x.1) x.2.2).1‖ / trpRs E N))))) :=
    (hg.comp measurable_snd).mul (measurable_const.mul (measurable_const.sub
      (hχ.smooth.continuous.comp (hdx.norm.div_const _)).measurable))
  have hD : Measurable (fun x : ℝ × Phase × Phase =>
      fderiv ℝ K ((I.path E back (k x.1) x.2.1).1 - (I.path E back (k x.1) x.2.2).1)) :=
    (measurable_fderiv ℝ K).comp hdx.measurable
  have hS : Measurable (fun x : ℝ × Phase × Phase => innerSL ℝ
      (score E.f (k x.1) (I.path E back (k x.1) x.2.1) - score E.f (k x.1) (I.path E back (k x.1) x.2.2))) :=
    ((innerSL ℝ (E := Pos)).continuous.comp ((hsc _ hp1).sub (hsc _ hp2))).measurable
  exact hA.smul ((ContinuousLinearMap.compL ℝ Pos Pos ℝ).continuous₂.measurable2 hS hD)

theorem trpM_bounded (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hχ : RadialCutoff χ) (back : Bool)
    (hK : TrpKernel (E.ε N) CK K) (hC : 0 ≤ CK) (hε : 0 < E.ε N) (hε1 : E.ε N ≤ 1) (hr : 0 < trpRs E N)
    (hrε : trpRs E N ≤ E.ε N) (hg : ∀ z z', |g z z'| ≤ 1) :
    ∃ MB : ℝ, ∀ t z z', ‖trpM I E χ K back g t z z'‖ ≤ MB := by
  set B := CK * (E.ε N / trpRs E N) ^ sigmaStar * (E.ε N ^ 2)⁻¹ / trpRs E N with hB
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  refine ⟨charge N * ((2 * Cf) * B), fun t z z' => ?_⟩
  unfold trpM
  dsimp only
  set τ := ro_cl (I.from' back) (I.to' back) t
  set x := I.path E back τ z
  set y := I.path E back τ z'
  have hτ : τ ∈ paddedWindow E.T pad := RepulsiveChaos.stop_padded hE.data.toRepulsive (trp_clamp_mem ht back t).2
  have hs : ‖score E.f τ x - score E.f τ y‖ ≤ 2 * Cf := by
    refine (norm_sub_le _ _).trans ?_
    linarith [RepulsiveChaos.shell_score_norm_le hE.data.toRepulsive hτ x,
      RepulsiveChaos.shell_score_norm_le hE.data.toRepulsive hτ y]
  by_cases hx : ‖x.1 - y.1‖ ≤ trpRs E N
  · rw [hχ.inner _ ((div_le_one hr).2 hx)]
    simpa using mul_nonneg hq (mul_nonneg (mul_nonneg (by norm_num) hCf) hB0)
  have hx' : trpRs E N < ‖x.1 - y.1‖ := not_le.1 hx
  have hx0 : x.1 - y.1 ≠ 0 := norm_pos_iff.1 (hr.trans hx')
  have hD : ‖fderiv ℝ K (x.1 - y.1)‖ ≤ B :=
    ((trp_deriv hK hC hε hε1 hx0).1 _ hr hrε hx'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hr hx'.le)
  have hθ : |1 - χ (‖x.1 - y.1‖ / trpRs E N)| ≤ 1 := by
    have h := hχ.range (‖x.1 - y.1‖ / trpRs E N)
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hq]
  refine mul_le_mul ?_ ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ hD (norm_nonneg _)
    (by positivity))) (norm_nonneg _) hq
  · exact (mul_le_mul (hg z z') (mul_le_of_le_one_right hq hθ) (by positivity) zero_le_one).trans_eq (one_mul _)
  · rw [innerSL_apply_norm]; exact hs

/-- The position impulse of a bounded jointly measurable row, up to a clamped time. -/
theorem trp_impulse {α : Type*} [MeasurableSpace α] (Y : α → ℝ → Pos) (k : ℝ → ℝ) (hk : Continuous k) (f h M : ℝ)
    (hh : 0 < h) (hkf : ∀ t, |k t - f| ≤ h) (hY : Measurable fun p : α × ℝ => Y p.1 p.2) (hM : 0 ≤ M)
    (hb : ∀ z v, ‖Y z v‖ ≤ M) :
    Measurable (fun x : α × ℝ => (impulseVec h f (k x.2) (Y x.1)).1) ∧
    ∀ z t, ‖(impulseVec h f (k t) (Y z)).1‖ ≤ h * M := by
  have hYm : ∀ z, Measurable (Y z) := fun z => hY.comp measurable_prodMk_left
  have hYi : ∀ (z : α) (a b : ℝ), IntervalIntegrable (Y z) volume a b := fun z a b =>
    ig_ii (hYm z) (fun v _ => hb z v)
  unfold impulseVec
  dsimp only
  constructor
  swap
  · intro z t
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun v hv => ?_).trans ?_
    swap
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hkf t) hM
    have h1 : |(k t - v) / h| ≤ 1 := by
      rw [abs_div, abs_of_pos hh, div_le_one hh]
      exact (abs_sub_right_of_mem_uIcc (uIoc_subset_uIcc hv)).trans (hkf t)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul h1 (hb z v) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hfm : Measurable (Function.uncurry fun (t : ℝ) (z : α) => ∫ v in f..k t, ((k t - v) / h) • Y z v) := by
      refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
        (u := fun (t : ℝ) (z : α) => ∫ v in f..k t, ((k t - v) / h) • Y z v) (fun z => ?_) (fun t => ?_)).measurable
      · have hi2 : ∀ a b : ℝ, IntervalIntegrable (fun v => v • Y z v) volume a b := fun a b =>
          (hYi z a b).continuousOn_smul continuousOn_id
        have e : (fun t => ∫ v in f..k t, ((k t - v) / h) • Y z v) = fun t =>
            (k t / h) • (∫ v in f..k t, Y z v) - h⁻¹ • ∫ v in f..k t, v • Y z v := by
          funext t
          rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
            ← intervalIntegral.integral_sub]
          · refine intervalIntegral.integral_congr fun v _ => ?_
            rw [smul_smul, ← sub_smul]
            congr 1
            ring
          · exact (hYi z _ _).smul (k t / h)
          · exact (hi2 _ _).smul h⁻¹
        rw [e]
        have hc1 : Continuous fun t => ∫ v in f..k t, Y z v :=
          (intervalIntegral.continuous_primitive (hYi z) f).comp hk
        have hc2 : Continuous fun t => ∫ v in f..k t, v • Y z v :=
          (intervalIntegral.continuous_primitive hi2 f).comp hk
        exact ((hk.div_const _).smul hc1).sub (hc2.const_smul h⁻¹)
      · have e : (fun z => ∫ v in f..k t, ((k t - v) / h) • Y z v) = fun z =>
            (if f ≤ k t then (1 : ℝ) else -1) • ∫ v in uIoc f (k t), ((k t - v) / h) • Y z v := by
          funext z
          exact intervalIntegral.intervalIntegral_eq_integral_uIoc _ _ _ _
        rw [e]
        have hw : Measurable (fun x : α × ℝ => (k t - x.2) / h) :=
          (measurable_const.sub measurable_snd).div_const _
        exact ((hw.smul hY).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (uIoc f (k t)))).const_smul
          (if f ≤ k t then (1 : ℝ) else -1)
    exact hfm.comp measurable_swap

theorem trpP_meas (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hχ : RadialCutoff χ) (back : Bool)
    (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hR : 0 < Step.dFlat N) (hRN : (N : ℝ)⁻¹ ≤ Step.dFlat N)
    (he : 0 < E.ε N) (hh : 0 < I.h) (S : Finset (Fin N)) (i : Fin N) :
    Measurable (fun x : Config N × ℝ => trpP I E χ back S x.1 x.2 i) ∧
    ∀ Z t, ‖trpP I E χ back S Z t i‖ ≤ I.h * (N : ℝ) ^ 5 := by
  have hkf : ∀ t, |ro_cl (I.from' back) (I.to' back) t - I.from' back| ≤ I.h := by
    intro t
    have hct := (trp_clamp_mem ht back t).1
    obtain ⟨_, _, hu, hlen⟩ := price_step_ends ht back
    have hfm : I.from' back ∈ uIcc (I.from' back) (I.to' back) := left_mem_uIcc
    rw [hu] at hct hfm
    rw [abs_le]
    constructor <;> linarith [hct.1, hct.2, hfm.1, hfm.2, ht.length]
  exact trp_impulse (fun (Z : Config N) v => priceExtRow I E χ (Step.dFlat N) back S Z v i)
    (ro_cl (I.from' back) (I.to' back)) (ro_cont _ _) (I.from' back) I.h _ hh hkf
    (price_ext_row_meas I E hE ht χ hχ (Step.dFlat N) hR he back S i) (by positivity)
    (fun Z v => price_ext_row_bound I E hE ht hN hbig χ hχ _ hR hRN he back S Z i v)

theorem trpP_eq (ht : I.InTime E.T) (back : Bool) (S : Finset (Fin N)) (Z : Config N) (i : Fin N) {t : ℝ}
    (htm : t ∈ Ioc I.a I.b) :
    trpP I E χ back S Z t i = (I.extImp E χ (Step.dFlat N) back Z S t i).1 := by
  obtain ⟨_, _, hu, _⟩ := price_step_ends ht back
  have htm' : t ∈ uIcc (I.from' back) (I.to' back) := hu ▸ Ioc_subset_Icc_self htm
  unfold trpP Step.extImp impulseVec
  rw [ro_id htm']
  dsimp only
  refine intervalIntegral.integral_congr fun v hv => ?_
  have hv' : v ∈ uIcc (I.from' back) (I.to' back) := uIcc_subset_uIcc left_mem_uIcc htm' hv
  unfold priceExtRow
  dsimp only
  rw [ro_id hv']

theorem trp_Hform (ht : I.InTime E.T) (back : Bool) (z z' : Phase) (w : Pos) {t : ℝ} (htm : t ∈ Ioc I.a I.b) :
    g z z' * Step.Hform N E χ K (trpRs E N) t (I.path E back t z) (I.path E back t z') w =
      trpM I E χ K back g t z z' w := by
  obtain ⟨_, _, hu, _⟩ := price_step_ends ht back
  have htm' : t ∈ uIcc (I.from' back) (I.to' back) := hu ▸ Ioc_subset_Icc_self htm
  unfold trpM Step.Hform
  rw [ro_id htm']
  exact (by intro a b c d; ring : ∀ a b c d : ℝ, a * (b * (c * d)) = a * (b * c) * d) _ _ _ _

set_option maxHeartbeats 800000 in
/-- **Assembly**: the three estimates give `triple_sum_test`. -/
theorem triple_sum_test_of (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a)
    (hpass : TrpPassStmt χ T pad Cf cf (a + 3) (max CK 1))
    (hcen : TrpCentredStmt χ T pad Cf cf (a + 3) (max CK 1))
    (hmean : TrpMeanStmt χ T pad Cf cf (a + 3) (max CK 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Inner → I.InTime T → ∀ back, ∀ K : Pos → Pos, (∃ g : ℝ → ℝ, ∀ x, K x = g ‖x‖ • x) → ContDiffOn ℝ 2 K {x | x ≠ 0} → (∀ x, 2 < ‖x‖ → K x = 0) →
        (∀ x, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ CK * (if ‖x‖ ≤ E.ε N then E.ε N ^ (-3 : ℝ) * (E.ε N / ‖x‖) ^ (1 + sigmaStar) else ‖x‖ ^ (-3 : ℝ))) →
      ∀ g : Phase → Phase → ℝ, Measurable (Function.uncurry g) → (∀ z z', g z z' = g z' z) → (∀ z z', |g z z'| ≤ 1) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
          |I.tripleSum E χ K (E.ε N * powScale (-10350) N) (Step.dFlat N) back g Z S| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  obtain ⟨C1, hC1, m1, h1⟩ := hpass
  obtain ⟨C2, hC2, m2, h2⟩ := hcen
  obtain ⟨C3, hC3, m3, h3⟩ := hmean
  set C0 := C1 + C2 + C3 with hC0
  set m0 := max m1 (max m2 m3) with hm0
  refine ⟨C0, by positivity, m0, fun C' m' => ?_⟩
  obtain ⟨c1, hc1, N1, h1⟩ := h1 C' m'
  obtain ⟨c2, hc2, N2, h2⟩ := h2 C0 m0
  obtain ⟨c3, hc3, N3, h3⟩ := h3 C0 m0
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, fun E hE => (hCf hE.data.C_pos).elim⟩
  obtain ⟨n4, hcore⟩ := miss_core_small
  obtain ⟨n5, hn5⟩ := exists_nat_ge (32 + 2 * Cf)
  set c0 := min c1 (min c2 c3) with hc0
  have hc00 : 0 < c0 := lt_min hc1 (lt_min hc2 hc3)
  obtain ⟨n6, hn6⟩ := cap_small_power (c0 / 2) (1 / 3 : ℝ) (by positivity) (by norm_num)
  refine ⟨c0 / 2, by positivity, max N1 (max N2 (max N3 (max n4 (max n5 n6)))), ?_⟩
  intro E hE hT N hN hN2 I hI ht back K hKr hKs hK0 hKd g hgm hgs hgb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hker : TrpKernel (E.ε N) (max CK 1) K := by
    refine ⟨hKr, hKs, hK0, fun x hx => (hKd x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩
    have he : 0 ≤ E.ε N := Real.rpow_nonneg hN0.le _
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg he _) (Real.rpow_nonneg (div_nonneg he (norm_nonneg _)) _)
    · exact Real.rpow_nonneg (norm_nonneg _) _
  have H : TrpHyp I E T (max CK 1) K g := ⟨hI, ht, hker, hgm, hgs, hgb⟩
  have ht' : I.InTime E.T := hT.symm ▸ ht
  obtain ⟨G1, hG1, hZ1⟩ := h1 E hE hT N (by omega) hN2 I back K g H
  obtain ⟨G2, hG2, hZ2⟩ := h2 E hE hT N (by omega) hN2 I back K g H
  obtain ⟨G3, hG3, hZ3⟩ := h3 E hE hT N (by omega) hN2 I back K g H
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale; exact Real.one_le_rpow hN1 (by norm_num [eta])
  have hL : 1 ≤ logScale N := eib_L_ge_one hN2
  refine ⟨G1 ∩ G2 ∩ G3, ⟨(hG1.1.inter hG2.1).inter hG3.1, ?_⟩, fun Z hZ => ?_⟩
  · rw [Set.compl_inter, Set.compl_inter]
    refine (measure_union_le _ _).trans ((add_le_add ((measure_union_le _ _).trans (add_le_add hG1.2 hG2.2)) hG3.2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-(a + 3) * likelihoodScale N) =
        Real.exp (-a * likelihoodScale N) * Real.exp (-(3 * likelihoodScale N)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3' : Real.exp (-(3 * likelihoodScale N)) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by linarith) (Real.add_one_le_exp _))
    rw [e, one_mul]
    have := mul_le_mul_of_nonneg_left h3' (Real.exp_pos (-a * likelihoodScale N)).le
    linarith
  obtain ⟨D1, hD1, hb1⟩ := hZ1 Z hZ.1.1
  obtain ⟨D2, hD2, hb2⟩ := hZ2 Z hZ.1.2
  obtain ⟨D3, hD3, hb3⟩ := hZ3 Z hZ.2
  set D := D1 ∪ D2 ∪ D3 with hD
  have hcard : (D.card : ℝ) ≤ C0 * logScale N ^ m0 * likelihoodScale N := by
    have h : (D.card : ℝ) ≤ (D1.card : ℝ) + D2.card + D3.card := by
      have h' : D.card ≤ D1.card + D2.card + D3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      exact_mod_cast h'
    have hm : ∀ (C : ℝ) (m : ℕ), 0 ≤ C → m ≤ m0 →
        C * logScale N ^ m * likelihoodScale N ≤ C * logScale N ^ m0 * likelihoodScale N := fun C m hC hm =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hm) hC) (by positivity)
    have e1 := hD1.trans (hm C1 m1 hC1.le (le_max_left _ _))
    have e2 := hD2.trans (hm C2 m2 hC2.le ((le_max_left _ _).trans (le_max_right _ _)))
    have e3 := hD3.trans (hm C3 m3 hC3.le ((le_max_right _ _).trans (le_max_right _ _)))
    have e : C0 * logScale N ^ m0 * likelihoodScale N = C1 * logScale N ^ m0 * likelihoodScale N +
        C2 * logScale N ^ m0 * likelihoodScale N + C3 * logScale N ^ m0 * likelihoodScale N := by
      rw [hC0]; ring
    linarith
  refine ⟨D, hcard, fun S hS hSc => ?_⟩
  have hp := hb1 D (subset_union_left.trans subset_union_left) S hS hSc
  have hc := hb2 D (subset_union_right.trans subset_union_left) hcard
  have hm := hb3 D subset_union_right hcard
  -- the triple sum is the full sum over `S`, which splits over the list `Dᶜ`
  have hh : 0 < I.h := by rw [hI.1]; exact Real.rpow_pos_of_pos hN0 _
  have he : 0 < E.ε N := Real.rpow_pos_of_pos hN0 _
  have hε1 : E.ε N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith [hE.beta.1])
  have hr : 0 < trpRs E N := mul_pos he (Real.rpow_pos_of_pos hN0 _)
  have hrε : trpRs E N ≤ E.ε N := mul_le_of_le_one_right he.le
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta]))
  have hdF : Step.dFlat N = (N : ℝ) ^ (-(378559 * eta)) := by
    unfold Step.dFlat scd powScale
    rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
  have hR : 0 < Step.dFlat N := hdF ▸ Real.rpow_pos_of_pos hN0 _
  have hRN : (N : ℝ)⁻¹ ≤ Step.dFlat N := by
    rw [hdF, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
  have hbig : 32 + 2 * Cf ≤ (N : ℝ) := hn5.trans (by exact_mod_cast (show n5 ≤ N by omega))
  have htrip : I.tripleSum E χ K (E.ε N * powScale (-10350) N) (Step.dFlat N) back g Z S =
      trpFull I E χ K back g Z S := by
    unfold Step.tripleSum trpFull trpT trpNu
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht'.order]
    refine setIntegral_congr_fun measurableSet_Ioc fun t htm => ?_
    change g (Z i) (Z j) * Step.Hform N E χ K (trpRs E N) t (I.path E back t (Z i)) (I.path E back t (Z j)) _ = _
    rw [trp_Hform ht' back _ _ _ htm, trpP_eq ht' back _ _ _ htm]
  have hsplit : trpFull I E χ K back g Z Dᶜ =
      trpCentredSum I E χ K back g Z Dᶜ + trpMeanSum I E χ K back g Z Dᶜ := by
    obtain ⟨MB, hMB⟩ := trpM_bounded (g := g) hE ht' hχ back hker (le_trans zero_le_one (le_max_right _ _)) he hε1
      hr hrε hgb
    have hMm := trpM_meas (K := K) hE ht' hχ back hgm
    have ha' := (price_step_ends ht' back).1
    haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
      (RepulsiveChaos.markLaw_facts hE.data.toRepulsive _
        (RepulsiveChaos.stop_padded hE.data.toRepulsive ha')).1
    set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
    unfold trpFull trpCentredSum trpMeanSum trpT
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    obtain ⟨hPm, hPb⟩ := trpP_meas (χ := χ) hE ht' hχ back hN2 hbig hR hRN he hh ((univ.erase i).erase j) i
    have hPt : Measurable fun t => trpP I E χ back ((univ.erase i).erase j) Z t i :=
      hPm.comp measurable_prodMk_left
    have hM1 : Measurable fun t => trpM I E χ K back g t (Z i) (Z j) :=
      hMm.comp (show Measurable fun t : ℝ => (t, Z i, Z j) by fun_prop)
    have hD1 : Measurable fun t => trpD μ (trpM I E χ K back g) t (Z i) :=
      (trpD_meas (μ := μ) hMm).comp (show Measurable fun t : ℝ => (t, Z i) by fun_prop)
    have hint : ∀ (A : ℝ → Pos →L[ℝ] ℝ) (B : ℝ), Measurable A → (∀ t, ‖A t‖ ≤ B) →
        Integrable (fun t => A t (trpP I E χ back ((univ.erase i).erase j) Z t i)) (trpNu I) := by
      intro A B hA hAb
      refine Integrable.of_bound (isBoundedBilinearMap_apply.continuous.measurable2 hA hPt).aestronglyMeasurable
        (B * (I.h * (N : ℝ) ^ 5)) (ae_of_all _ fun t => ?_)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hAb t) (hPb _ _) (norm_nonneg _) ((norm_nonneg _).trans (hAb t)))
    have hDb : ∀ t, ‖trpD μ (trpM I E χ K back g) t (Z i)‖ ≤ MB := fun t => trpD_bound (μ := μ) hMB t (Z i)
    rw [← integral_add (hint (fun t => trpM I E χ K back g t (Z i) (Z j) - trpD μ (trpM I E χ K back g) t (Z i))
      (MB + MB) (hM1.sub hD1) fun t => (norm_sub_le _ _).trans (add_le_add (hMB _ _ _) (hDb t)))
      (hint (fun t => trpD μ (trpM I E χ K back g) t (Z i)) MB hD1 hDb)]
    congr 1
    funext t
    exact (congrArg (fun L : Pos →L[ℝ] ℝ => L (trpP I E χ back ((univ.erase i).erase j) Z t i))
      (sub_add_cancel (trpM I E χ K back g t (Z i) (Z j)) (trpD μ (trpM I E χ K back g) t (Z i)))).symm
  rw [htrip]
  have hXp : 0 ≤ likelihoodScale N * scH N :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hN0.le _)
  have hpow : ∀ c, c0 ≤ c → (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ (-c0) := fun c h =>
    Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg h)
  have hsmall : (N : ℝ) ^ (-(c0 / 2)) ≤ 1 / 3 := hn6 N (by omega)
  have h3c : 3 * (N : ℝ) ^ (-c0) ≤ (N : ℝ) ^ (-(c0 / 2)) := by
    have e : (N : ℝ) ^ (-c0) = (N : ℝ) ^ (-(c0 / 2)) * (N : ℝ) ^ (-(c0 / 2)) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have h0 : 0 ≤ (N : ℝ) ^ (-(c0 / 2)) := Real.rpow_nonneg hN0.le _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hsmall h0]
  have e1 := hp.trans (mul_le_mul_of_nonneg_right (hpow c1 (min_le_left _ _)) hXp)
  have e2 := hc.trans (mul_le_mul_of_nonneg_right (hpow c2 ((min_le_right _ _).trans (min_le_left _ _))) hXp)
  have e3 := hm.trans (mul_le_mul_of_nonneg_right (hpow c3 ((min_le_right _ _).trans (min_le_right _ _))) hXp)
  have htot : |trpFull I E χ K back g Z S| ≤ 3 * ((N : ℝ) ^ (-c0) * (likelihoodScale N * scH N)) := by
    have h := abs_sub_abs_le_abs_sub (trpFull I E χ K back g Z S) (trpFull I E χ K back g Z Dᶜ)
    have h' := abs_add_le (trpCentredSum I E χ K back g Z Dᶜ) (trpMeanSum I E χ K back g Z Dᶜ)
    rw [← hsplit] at h'
    linarith
  refine htot.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3c hXp

end ChaosF.Proofs
