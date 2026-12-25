module

public import ChaosF.Section4.Proofs.SttFe
public import ChaosF.Section4.Proofs.PrcFin
public import ChaosF.Section4.Proofs.PrcDeg
public import ChaosF.Section4.Proofs.PrcCovC
public import ChaosF.Section4.Proofs.PrcInnerB

/-! # `signed_to_triple`, P7 (sixth part): the random events on one step -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF ChaosF.S4

/-- **The event of the far tests** on one step and one direction: covering of pairs and triples, and of stars. -/
def stt_Ev {N : ℕ} (E : Env) (I : Step N) (back : Bool) (C : ℝ) (m : ℕ) (Z : Config N) : Prop :=
  PrcPairAt E I back Z C m ∧ PrcTripleAt E I back Z C m ∧ stt_StarAt E I back Z C m

lemma stt_pairAt_mono {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C C' : ℝ} {m m' : ℕ}
    (hC : 0 ≤ C') (hCC : C' ≤ C) (hm : m' ≤ m) (hL : 1 ≤ logScale N) (hh : 0 ≤ I.h) (h : PrcPairAt E I back Z C' m') :
    PrcPairAt E I back Z C m := by
  intro r u h1 h2 h3 h4
  obtain ⟨O, hO, hc⟩ := h r u h1 h2 h3 h4
  refine ⟨O, hO.trans (mul_le_mul_of_nonneg_right (mul_le_mul hCC (pow_le_pow_right₀ hL hm)
    (pow_nonneg (by linarith) _) (hC.trans hCC)) ?_), hc⟩
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hh (sq_nonneg _))
    (by positivity))) hp

lemma stt_tripleAt_mono {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C C' : ℝ} {m m' : ℕ}
    (hC : 0 ≤ C') (hCC : C' ≤ C) (hm : m' ≤ m) (hL : 1 ≤ logScale N) (hh : 0 ≤ I.h) (h : PrcTripleAt E I back Z C' m') :
    PrcTripleAt E I back Z C m := by
  intro r u r' u' h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨O, hO, hc⟩ := h r u r' u' h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨O, hO.trans (mul_le_mul_of_nonneg_right (mul_le_mul hCC (pow_le_pow_right₀ hL hm)
    (pow_nonneg (by linarith) _) (hC.trans hCC)) ?_), hc⟩
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  refine add_nonneg (mul_nonneg (by positivity) (mul_nonneg ?_ ?_)) hp
  all_goals exact mul_nonneg (mul_nonneg hh (sq_nonneg _)) (by positivity)

/-- **The star event** of one step. -/
theorem stt_star_event (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, stt_StarAt E I back Z C m := by
  obtain ⟨Cp, hCp, mp, N₁, hpair⟩ := prc_pair_prob_proof T pad Cf cf
  obtain ⟨N₂, hexp⟩ := prc_exp_poly 8
  refine ⟨Real.exp 2 * Cp + 5 + 128 * (a + 2), by positivity, mp + 2, max N₁ N₂, ?_⟩
  intro E hE hET N hN hN2 I hI hIt back
  subst hET
  have hL := prc_logScale_ge_one hN2
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  set L := logScale N with hLd
  set p := likelihoodScale N with hpd
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  have hprob : IsProbabilityMeasure μ := prc_prob_one hE I hIt back
  have hlog : Real.log N ≤ L := by
    rw [hLd]; unfold logScale
    have : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact Real.log_le_log this (by linarith)
  set 𝒢 := range (prcGrid N) ×ˢ range (prcGrid N) with h𝒢
  set R := fun c : ℕ × ℕ => prcR (E.ε N) c.1 with hR
  set U := fun c : ℕ × ℕ => prcU (E.ε N) I.h c.1 c.2 with hU
  set A := fun c : ℕ × ℕ => {w : Phase × Phase | ‖w.1.2‖ ≤ L ^ 2 ∧ ‖w.2.2‖ ≤ L ^ 2 ∧ I.pr E back w.1 w.2 ≤ R c ∧
    I.pu E back w.1 w.2 ≤ U c} with hA
  
  have hcell (c : ℕ × ℕ) : ∃ G : Set (Config N), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 2) * p)) ∧
      ∀ Z ∈ G, prcHyp (E.ε N) I.h L c.1 c.2 → ∃ O : Finset (Fin N), (O.card : ℝ) ≤ 8 * (a + 2) * p ∧
        ∀ i ∉ O, ((univ.filter fun j => j ∉ O ∧ j ≠ i ∧ (Z i, Z j) ∈ A c).card : ℝ) ≤
          Real.exp 2 * ((N : ℝ) * (Cp * L ^ mp * (I.h * R c ^ 2 * U c ^ 4))) + 5 * L := by
    by_cases hc : prcHyp (E.ε N) I.h L c.1 c.2
    swap
    · exact ⟨univ, MeasurableSet.univ, by simp, fun _ _ h => (hc h).elim⟩
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have hh : 0 ≤ I.h := by
      rcases hI with h | h | h
      · rw [h.1]; unfold scH powScale; positivity
      · rw [h.1]; unfold sch1 powScale; positivity
      · rw [h.1]; unfold powScale; positivity
    have hAm : MeasurableSet (A c) := by
      have h1 : Measurable fun w : Phase × Phase => ‖w.1.2‖ :=
        (by fun_prop : Continuous fun w : Phase × Phase => ‖w.1.2‖).measurable
      exact (measurableSet_le h1 measurable_const).inter (prc_pair_set_meas hE I hIt back _ _ _)
    have hπ0 : 0 ≤ Cp * L ^ mp * (I.h * R c ^ 2 * U c ^ 4) :=
      mul_nonneg (mul_nonneg hCp.le (pow_nonneg (by linarith) _))
        (mul_nonneg (mul_nonneg hh (sq_nonneg _)) (by positivity))
    have hsec (z : Phase) : μ (Prod.mk z ⁻¹' A c) ≤ ENNReal.ofReal (Cp * L ^ mp * (I.h * R c ^ 2 * U c ^ 4)) := by
      by_cases hz : ‖z.2‖ ≤ L ^ 2
      · refine le_trans (measure_mono fun z' hz' => ?_)
          (hpair E hE rfl N (le_of_max_le_left hN) hN2 I hI hIt back z hz (R c) (U c) c1 c2 c3 c4)
        exact hz'.2
      · have : Prod.mk z ⁻¹' A c = ∅ := eq_empty_of_forall_notMem fun z' hz' => hz hz'.1
        rw [this, measure_empty]; exact zero_le
    obtain ⟨G, hG, hm, hO⟩ := stt_star_cell μ (N := N) (by omega) (A c) hAm _ hπ0 hsec ha hp hL hlog
    refine ⟨G, hG, hm, fun Z hZ _ => ?_⟩
    obtain ⟨O, h1, h2⟩ := hO Z hZ
    exact ⟨O, h1, fun i hi => by convert h2 i hi⟩
  choose G hGm hGμ hGO using hcell
  have hg : (𝒢.card : ℝ) ≤ 16 * L ^ 2 := by
    have h1 := prc_grid_le hL
    have h0 : (0:ℝ) ≤ prcGrid N := Nat.cast_nonneg _
    rw [h𝒢, card_product, card_range]
    push_cast
    nlinarith
  have hbig : 16 * L ^ 2 ≤ Real.exp p := by
    have h1 := hexp N (le_of_max_le_right hN) hN2
    have h2 := prc_log_le (N := N) (by omega)
    rw [← hLd] at h2
    have hn : (2:ℝ) ≤ N := by exact_mod_cast hN2
    have h3 := pow_le_pow_left₀ (by linarith) h2 2
    have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hn 6
    refine le_trans ?_ h1
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (N:ℝ))
    have e : (N:ℝ)^6 * (N:ℝ)^2 = (N:ℝ)^8 := by ring
    norm_num at h5
    nlinarith [sq_nonneg (N:ℝ)]
  refine ⟨⋂ c ∈ 𝒢, G c, ⟨?_, ?_⟩, ?_⟩
  · exact MeasurableSet.biInter 𝒢.countable_toSet fun c _ => hGm c
  · have hpl : productLaw E.f (I.from' back) N = Measure.pi (fun _ : Fin N => μ) := rfl
    rw [hpl, compl_iInter₂, one_mul]
    refine (measure_biUnion_finset_le 𝒢 _).trans ((sum_le_sum fun c _ => hGμ c).trans ?_)
    rw [sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_right (hg.trans hbig) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  · intro Z hZ
    have hZc (c : ℕ × ℕ) (hc : c ∈ 𝒢) : Z ∈ G c := mem_iInter₂.1 hZ c hc
    have hO (c : ℕ × ℕ) : ∃ O : Finset (Fin N), (O.card : ℝ) ≤ 8 * (a + 2) * p ∧
        (c ∈ 𝒢 → prcHyp (E.ε N) I.h L c.1 c.2 →
        ∀ i ∉ O, ((univ.filter fun j => j ∉ O ∧ j ≠ i ∧ (Z i, Z j) ∈ A c).card : ℝ) ≤
          Real.exp 2 * ((N : ℝ) * (Cp * L ^ mp * (I.h * R c ^ 2 * U c ^ 4))) + 5 * L) := by
      by_cases h : c ∈ 𝒢 ∧ prcHyp (E.ε N) I.h L c.1 c.2
      · obtain ⟨O, h1, h2⟩ := hGO c Z (hZc c h.1) h.2
        exact ⟨O, h1, fun _ _ => h2⟩
      · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
    choose O hOc hOd using hO
    set C := Real.exp 2 * Cp + 5 + 128 * (a + 2) with hC
    have hp0 : 0 ≤ p := by linarith
    have hLm : L ^ 2 ≤ L ^ (mp + 2) := pow_le_pow_right₀ hL (by omega)
    have hLm1 : L ≤ L ^ (mp + 2) := le_self_pow₀ hL (by omega)
    refine ⟨𝒢.biUnion O, ?_, fun α hα β hβ hyp i hi hsl => ?_⟩
    · have h1 : ((𝒢.biUnion O).card : ℝ) ≤ ∑ c ∈ 𝒢, ((O c).card : ℝ) := by exact_mod_cast card_biUnion_le
      refine h1.trans ((sum_le_card_nsmul 𝒢 _ _ fun c _ => hOc c).trans ?_)
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hg (mul_nonneg (by linarith) hp0)).trans ?_
      have h2 : 128 * (a + 2) ≤ C := by
        have : 0 ≤ Real.exp 2 * Cp := by positivity
        linarith
      have h3 := mul_le_mul h2 hLm (sq_nonneg _) (show 0 ≤ C by positivity)
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right h3 hp0)
    · set c : ℕ × ℕ := (α, β) with hc
      have hc𝒢 : c ∈ 𝒢 := mem_product.2 ⟨mem_range.2 hα, mem_range.2 hβ⟩
      have hiO : i ∉ O c := fun h => hi (mem_biUnion.2 ⟨c, hc𝒢, h⟩)
      have h1 := hOd c hc𝒢 hyp i hiO
      have h2 : (stt_nb E I back Z (𝒢.biUnion O) (prcR (E.ε N) α) (prcU (E.ε N) I.h α β) i) ⊆
          univ.filter fun j => j ∉ O c ∧ j ≠ i ∧ (Z i, Z j) ∈ A c := by
        intro j hj
        obtain ⟨-, hjD, hij, s1, s2, q1, q2⟩ := mem_filter.1 hj
        exact mem_filter.2 ⟨mem_univ _, fun h => hjD (mem_biUnion.2 ⟨c, hc𝒢, h⟩), hij.symm, s1, s2, q1, q2⟩
      refine (Nat.cast_le.2 (Finset.card_le_card h2)).trans (h1.trans ?_)
      have hh : 0 ≤ I.h := by
        obtain ⟨c1, _, c3, _⟩ := hyp
        rcases hI with h | h | h
        · rw [h.1]; unfold scH powScale; positivity
        · rw [h.1]; unfold sch1 powScale; positivity
        · rw [h.1]; unfold powScale; positivity
      change Real.exp 2 * ((N : ℝ) * (Cp * L ^ mp * (I.h * R c ^ 2 * U c ^ 4))) + 5 * L ≤
        C * L ^ (mp + 2) * ((N : ℝ) * (I.h * R c ^ 2 * U c ^ 4) + 1)
      set Y := (N : ℝ) * (I.h * R c ^ 2 * U c ^ 4) with hY
      have hY0 : 0 ≤ Y := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hh (sq_nonneg _)) (by positivity))
      have e : Real.exp 2 * ((N : ℝ) * (Cp * L ^ mp * (I.h * R c ^ 2 * U c ^ 4))) = (Real.exp 2 * Cp) * L ^ mp * Y := by
        rw [hY]; ring
      rw [e, mul_add, mul_one]
      have h3 : Real.exp 2 * Cp ≤ C := by linarith
      have h4 : 5 ≤ C := by
        have : 0 ≤ Real.exp 2 * Cp := by positivity
        linarith
      refine add_le_add ?_ (mul_le_mul h4 hLm1 (by linarith) (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul h3 (pow_le_pow_right₀ hL (by omega))
        (pow_nonneg (by linarith) _) (by positivity)) hY0

/-- The three events of one step and one direction. -/
theorem stt_ev_event (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Inner → I.InTime T → ∀ back : Bool,
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, stt_Ev E I back C m Z := by
  obtain ⟨C1, hC1, m1, n1, h1⟩ := prc_pairCover T pad Cf cf (a + 3) (by linarith)
  obtain ⟨C2, hC2, m2, n2, h2⟩ := prc_tripleCover T pad Cf cf (a + 3) (by linarith)
  obtain ⟨C3, hC3, m3, n3, h3⟩ := stt_star_event T pad Cf cf (a + 3) (by linarith)
  obtain ⟨n4, h4⟩ := prc_exp_poly 2
  refine ⟨C1 + C2 + C3 + 1, by linarith, m1 + m2 + m3, max n1 (max n2 (max n3 n4)), ?_⟩
  intro E hE hET N hN hN2 I hI hIt back
  have hIs : I.Scales := Or.inl hI
  have hL := prc_logScale_ge_one hN2
  have hh : 0 ≤ I.h := by rw [hI.1]; unfold scH powScale; positivity
  obtain ⟨G1, g1, e1⟩ := h1 E hE hET N (by omega) hN2 I hIs hIt back
  obtain ⟨G2, g2, e2⟩ := h2 E hE hET N (by omega) hN2 I hIs hIt back
  obtain ⟨G3, g3, e3⟩ := h3 E hE hET N (by omega) hN2 I hIs hIt back
  refine ⟨G1 ∩ G2 ∩ G3, ?_, fun Z hZ => ?_⟩
  · have g := prc_sg_inter (prc_sg_inter g1 g2 (by norm_num) (by norm_num)) g3 (by norm_num) (by norm_num)
    have h3e : (1 + 1 + 1 : ℝ) ≤ Real.exp (likelihoodScale N) := by
      refine le_trans ?_ (h4 N (by omega) hN2)
      have : (2:ℝ) ≤ N := by exact_mod_cast hN2
      nlinarith
    exact prc_sg_weaken g (by linarith) h3e
  refine ⟨stt_pairAt_mono hC1.le (by linarith) (by omega) hL hh (e1 Z hZ.1.1),
    stt_tripleAt_mono hC2.le (by linarith) (by omega) hL hh (e2 Z hZ.1.2), ?_⟩
  obtain ⟨D, hD, hd⟩ := e3 Z hZ.2
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hmono : C3 * logScale N ^ m3 ≤ (C1 + C2 + C3 + 1) * logScale N ^ (m1 + m2 + m3) :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hL (by omega)) (pow_nonneg (by linarith) _) (by linarith)
  refine ⟨D, hD.trans (mul_le_mul_of_nonneg_right hmono hp), fun α hα β hβ hyp i hi hsl => ?_⟩
  refine (hd α hα β hβ hyp i hi hsl).trans (mul_le_mul_of_nonneg_right hmono ?_)
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hh (sq_nonneg _)) (by positivity)))
    zero_le_one

end ChaosF.Proofs
