module

public import ChaosF.Section4.Proofs.SttFf
public import ChaosF.Section4.Proofs.FdiffInnerTests
public import ChaosF.Section4.Proofs.FdiffPrune
public import ChaosF.Section4.Proofs.PairInnerScales

/-! # `signed_to_triple`, P7: the pruned targets and `stt_FarTest` -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open ChaosF ChaosF.S4

/-- The events of a step do not see the omissions. -/
lemma stt_ev_same {N : ℕ} (I J : Step N) (E : Env) (back : Bool) (C : ℝ) (m : ℕ) (Z : Config N)
    (ha : I.a = J.a) (hb : I.b = J.b) (hh : I.h = J.h) : stt_Ev E I back C m Z = stt_Ev E J back C m Z := by
  rcases I with ⟨a, b, h, d, o, P⟩
  rcases J with ⟨a', b', h', d', o', P'⟩
  dsimp only at ha hb hh
  subst a' b' h'
  unfold stt_Ev PrcPairAt PrcTripleAt stt_StarAt stt_nb stt_Rel Step.pr Step.pu Step.path Step.from'
  rfl

set_option maxHeartbeats 600000 in
/-- The events on every inner step and both launch directions. -/
theorem stt_ev_tests (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      Tested (N := N) E a 16 fun Z te => ∀ (R : Run N) (j : ℕ), j < nSteps (innerLen T N) te → ∀ back,
        stt_Ev E (R.inner E Z te j) back C m (Z ((R.inner E Z te j).from' back)) := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨1, le_rfl, 0, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C, hC, m, n₁, hev⟩ := stt_ev_event T pad Cf cf a ha
  obtain ⟨n₃, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge T
  obtain ⟨n₅, hpow⟩ := fdiff_poly_times_exp 16
  refine ⟨C, hC, m, max 3 (max n₁ (max n₃ (max n₄ n₅))), ?_⟩
  intro E hE hET N hN hN2
  have hN3 : 3 ≤ N := by omega
  have hTN : T ≤ (N : ℝ) := hn₄.trans (by exact_mod_cast (show n₄ ≤ N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlen.1
  let K := fdiffInnerGrid T N
  let J := fun k : (ℝ × ℕ) × Bool => fdiffCanon T N k.1.1 k.1.2
  let t := fun k : (ℝ × ℕ) × Bool => (J k).from' k.2
  have hJ (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : (J k).InTime T := by
    have hk' := mem_filter.mp hk
    have hte := fdiff_obs_inTime T hN2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    exact fdiff_canon_time T hlen0 hlen.2 _ hte _ hk'.2
  have hInner (k : (ℝ × ℕ) × Bool) : (J k).Inner := ⟨rfl, rfl⟩
  have htest (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : ∃ G : Set (Config N),
      SampleGood (a + 1) 1 (productLaw E.f (t k) N) G ∧ ∀ Z ∈ G, stt_Ev E (J k) k.2 C m Z :=
    hev E hE hET N (by omega) hN2 (J k) (hInner k) (hJ k hk) k.2
  let G := fun k => if hk : k ∈ K then Classical.choose (htest k hk) else univ
  have hG (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : SampleGood (a + 1) 1 (productLaw E.f (t k) N) (G k) := by
    unfold G
    rw [dif_pos hk]
    exact (Classical.choose_spec (htest k hk)).1
  have hG' (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) (Z : Config N) (hZ : Z ∈ G k) : stt_Ev E (J k) k.2 C m Z := by
    unfold G at hZ
    rw [dif_pos hk] at hZ
    exact (Classical.choose_spec (htest k hk)).2 Z hZ
  have htK (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : t k ∈ Icc 0 E.T :=
    hET.symm ▸ (price_step_ends (hJ k hk) k.2).1
  obtain ⟨S, G', hS, hGtest, hall⟩ := fdiff_test_lift E a K t G 16 (fdiff_inner_grid_card T N hN3 hT hTN hlen.1)
    (hpow N (by omega) hN2) htK hG
  refine ⟨S, G', hS, hGtest, ?_⟩
  intro te hte Z hZ hpass R j hj back
  have hte' : te ∈ obsMesh T N := hET ▸ hte
  let k := ((te, j), back)
  have hk : k ∈ K := fdiff_inner_grid_mem T hN2 hT hlen0 te hte' j hj back
  have ht' : t k ≤ te := by
    have hb : (J k).b ≤ te := min_le_right _ _
    have ha : (J k).a ≤ (J k).b := (hJ k hk).order
    cases back <;> simp [t, k, Step.from'] <;> linarith
  have hpass' := hall te hte Z hZ hpass k hk ht'
  have hgood := hG' k hk (Z (t k)) hpass'
  have heq : t k = (R.inner E Z te j).from' back := by
    unfold t J k
    rw [← hET]
    rfl
  rw [heq] at hgood
  have hEq := stt_ev_same (J k) (R.inner E Z te j) E back C m (Z ((R.inner E Z te j).from' back))
    (by unfold J k; rw [← hET]; rfl) (by unfold J k; rw [← hET]; rfl) rfl
  exact hEq ▸ hgood

/-- The scales of an inner step, for large `N`. -/
lemma stt_inner_nums (Cf : ℝ) (hCf : 0 < Cf) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    2 * logScale N ^ 2 * scH N ≤ 1 / 2 ∧ Cf * scH N ≤ 1 ∧ 0 < scH N ∧ dPlus (scH N) N ≤ scH N ∧ scD N ≤ scH N ∧
      Step.dFlat N ≤ scH N ∧ (N : ℝ) * scH N * Step.dFlat N ^ 2 ≤ 1 := by
  obtain ⟨n1, h1⟩ := prc_L_sq_h_small
  obtain ⟨n2, h2⟩ := pair_inner_scales Cf hCf
  refine ⟨max n1 n2, fun N hN hN2 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨hh, -, hCh, -⟩ := h2 N (le_of_max_le_right hN) hN2 (7 / 10) ⟨le_rfl, by norm_num⟩
  have hdF : 0 ≤ Step.dFlat N := by unfold Step.dFlat scd powScale; positivity
  have hdFp : Step.dFlat N ≤ dPlus (scH N) N := (prc_dFlat_le_scd hN1).trans (prc_scd_le_dPlus_scH hN1)
  have hdp := prc_dPlus_le_h hN1
  refine ⟨h1 N (le_of_max_le_left hN), hCh.trans (by norm_num), hh, hdp, ?_, hdFp.trans hdp, ?_⟩
  · unfold scD scH powScale
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · have h3 := pow_le_pow_left₀ hdF hdFp 2
    have h4 : (N : ℝ) * scH N * dPlus (scH N) N ^ 2 = 1 := by
      unfold dPlus
      have h0 : 0 < (N : ℝ) * scH N := mul_pos hn hh
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le,
        show (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      exact mul_inv_cancel₀ h0.ne'
    exact (mul_le_mul_of_nonneg_left h3 (mul_nonneg hn.le hh.le)).trans h4.le

set_option maxHeartbeats 400000 in
/-- The deterministic half: on the events, pruned targets carry the two far sums. -/
theorem stt_farPrune {N : ℕ} {E : Env} {I : Step N} {pad Cf cf Cp C Cl : ℝ} {m ml m₁ : ℕ} {χ : ℝ → ℝ}
    {Z : ℝ → Config N} (hE : E.Good pad Cf cf) (hN : 2 ≤ N) (hI : I.Inner) (hIt : I.InTime E.T) (hC : 1 ≤ C)
    (hnum : 2 * logScale N ^ 2 * scH N ≤ 1 / 2 ∧ Cf * scH N ≤ 1 ∧ 0 < scH N ∧ dPlus (scH N) N ≤ scH N ∧ scD N ≤ scH N ∧
      Step.dFlat N ≤ scH N ∧ (N : ℝ) * scH N * Step.dFlat N ^ 2 ≤ 1)
    (hdw : ∀ back, stt_Dwell E I back) (hCp : 0 < Cp)
    (hpack : ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Pos) (S : Finset (Fin N)) (d M : ℝ), 0 < d → 1 ≤ M →
      (∀ x : Pos, ((S.filter fun j => ‖X j - x‖ ≤ d).card : ℝ) ≤ M) → ∀ x : Pos,
        ∑ j ∈ S, (max d ‖x - X j‖ ^ 3)⁻¹ ≤ Cp * M * Real.log (2 * N) / d ^ 3)
    (hP : likelihoodScale N ≤ I.P)
    (hev : ∀ back, stt_Ev E I back C m (Z (I.from' back)))
    {S₀ S : Finset (Fin N)} (hl : InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S) :
    ∃ S₁ ⊆ S, I.IsList Z ((216 * Cp * (|Cl| + 1) + 1835008 * (20000 * (64 * C) * (C + 1)) +
          512 * (216 * Cp * (|Cl| + 1)) * (20000 * (64 * C) * (C + 1)) +
          8388608 * (65 * (64 * C) * (20000 * (64 * C) * (C + 1)) + 10 ^ 10 * C * (64 * C) ^ 2) + |Cl| + 1 +
          (m₁ : ℝ) * (4000000 * C)) * logScale N ^ (ml + 3 * m + 24)) m₁ S₁ ∧
        ∀ back, stt_FarPrices I E back ((216 * Cp * (|Cl| + 1) + 1835008 * (20000 * (64 * C) * (C + 1)) +
          512 * (216 * Cp * (|Cl| + 1)) * (20000 * (64 * C) * (C + 1)) +
          8388608 * (65 * (64 * C) * (20000 * (64 * C) * (C + 1)) + 10 ^ 10 * C * (64 * C) ^ 2) + |Cl| + 1 +
          (m₁ : ℝ) * (4000000 * C)) * logScale N ^ (ml + 3 * m + 24)) S₁ (Z (I.from' back)) := by
  classical
  obtain ⟨hsmall, hCh, hh0, hdp0, hD0, hdF0, hsm0⟩ := hnum
  set R0 : ℝ := 216 * Cp * (|Cl| + 1) with hR0d
  set Cn0 : ℝ := 20000 * (64 * C) * (C + 1) with hCn0d
  set Ct0 : ℝ := 65 * (64 * C) * Cn0 + 10 ^ 10 * C * (64 * C) ^ 2 with hCt0d
  set Cfin : ℝ := R0 + 1835008 * Cn0 + 512 * R0 * Cn0 + 8388608 * Ct0 + |Cl| + 1 + (m₁ : ℝ) * (4000000 * C) with hCfind
  have hR0 : 0 ≤ R0 := mul_nonneg (mul_nonneg (by norm_num) hCp.le) (by positivity)
  have hCn0 : 0 ≤ Cn0 := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hCt0 : 0 ≤ Ct0 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hCn0)
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _))
  have hm1 : 0 ≤ (m₁ : ℝ) * (4000000 * C) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hRC : 0 ≤ 512 * R0 * Cn0 := mul_nonneg (mul_nonneg (by norm_num) hR0) hCn0
  have hCl := abs_nonneg Cl
  have hL := prc_logScale_ge_one hN
  have hp : 1 ≤ likelihoodScale N :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hh : 0 < I.h := by rw [hI.1]; exact hh0
  have hsm : 2 * logScale N ^ 2 * I.h ≤ 1 / 2 := by rw [hI.1]; exact hsmall
  have hCh' : Cf * I.h ≤ 1 := by rw [hI.1]; exact hCh
  have hdp : dPlus I.h N ≤ I.h := by rw [hI.1]; exact hdp0
  have hD : scD N ≤ I.h := by rw [hI.1]; exact hD0
  have hdF : Step.dFlat N ≤ I.h := by rw [hI.1]; exact hdF0
  have hsml : (N : ℝ) * I.h * Step.dFlat N ^ 2 ≤ 1 := by rw [hI.1]; exact hsm0
  have hN1 : 1 ≤ N := by omega
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hε : E.ε N ≤ dPlus I.h N := by
    have h1 : E.ε N ≤ scd N := by
      unfold Env.ε coreRadius scd powScale
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by have := hE.beta.1; norm_num [eta]; linarith)
    rw [hI.1]
    exact h1.trans (prc_scd_le_dPlus_scH hN1)
  set L := logScale N with hLd
  set p := likelihoodScale N with hpd
  have hp0 : 0 ≤ p := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hC0 : 0 ≤ C := by linarith
  have hCLm : 1 ≤ C * L ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have hs : PrcCellScales E I :=
    { two_le := hN, h_pos := hh, h_small := hsm, eps_lower := prc_eps_ge hE hN1, order := hIt.order }
  -- the omitted labels of one direction
  have hbad (back : Bool) : ∃ B : Finset (Fin N), (B.card : ℝ) ≤ 2000000 * C * L ^ (m + 4) * p ∧
      ∀ S' : Finset (Fin N), (∀ i ∈ S', i ∉ B) → (∀ i ∈ S', ‖(Z (I.from' back) i).2‖ ≤ L ^ 2) →
        stt_Cells E I back (Z (I.from' back)) S' C (64 * (C * L ^ m)) m := by
    set X := Z (I.from' back) with hX
    obtain ⟨hpa, htr, Ds, hDs, hds⟩ := hev back
    obtain ⟨Dp, hDp, hdp'⟩ := prc_cell_pairs_bad_proof hs hC0 hpa
      (fun r u => (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) ≤ p) p (fun _ _ _ h => h)
    obtain ⟨Dt, hDt, hdt⟩ := prc_cell_triples_bad_proof hs hC0 htr (Step.dFlat N) hdF
      (fun r u r' u' => (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) ≤ p) p (fun _ _ _ _ _ _ h => h)
    rw [abs_of_nonneg hp0] at hDp hDt
    have hdeg := stt_deg_of (D := Ds) hs hC0 hds
    refine ⟨Ds ∪ Dp ∪ Dt, ?_, fun S' hS' hsl => ?_⟩
    · have h1 : ((Ds ∪ Dp ∪ Dt).card : ℝ) ≤ Ds.card + Dp.card + Dt.card := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hA : 0 ≤ C * L ^ (m + 4) * p := mul_nonneg (mul_nonneg hC0 (pow_nonneg hL0 _)) hp0
      have e1 : C * L ^ m * p ≤ C * L ^ (m + 4) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hC0) hp0
      have e2 : 16 * L ^ 2 * (C * L ^ m * (64 * p + p)) = 1040 * (C * L ^ (m + 2) * p) := by ring
      have e2' : C * L ^ (m + 2) * p ≤ C * L ^ (m + 4) * p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hC0) hp0
      have e3 : 256 * L ^ 4 * (C * L ^ m * (4096 * p + p)) = 1048832 * (C * L ^ (m + 4) * p) := by ring
      have e4 : 2000000 * C * L ^ (m + 4) * p = 2000000 * (C * L ^ (m + 4) * p) := by ring
      linarith
    · have hmemD (i : Fin N) (hi : i ∈ S') : i ∉ Ds ∧ i ∉ Dp ∧ i ∉ Dt := by
        have := hS' i hi
        rw [Finset.mem_union, Finset.mem_union, not_or, not_or] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      refine
        { hs := hs, hC := hC, hK := by linarith, pairs := hpa, triples := htr, flat := hdF, small := hsml, slow := hsl,
          deg := ⟨Ds, hdeg, fun i hi => (hmemD i hi).1⟩, bigP := ?_, bigT := ?_ }
      · intro i hi j hj hij hpr
        exact not_le.1 (hdp' i j (hmemD i hi).2.1 (hmemD j hj).2.1 hij (hsl i hi) (hsl j hj) hpr)
      · intro i hi j hj k hk hij hik hjk hpr hprk
        exact not_le.1 (hdt i j k (hmemD i hi).2.2 (hmemD j hj).2.2 (hmemD k hk).2.2 hij hik hjk
          (hsl i hi) (hsl j hj) (hsl k hk) hpr hprk)
  obtain ⟨B0, hB0, hc0⟩ := hbad false
  obtain ⟨B1, hB1, hc1⟩ := hbad true
  obtain ⟨S₁, hS₁, hav, hclosed, hbnd, hmiss⟩ := fdiff_prune_components I Z S (B0 ∪ B1) _ m₁ hl.target
  have hslow (back : Bool) (i : Fin N) (hi : i ∈ S₀) : ‖(Z (I.from' back) i).2‖ ≤ L ^ 2 :=
    (hl.prices back).1.speed i hi
  set M := ml + 3 * m + 24 with hM
  have hPow (k : ℕ) (hk : k ≤ M) : L ^ k ≤ L ^ M := pow_le_pow_right₀ hL hk
  have hLM : 0 ≤ L ^ M := pow_nonneg hL0 _
  set Λs : ℝ := (|Cl| + 1) * L ^ ml with hΛs
  have hΛs1 : 1 ≤ Λs := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hL)
  have hΛsl : Cl * L ^ ml ≤ Λs :=
    mul_le_mul_of_nonneg_right (by have := le_abs_self Cl; linarith) (pow_nonneg hL0 _)
  have hIP : 0 ≤ I.P := hp0.trans hP
  refine ⟨S₁, hS₁, ?_, fun back => ?_⟩
  · refine
      { closed := hclosed, avoid := hl.target.avoid.mono_left hS₁, bounded := hbnd,
        speed := fun i hi => hl.target.speed i (hS₁ hi), missing := hmiss.trans ?_ }
    have h1 : ((B0 ∪ B1).card : ℝ) ≤ 4000000 * C * L ^ (m + 4) * p := by
      have h0 : ((B0 ∪ B1).card : ℝ) ≤ B0.card + B1.card := by exact_mod_cast Finset.card_union_le _ _
      have e : 4000000 * C * L ^ (m + 4) * p = 2000000 * C * L ^ (m + 4) * p + 2000000 * C * L ^ (m + 4) * p := by ring
      linarith
    have h2 : (m₁ : ℝ) * (B0 ∪ B1).card ≤ (m₁ : ℝ) * (4000000 * C) * L ^ M * I.P := by
      refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans ?_
      have h3 := mul_le_mul (hPow (m + 4) (by omega)) hP hp0 hLM
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left h3 hm1).trans_eq (by ring))
    have h4 : Cl * L ^ ml * I.P ≤ (|Cl| + 1) * L ^ M * I.P :=
      mul_le_mul_of_nonneg_right (hΛsl.trans (mul_le_mul_of_nonneg_left (hPow ml (by omega)) (by linarith))) hIP
    have h5 : 0 ≤ (R0 + 1835008 * Cn0 + 512 * R0 * Cn0 + 8388608 * Ct0) * (L ^ M * I.P) :=
      mul_nonneg (by linarith) (mul_nonneg hLM hIP)
    have e : Cfin * L ^ M * I.P = (R0 + 1835008 * Cn0 + 512 * R0 * Cn0 + 8388608 * Ct0) * (L ^ M * I.P)
        + (|Cl| + 1) * L ^ M * I.P + (m₁ : ℝ) * (4000000 * C) * L ^ M * I.P := by rw [hCfind]; ring
    linarith
  · have hslowS (i : Fin N) (hi : i ∈ S₁) : ‖(Z (I.from' back) i).2‖ ≤ L ^ 2 := hslow back i (hl.sub (hS₁ hi))
    have hcells : stt_Cells E I back (Z (I.from' back)) S₁ C (64 * (C * L ^ m)) m := by
      cases back
      · exact hc0 S₁ (fun i hi h => hav i hi (mem_union_left _ h)) hslowS
      · exact hc1 S₁ (fun i hi h => hav i hi (mem_union_right _ h)) hslowS
    set X := Z (I.from' back) with hX
    set Rw : ℝ := 216 * Cp * Λs * L ^ 7 with hRwd
    have hRw : 0 ≤ Rw := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCp.le) (by linarith)) (pow_nonneg hL0 _)
    have hrow : ∀ i ∈ S₁, ∑ j ∈ (S₁.erase i).filter (fun j => I.h < I.pr E back (X i) (X j)),
        charge N / I.pr E back (X i) (X j) ^ 3 ≤ Rw := by
      intro i hi
      have hu : I.from' back ∈ Icc I.a I.b := stt_from_mem I hIt back
      exact stt_far_row hCp hpack hE hIt hh hN hCh' hD X S₀ (fun j hj => hslow back j hj) hL hΛs1
        (fun x => ((hl.source.ball _ hu x).1).trans hΛsl) (hl.sub (hS₁ hi)) (S₁.erase i)
        ((erase_subset _ _).trans (hS₁.trans hl.sub))
    have hRwb : Rw = R0 * L ^ (ml + 7) := by rw [hRwd, hΛs, hR0d, pow_add]; ring
    have hCn : stt_Cn N C (64 * (C * L ^ m)) m ≤ Cn0 * L ^ (2 * m) := by
      unfold stt_Cn
      rw [← hLd]
      have h1 : C * L ^ m + 1 ≤ (C + 1) * L ^ m := by
        have := one_le_pow₀ (n := m) hL
        linarith
      refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith)))).trans_eq ?_
      rw [hCn0d, two_mul, pow_add]; ring
    have hCn' : 0 ≤ stt_Cn N C (64 * (C * L ^ m)) m := stt_Cn_nonneg hcells
    have hCt : stt_Ct N C (64 * (C * L ^ m)) m ≤ Ct0 * L ^ (3 * m + 8) := by
      unfold stt_Ct
      rw [← hLd]
      have h1 : 65 * (64 * (C * L ^ m)) * stt_Cn N C (64 * (C * L ^ m)) m ≤
          65 * (64 * C) * Cn0 * L ^ (3 * m + 8) := by
        have h2 := mul_le_mul_of_nonneg_left hCn (show 0 ≤ 65 * (64 * (C * L ^ m)) from
          mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith)))
        refine h2.trans ?_
        have e : 65 * (64 * (C * L ^ m)) * (Cn0 * L ^ (2 * m)) = 65 * (64 * C) * Cn0 * L ^ (3 * m) := by
          rw [show 3 * m = m + 2 * m by ring, pow_add]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega))
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hCn0)
      have e : 10 ^ 10 * (C * L ^ m) * (64 * (C * L ^ m)) ^ 2 * L ^ 8 = 10 ^ 10 * C * (64 * C) ^ 2 * L ^ (3 * m + 8) := by
        rw [show 3 * m + 8 = m + m + m + 8 by ring]
        simp only [pow_add]; ring
      rw [e, hCt0d, add_mul]
      exact add_le_add h1 le_rfl
    have hCt' : 0 ≤ stt_Ct N C (64 * (C * L ^ m)) m := by
      unfold stt_Ct
      rw [← hLd]
      refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith))) hCn') ?_
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) (pow_nonneg hL0 _)
    refine stt_far_of_cells hE hIt hcells hε hdp (hdw back) hRw hrow ?_ ?_
    · rw [← hLd]
      have h1 : Rw ≤ R0 * L ^ M := hRwb.le.trans (mul_le_mul_of_nonneg_left (hPow _ (by omega)) hR0)
      have h2 : 1792 * L * (16 * L ^ 2 * (64 * stt_Cn N C (64 * (C * L ^ m)) m * L ^ 2)) ≤ 1835008 * Cn0 * L ^ M := by
        have h3 := mul_le_mul_of_nonneg_left hCn (show 0 ≤ 1835008 * L ^ 5 from mul_nonneg (by norm_num) (pow_nonneg hL0 _))
        refine le_trans (le_of_eq (by ring)) (h3.trans ?_)
        have e : 1835008 * L ^ 5 * (Cn0 * L ^ (2 * m)) = 1835008 * Cn0 * L ^ (2 * m + 5) := by rw [pow_add]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (hPow _ (by omega)) (mul_nonneg (by norm_num) hCn0)
      have h5 : 0 ≤ (512 * R0 * Cn0 + 8388608 * Ct0 + |Cl| + 1 + (m₁ : ℝ) * (4000000 * C)) * L ^ M :=
        mul_nonneg (by linarith) hLM
      have e : Cfin * L ^ M = R0 * L ^ M + 1835008 * Cn0 * L ^ M +
          (512 * R0 * Cn0 + 8388608 * Ct0 + |Cl| + 1 + (m₁ : ℝ) * (4000000 * C)) * L ^ M := by rw [hCfind]; ring
      linarith
    · rw [← hLd]
      have h1 : Rw * (16 * L ^ 2 * (32 * stt_Cn N C (64 * (C * L ^ m)) m * L ^ 6)) ≤ 512 * R0 * Cn0 * L ^ M := by
        have h2 := mul_le_mul_of_nonneg_left hCn (show 0 ≤ 512 * R0 * (L ^ (ml + 7) * L ^ 8) from
          mul_nonneg (mul_nonneg (by norm_num) hR0) (mul_nonneg (pow_nonneg hL0 _) (pow_nonneg hL0 _)))
        rw [hRwb]
        refine le_trans (le_of_eq (by ring)) (h2.trans ?_)
        have e : 512 * R0 * (L ^ (ml + 7) * L ^ 8) * (Cn0 * L ^ (2 * m)) = 512 * R0 * Cn0 * L ^ (ml + 7 + 8 + 2 * m) := by
          simp only [pow_add]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (hPow _ (by omega)) hRC
      have h3 : 16 * (256 * L ^ 4 * (2048 * stt_Ct N C (64 * (C * L ^ m)) m * L ^ 12)) ≤ 8388608 * Ct0 * L ^ M := by
        have h4 := mul_le_mul_of_nonneg_left hCt (show 0 ≤ 8388608 * L ^ 16 from mul_nonneg (by norm_num) (pow_nonneg hL0 _))
        refine le_trans (le_of_eq (by ring)) (h4.trans ?_)
        have e : 8388608 * L ^ 16 * (Ct0 * L ^ (3 * m + 8)) = 8388608 * Ct0 * L ^ (3 * m + 8 + 16) := by
          rw [pow_add _ (3 * m + 8)]; ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (hPow _ (by omega)) (mul_nonneg (by norm_num) hCt0)
      have h5 : 0 ≤ (R0 + 1835008 * Cn0 + |Cl| + 1 + (m₁ : ℝ) * (4000000 * C)) * L ^ M :=
        mul_nonneg (by linarith) hLM
      have e : Cfin * L ^ M = 512 * R0 * Cn0 * L ^ M + 8388608 * Ct0 * L ^ M +
          (R0 + 1835008 * Cn0 + |Cl| + 1 + (m₁ : ℝ) * (4000000 * C)) * L ^ M := by rw [hCfind]; ring
      linarith

/-- **P7**: the pruned targets carry the two far sums. -/
theorem stt_farTest (χ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : stt_FarTest χ T pad Cf cf r := by
  classical
  intro a ha Cl ml m₁
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, 0, fun E hE _ => (hCf hE.data.C_pos).elim⟩
  obtain ⟨C, hC, m, n₁, hev⟩ := stt_ev_tests T pad Cf cf a ha
  obtain ⟨n₂, hnum⟩ := stt_inner_nums Cf hCf
  obtain ⟨n₃, hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨Cp, hCp, hpack⟩ := packing_row_proof
  have hpos : 0 < 216 * Cp * (|Cl| + 1) + 1835008 * (20000 * (64 * C) * (C + 1)) +
          512 * (216 * Cp * (|Cl| + 1)) * (20000 * (64 * C) * (C + 1)) +
          8388608 * (65 * (64 * C) * (20000 * (64 * C) * (C + 1)) + 10 ^ 10 * C * (64 * C) ^ 2) + |Cl| + 1 +
          (m₁ : ℝ) * (4000000 * C) := by
    have hC0 : 0 < C := by linarith
    have := abs_nonneg Cl
    positivity
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨n₄, hpart⟩ := partition_lengths_proof T hT
  refine ⟨_, hpos, ml + 3 * m + 24, 16, max n₁ (max n₂ (max n₃ n₄)), ?_⟩
  intro E hE hET N hN hN2
  obtain ⟨S, G, hS, hG, hall⟩ := hev E hE hET N (le_of_max_le_left hN) hN2
  refine ⟨S, G, hS, hG, fun te hte Z hZ hpass R _ j hj => ?_⟩
  have hgood := hall te hte Z hZ hpass R j hj
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0 < scH N / 2).trans_le hlen.1
  have hte' : te ∈ obsMesh T N := hET ▸ hte
  have hcan : (fdiffCanon T N te j).InTime T :=
    fdiff_canon_time T hlen0 hlen.2 te (fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')) j hj
  intro I S₀ S' hl
  have hIi : I.Inner := ⟨rfl, rfl⟩
  have hIt : I.InTime E.T := by
    have e1 : I.a = (fdiffCanon T N te j).a := by rw [← hET]; rfl
    have e2 : I.b = (fdiffCanon T N te j).b := by rw [← hET]; rfl
    exact ⟨e1 ▸ hcan.start, by rw [e1, e2]; exact hcan.order, by rw [e2, hET]; exact hcan.stop,
      by rw [e1, e2, hIi.1]; exact hcan.length⟩
  have hdw : ∀ back, stt_Dwell E I back := fun back z z' hz hz' =>
    hdwell N (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hN))) hN2 I (Or.inl hIi) E hE hIt back z z' hz hz'
  exact stt_farPrune hE hN2 hIi hIt hC (hnum N (le_of_max_le_left (le_of_max_le_right hN)) hN2) hdw hCp hpack
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) hgood hl

end ChaosF.Proofs
