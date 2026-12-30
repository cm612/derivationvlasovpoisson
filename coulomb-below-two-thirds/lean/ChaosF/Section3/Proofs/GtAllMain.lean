module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.GtAll
public import ChaosF.Section3.Proofs.GtMass
public import ChaosF.Section3.Proofs.GtGrid
public import ChaosF.Section3.Proofs.GtSpeed
public import ChaosF.Section3.Proofs.VisitCountsDisc

/-! # The main theorem `gg_all` (File 3 of the brief): the tests of all marks -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma gt_short_thr (N : ℕ) (hN : 1 ≤ N)
    (hc : (10000 : ℝ) ≤ (N : ℝ) ^ (2 * eUm - (ehs + eds))) :
    10000 * sc (ehs + eds) N ≤ sc eUm N ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have e1 : ((N : ℝ) ^ eUm) ^ 2 = (N : ℝ) ^ (2 * eUm) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  have e2 : (N : ℝ) ^ (2 * eUm) = (N : ℝ) ^ (2 * eUm - (ehs + eds)) * (N : ℝ) ^ (ehs + eds) := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have key : 10000 * (N : ℝ) ^ (ehs + eds) ≤ (N : ℝ) ^ (2 * eUm) := by
    rw [e2]
    exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hN0.le _)
  unfold sc
  rw [e1]
  exact key

lemma gg_all_pos (T pad Cf cf a : ℝ) (ha : 0 < a) (hpad : 0 < pad) (hcf : 0 < cf) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          ∀ O' : Finset (Fin N), O ⊆ O' → gg_AllTests φ t₀ Z C O' := by
  obtain ⟨Cg, N₀g, hgrid⟩ := gt_grid_valid T pad Cf cf hpad 8
  obtain ⟨C₁, hC₁, N₀m, hmass⟩ := gg_mass T pad Cf cf 17 (by norm_num)
  obtain ⟨N₀s, hsm⟩ := gt_speed_small cf (|Cf| * gt_Ik cf) hcf
    (mul_nonneg (abs_nonneg _) (gt_Ik_nonneg cf))
  set H : ℝ := min (pad / 8) (1 / (6 * max 1 Cf)) with hHdef
  have hHpos : 0 < H :=
    lt_min (by linarith) (div_pos one_pos (mul_pos (by norm_num)
      (lt_of_lt_of_le one_pos (le_max_left _ _))))
  obtain ⟨N₀H, hNH⟩ := gm_small_H H hHpos
  obtain ⟨N₀T, hT⟩ := sp_absorb 10000 (eWr - eh0) (by norm_num [eWr, eh0, eta])
  obtain ⟨N₀S, hSabs⟩ := sp_absorb 10000 (2 * eUm - (ehs + eds))
    (by norm_num [eUm, eU, eP, lStar, eh0, ehs, eds, eta])
  have hCb : (0 : ℝ) < 4 * (Cg : ℝ) + 4 := by positivity
  have hexp := Real.exp_pos 2
  have hA := gt_A_nonneg hC₁.le
  have hA2 := gt_A2_nonneg hC₁.le
  refine ⟨2 * a + 8 + Real.exp 2 + (4 * (Cg : ℝ) + 4) * 10 ^ 6, ?_,
    Real.exp 2 * (128 * (C₁ * 10 ^ 13)) + Real.exp 2 * (128 * (C₁ * 8000)) + (4 * (Cg : ℝ) + 4) + 2,
    ?_, N₀g + N₀m + N₀s + N₀H + N₀T + N₀S + 40 + 4, ?_⟩
  · have : 0 ≤ (4 * (Cg : ℝ) + 4) * 10 ^ 6 := by positivity
    linarith
  · have : 0 ≤ (4 * (Cg : ℝ) + 4) := by positivity
    linarith
  intro f hf φ hφ N hN hN2 t₀ ht₀
  have hNg : N₀g ≤ N := by omega
  have hNm : N₀m ≤ N := by omega
  have hNs : N₀s ≤ N := by omega
  have hNH' : N₀H ≤ N := by omega
  have hNT : N₀T ≤ N := by omega
  have hNS : N₀S ≤ N := by omega
  have hN40 : 40 ≤ N := by omega
  have hN4 : 4 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  -- the grid
  obtain ⟨Γ, Δ, hΓcard, -, hgrid'⟩ := hgrid f hf φ hφ N hNg t₀ ht₀
  have hGdom : ∀ g : GTest, ‖g.z.1‖ ≤ (N : ℝ) ^ 8 → ‖g.z.2‖ ≤ (N : ℝ) ^ 8 → 0 ≤ g.s → 0 ≤ g.l →
      g.s + g.l ≤ 3 * sc eH N → 1 / (N : ℝ) ^ 8 ≤ g.B → g.B ≤ g.U → g.U ≤ (N : ℝ) ^ 8 →
      ∃ g' ∈ Γ, 0 ≤ g'.s ∧ 0 ≤ g'.l ∧ 0 < g'.B ∧ g'.s + g'.l ≤ 3 * sc eH N ∧ g'.B ≤ 2 * g.B ∧
        g'.U ≤ 2 * g.U ∧ g'.B ≤ g'.U ∧ g'.l ≤ 2 * g.l + g.B / g.U ∧
        ∀ K : ℝ, 0 ≤ K → gS φ t₀ g K ⊆ gS φ t₀ g' (K + 1) := by
    intro g h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨g', hg', x1, x2, x3, x4, x5, x6, x7, x8, hK⟩ := hgrid' g h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨g', hg', x1, x2, x3, x4, x5, x6, x7, x8, fun K hK0 => (hK K hK0).1⟩
  -- the measure
  obtain ⟨hprob, hprodEq⟩ :=
    dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht₀)
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) := hprob
  have hprod := hprodEq N
  -- the mass bound on the grid
  have hΓm : ∀ g ∈ Γ, RepulsiveChaos.markLaw f t₀ (gS φ t₀ g 17) ≤
      ENNReal.ofReal (if GtOk N g then C₁ * gt_mq g else 1) := by
    intro g _
    by_cases hok : GtOk N g
    · rw [if_pos hok]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok
      refine (hmass f hf φ hφ N hNm hN2 t₀ ht₀ g h1 h2 h3 h4 h5).1.trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      unfold gt_mq
      ring
    · rw [if_neg hok, ENNReal.ofReal_one]
      exact prob_le_one
  -- the speed set
  have hspm := gt_speed_mass hf ht₀ N
  set qs : ℝ := |Cf| * gt_Ik cf * (Real.exp (-(cf / 2) * (logScale N) ^ 2) +
    Real.exp (-(cf / 2) * (N : ℝ))) with hqsdef
  have hqs0 : 0 ≤ qs := by
    rw [hqsdef]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (gt_Ik_nonneg cf)) (by positivity)
  have hNqs : (N : ℝ) * qs ≤ 1 := hsm N hNs hN2
  have hΓ : ((Γ.card : ℝ) + 1) * Real.exp (-((4 * (Cg : ℝ) + 4) * Real.log N) / 2) ≤ 1 :=
    gt_sum_one N Cg hN4 Γ.card hΓcard
  -- the abstract omission
  obtain ⟨G, hGm, hGprob, hGgood⟩ := gt_vc_main N hN2 (RepulsiveChaos.markLaw f t₀) φ t₀ Γ C₁
    (4 * (Cg : ℝ) + 4) qs (2 * (a + 2) * likelihoodScale N + 2) hC₁.le hCb hqs0 hΓ hΓm hspm
  have hL1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by linarith) (by norm_num [eta])
  have hL0 : 0 ≤ likelihoodScale N := by linarith
  have hε : (100315 * eta : ℝ) = 100315 / 1000000 := by norm_num [eta]
  have hlogL : Real.log N ≤ 10 ^ 6 * likelihoodScale N := by
    have h := Real.log_le_rpow_div (Nat.cast_nonneg N) (by norm_num [eta] : (0 : ℝ) < 100315 * eta)
    rw [hε] at h
    unfold likelihoodScale
    rw [hε]
    have hX : (0 : ℝ) ≤ (N : ℝ) ^ ((100315 : ℝ) / 1000000) :=
      Real.rpow_nonneg (Nat.cast_nonneg N) _
    refine h.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [hX]
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · rw [hprod, one_mul]
    refine hGprob.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith [mul_nonneg ha.le hL0]
  · intro Z hZ
    obtain ⟨O₀, hO₀card, hcnt, hspcnt⟩ := hGgood Z hZ
    set S' := (Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N) with hS'
    refine ⟨O₀ ∪ S', ?_, ?_⟩
    · have hU : ((O₀ ∪ S').card : ℝ) ≤ (O₀.card : ℝ) + (S'.card : ℝ) := by
        exact_mod_cast Finset.card_union_le _ _
      have hsp1 : Real.exp 2 * ((N : ℝ) * qs) ≤ Real.exp 2 := by
        have := mul_le_mul_of_nonneg_left hNqs (Real.exp_pos 2).le
        linarith
      have hcb := mul_le_mul_of_nonneg_left hlogL hCb.le
      nlinarith [mul_nonneg hexp.le (sub_nonneg.2 hL1), sub_nonneg.2 hL1, hcb, hsp1, hU,
        hO₀card, hspcnt]
    · intro O' hO'
      have hO₀ : O₀ ⊆ O' := Finset.subset_union_left.trans hO'
      have hdomG : ∀ g : GTest, GtBox N g → ∃ σ ∈ Γ, GtOk N σ ∧ gS φ t₀ g 16 ⊆ gS φ t₀ σ 17 ∧
          gt_mq σ ≤ 128 * gt_mq g :=
        fun g hg => gt_dom_of_grid φ t₀ Γ hGdom g hg
      have hor := gt_oracle_of φ t₀ Z O₀ Γ (4 * (Cg : ℝ) + 4) C₁ hC₁.le hN2 hcnt hdomG
      have hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N := by
        intro i hi
        have hi0 : i ∉ O₀ := fun h => hi (hO' (Finset.mem_union_left _ h))
        have hiS : i ∉ S' := fun h => hi (hO' (Finset.mem_union_right _ h))
        refine gt_speed_ok (fun hbad => hiS ?_)
        rw [hS']
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0, hbad⟩
      have hmx : 0 < max 1 Cf := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hK : max 1 Cf * (3 * H) ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left (min_le_right (pad / 8) (1 / (6 * max 1 Cf))) hmx.le
        have e : max 1 Cf * (1 / (6 * max 1 Cf)) = 1 / 6 := by
          field_simp
        rw [← hHdef] at h1
        nlinarith
      have hlip : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ z z' : Phase,
          ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖ := by
        intro u hu z z'
        have hsH : sc eH N ≤ H := hNH N hNH' hN1
        exact gg_ref_lip T pad Cf cf f hf φ hφ t₀ ht₀ H (min_le_left _ _) hK u hu.1
          (by linarith [hu.2]) z z'
      have hTN : (10000 : ℝ) ≤ (N : ℝ) ^ (eWr - eh0) := hT N hNT
      have hSN := gt_short_thr N hN1 (hSabs N hNS)
      exact gg_fields φ t₀ Z O₀ O' C₁ (4 * (Cg : ℝ) + 4) hC₁.le hCb.le hN40 hO₀ hor hsp hTN hSN hlip

theorem gg_all (T pad Cf cf a : ℝ) (ha : 0 < a) : ∃ Ca : ℝ, 0 < Ca ∧ ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          ∀ O' : Finset (Fin N), O ⊆ O' → gg_AllTests φ t₀ Z C O' := by
  by_cases hp : 0 < pad ∧ 0 < cf
  · exact gg_all_pos T pad Cf cf a ha hp.1 hp.2
  · exact ⟨1, one_pos, 1, one_pos, 0, fun f hf => (hp ⟨hf.pad_pos, hf.c_pos⟩).elim⟩

end ChaosF.Proofs
