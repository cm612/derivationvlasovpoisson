module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.GtMarksField
public import ChaosF.Section3.Proofs.GtAllMain

/-! # The theorem `gg_marks` (File 4 of the brief): the field `marks` for all grid tests -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma gmk_gm_Cb_nonneg (Cf cf : ℝ) (hCf : 0 ≤ Cf) : 0 ≤ gm_Cb Cf cf := by
  unfold gm_Cb
  have a1 : 0 ≤ Cf * sp_C0 * sp_C0 := mul_nonneg (mul_nonneg hCf sp_C0_nonneg) sp_C0_nonneg
  have a2 : 0 ≤ Cf * sp_C0 * (gm_J cf).toReal :=
    mul_nonneg (mul_nonneg hCf sp_C0_nonneg) ENNReal.toReal_nonneg
  linarith

lemma gmk_q_nonneg (Cf cf β : ℝ) (N : ℕ) (k : ℝ) (hN : 2 ≤ N) (hCf : 0 ≤ Cf) (σ : gmk_Idx) :
    0 ≤ gmk_q Cf cf β N k σ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hWr : 0 < sc eWr N := Real.rpow_pos_of_pos hN0 _
  have hV : 0 < 2 ^ σ.1.1 * sc eWr N := mul_pos (pow_pos (by norm_num) _) hWr
  have hHV := gmk_HV_pos β N (by omega) k _ hV
  have hρ : 0 ≤ 30000 * logScale N ^ 2 * (2 ^ σ.1.1 * sc eWr N) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hV.le
  unfold gmk_q
  exact mul_nonneg (gmk_gm_Cb_nonneg Cf cf hCf)
    (mul_nonneg (pow_nonneg (mul_nonneg hHV.le hρ) 3) (pow_nonneg (le_min zero_le_one hρ) 3))

lemma gmk_key (N : ℕ) (hN : 2 ≤ N) :
    (N : ℝ) ^ 42 * Real.exp (-((84 : ℝ) * Real.log N) / 2) = 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [mul_comm, ← Real.exp_log (pow_pos hN0 42), ← Real.exp_add, Real.log_pow]
  rw [show -((84 : ℝ) * Real.log N) / 2 + ((42 : ℕ) : ℝ) * Real.log N = 0 by push_cast; ring,
    Real.exp_zero]

/-- The sum of the test weights over the grid and the speed test. -/
lemma gmk_hsum (Cf cf β : ℝ) (N : ℕ) (k : ℝ) (hN2 : 2 ≤ N) (hCf : 0 ≤ Cf) (C₁ : ℝ)
    (qs : ℝ) (hqs0 : 0 ≤ qs)
    (hcard : ((gmk_Gam C₁ N).card : ℝ) + 1 ≤ (N : ℝ) ^ 42) :
    ∑ σ : ↥(gmk_Gam C₁ N) ⊕ Unit,
      Real.exp (-(gt_b N 84 (Sum.elim (fun s : ↥(gmk_Gam C₁ N) => gmk_q Cf cf β N k s.1)
        (fun _ : Unit => qs) σ) : ℝ) / 2) ≤ 1 := by
  have hE : 0 ≤ Real.exp (-((84 : ℝ) * Real.log N) / 2) := (Real.exp_pos _).le
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h1 : ∑ s : ↥(gmk_Gam C₁ N), Real.exp (-(gt_b N 84 (gmk_q Cf cf β N k s.1) : ℝ) / 2) ≤
      ∑ _s : ↥(gmk_Gam C₁ N), Real.exp (-((84 : ℝ) * Real.log N) / 2) :=
    Finset.sum_le_sum fun s _ => Real.exp_le_exp.2 (by
      have := gt_b_ge_log N 84 (gmk_q Cf cf β N k s.1) (by norm_num)
        (gmk_q_nonneg Cf cf β N k hN2 hCf s.1)
      linarith)
  have h2 : ∑ _u : Unit, Real.exp (-(gt_b N 84 qs : ℝ) / 2) ≤
      Real.exp (-((84 : ℝ) * Real.log N) / 2) := by
    rw [Fintype.sum_unique]
    exact Real.exp_le_exp.2 (by
      have := gt_b_ge_log N 84 qs (by norm_num) hqs0
      linarith)
  have h3 : ∑ _s : ↥(gmk_Gam C₁ N), Real.exp (-((84 : ℝ) * Real.log N) / 2) =
      ((gmk_Gam C₁ N).card : ℝ) * Real.exp (-((84 : ℝ) * Real.log N) / 2) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have h4 : (((gmk_Gam C₁ N).card : ℝ) + 1) * Real.exp (-((84 : ℝ) * Real.log N) / 2) ≤
      (N : ℝ) ^ 42 * Real.exp (-((84 : ℝ) * Real.log N) / 2) :=
    mul_le_mul_of_nonneg_right hcard hE
  have h5 := gmk_key N hN2
  nlinarith

/-- The main assembly for positive constants. -/
lemma gmk_pos (T pad Cf cf a : ℝ) (ha : 0 < a) (hcf : 0 < cf) (hCf : 0 ≤ Cf) (C₁ : ℝ) (hC₁ : 1 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ (2 * a + 84000100) * likelihoodScale N ∧
          ∀ O' : Finset (Fin N), O ⊆ O' → ∀ V : ℝ, (params β N k).IsSize N V → ∀ n : ℕ,
            n * (params β N k).HV N V ≤ 3 * sc eH N → ∀ c : Phase,
            ((Sparse.near (live O' fun _ => True) ((params β N k).HV N V) (n * (params β N k).HV N V) 0
              (20000 * logScale N ^ 2 * V) c Z).card : ℝ) ≤
              C * logScale N ^ 40 * markMean (params β N k) N V := by
  obtain ⟨N₁, hN₁⟩ := gmk_card_le C₁ hC₁
  obtain ⟨N₀s, hsm⟩ := gt_speed_small cf (|Cf| * gt_Ik cf) hcf
    (mul_nonneg (abs_nonneg _) (gt_Ik_nonneg cf))
  refine ⟨Real.exp 2 * (|gm_Cb Cf cf| * 30000 ^ 6) + 87, by positivity, N₁ + N₀s + 2, ?_⟩
  intro β _ f hf φ _ N hN hN2 t₀ ht₀ k hk1 hk2
  have hNs : N₀s ≤ N := by omega
  have hNc : N₁ ≤ N := by omega
  have hcard := hN₁ N hNc hN2
  have hsm' := hsm N hNs hN2
  obtain ⟨hL1, hLlog, hL2⟩ := gt_L_facts N hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hL1' : 1 ≤ likelihoodScale N := by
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
  obtain ⟨hprob, hprodEq⟩ :=
    dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht₀)
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) := hprob
  have hprod := hprodEq N
  set qs : ℝ := |Cf| * gt_Ik cf * (Real.exp (-(cf / 2) * (logScale N) ^ 2) +
    Real.exp (-(cf / 2) * (N : ℝ))) with hqsdef
  have hqs0 : 0 ≤ qs :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (gt_Ik_nonneg cf)) (by positivity)
  have hNqs : (N : ℝ) * qs ≤ 1 := hsm' 
  have he2 : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    have h3 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    rw [h1]
    nlinarith
  have hexp : Real.exp 2 * ((N : ℝ) * qs) ≤ 8 :=
    le_trans (mul_le_of_le_one_right (Real.exp_pos 2).le hNqs) he2
  have hmass : ∀ σ : ↥(gmk_Gam C₁ N) ⊕ Unit,
      RepulsiveChaos.markLaw f t₀ (Sum.elim (fun s : ↥(gmk_Gam C₁ N) => gmk_set β N k s.1)
        (fun _ : Unit => gt_speedBad N) σ) ≤
      ENNReal.ofReal (Sum.elim (fun s : ↥(gmk_Gam C₁ N) => gmk_q Cf cf β N k s.1)
        (fun _ : Unit => qs) σ) := by
    intro σ
    rcases σ with s | u
    · exact gmk_mass T pad Cf cf f hf t₀ ht₀ β N (by omega) k s.1
    · exact gt_speed_mass hf ht₀ N
  have hq : ∀ σ : ↥(gmk_Gam C₁ N) ⊕ Unit,
      0 ≤ Sum.elim (fun s : ↥(gmk_Gam C₁ N) => gmk_q Cf cf β N k s.1) (fun _ : Unit => qs) σ := by
    intro σ
    rcases σ with s | u
    · exact gmk_q_nonneg Cf cf β N k hN2 hCf s.1
    · exact hqs0
  have hsum := gmk_hsum Cf cf β N k hN2 hCf C₁ qs hqs0 hcard
  obtain ⟨G, hGm, hGprob, hGgood⟩ := gmk_vc N hN2 (RepulsiveChaos.markLaw f t₀)
    (Sum.elim (fun s : ↥(gmk_Gam C₁ N) => gmk_set β N k s.1) (fun _ : Unit => gt_speedBad N))
    (Sum.elim (fun s : ↥(gmk_Gam C₁ N) => gmk_q Cf cf β N k s.1) (fun _ : Unit => qs))
    (2 * (a + 2) * likelihoodScale N + 2) hq hmass hsum
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · rw [hprod, one_mul]
    refine hGprob.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith [mul_nonneg ha.le hL0]
  · intro Z hZ
    obtain ⟨O₀, hO₀card, hO₀⟩ := hGgood Z hZ
    have hS' : ((univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N).card : ℝ) <
        gt_b N 84 qs := hO₀ (Sum.inr ())
    have hgb := gt_b_lt N hN2 84 qs (by norm_num) hqs0
    have hcardU : (((O₀ ∪ univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N).card : ℕ) : ℝ) ≤
        (O₀.card : ℝ) + ((univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    refine ⟨O₀ ∪ univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N, ?_, ?_⟩
    · nlinarith
    · intro O' hOO' V hV n hn c
      have hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N := by
        intro i hi
        have hiO : i ∉ O₀ ∪ univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N :=
          fun h => hi (hOO' h)
        have hi0 : i ∉ O₀ := fun h => hiO (Finset.mem_union_left _ h)
        have hiS : i ∉ univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N :=
          fun h => hiO (Finset.mem_union_right _ h)
        have hz : Z i ∉ gt_speedBad N := fun h =>
          hiS (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi0, h⟩)
        exact gt_speed_ok hz
      have hcnt : ∀ σ ∈ gmk_Gam C₁ N,
          ((univ.filter fun j => j ∉ O₀ ∪ univ.filter (fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N) ∧
            Z j ∈ gmk_set β N k σ).card : ℝ) < gt_b N 84 (gmk_q Cf cf β N k σ) := by
        intro σ hσ
        have h := hO₀ (Sum.inl ⟨σ, hσ⟩)
        have hsub : (univ.filter fun j => j ∉ O₀ ∪ univ.filter (fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N) ∧
            Z j ∈ gmk_set β N k σ) ⊆
            (univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gmk_set β N k σ) := by
          intro j hj
          obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => h1 (Finset.mem_union_left _ h), h2⟩
        exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) h
      exact gmk_field Cf cf (gmk_gm_Cb_nonneg Cf cf hCf) C₁ hC₁ N hN2 β k hk1 hk2 Z
        (O₀ ∪ univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gt_speedBad N) O' hOO' hsp hcnt V hV n hn c

theorem gg_marks (T pad Cf cf a : ℝ) (ha : 0 < a) : ∃ Ca : ℝ, 0 < Ca ∧ ∀ C₁ : ℝ, 1 ≤ C₁ →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          ∀ O' : Finset (Fin N), O ⊆ O' → ∀ V : ℝ, (params β N k).IsSize N V → ∀ n : ℕ,
            n * (params β N k).HV N V ≤ 3 * sc eH N → ∀ c : Phase,
            ((Sparse.near (live O' fun _ => True) ((params β N k).HV N V) (n * (params β N k).HV N V) 0
              (20000 * logScale N ^ 2 * V) c Z).card : ℝ) ≤
              C * logScale N ^ 40 * markMean (params β N k) N V := by
  refine ⟨2 * a + 84000100, by linarith, fun C₁ hC₁ => ?_⟩
  by_cases hp : 0 < cf ∧ 0 ≤ Cf
  · exact gmk_pos T pad Cf cf a ha hp.1 hp.2 C₁ hC₁
  · exact ⟨1, one_pos, 0, fun β _ f hf => (hp ⟨hf.c_pos, hf.C_pos.le⟩).elim⟩

end ChaosF.Proofs
