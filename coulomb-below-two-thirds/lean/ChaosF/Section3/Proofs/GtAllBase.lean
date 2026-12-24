module

public import ChaosF.Section3.Proofs.GtAllVC
public import ChaosF.Section3.Proofs.GtAllField
public import ChaosF.Section3.Proofs.GtGridValid

/-! # Base lemmas of the tests for all marks (`GtAllBase`)

The count oracle `GtOracle` built from the grid and the abstract omission, the sum condition, and the
exponent lemmas used by the fields of `gg_all` (see `GtAll`). -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The count oracle: the labels outside `O₀` hitting a box test at multiplier `16`. -/
def GtOracle (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O₀ : Finset (Fin N))
    (C₁ Cb : ℝ) : Prop :=
  ∀ g : GTest, GtBox N g → ∀ K : ℝ, (N : ℝ) * gt_mq g ≤ K →
    ((Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ g 16).card : ℝ) ≤
      Real.exp 2 * (128 * (C₁ * K)) + Cb * Real.log N + 2

lemma gt_dom_of_grid {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Γ : Finset GTest)
    (hG : ∀ g : GTest, ‖g.z.1‖ ≤ (N : ℝ) ^ 8 → ‖g.z.2‖ ≤ (N : ℝ) ^ 8 → 0 ≤ g.s → 0 ≤ g.l →
      g.s + g.l ≤ 3 * sc eH N → 1 / (N : ℝ) ^ 8 ≤ g.B → g.B ≤ g.U → g.U ≤ (N : ℝ) ^ 8 →
      ∃ g' ∈ Γ, 0 ≤ g'.s ∧ 0 ≤ g'.l ∧ 0 < g'.B ∧ g'.s + g'.l ≤ 3 * sc eH N ∧ g'.B ≤ 2 * g.B ∧
        g'.U ≤ 2 * g.U ∧ g'.B ≤ g'.U ∧ g'.l ≤ 2 * g.l + g.B / g.U ∧
        ∀ K : ℝ, 0 ≤ K → gS φ t₀ g K ⊆ gS φ t₀ g' (K + 1))
    (g : GTest) (hg : GtBox N g) :
    ∃ σ ∈ Γ, GtOk N σ ∧ gS φ t₀ g 16 ⊆ gS φ t₀ σ 17 ∧ gt_mq σ ≤ 128 * gt_mq g := by
  obtain ⟨h1, h2, ⟨hs, hl, hsl, hB, hBU⟩, h4, h5⟩ := hg
  obtain ⟨g', hg', hs', hl', hB', hsl', hB2, hU2, hBU', hll, hK⟩ :=
    hG g h1 h2 hs hl hsl h4 hBU h5
  have hsub := hK 16 (by norm_num)
  rw [show (16 : ℝ) + 1 = 17 by norm_num] at hsub
  refine ⟨g', hg', ⟨hs', hl', hsl', hB', hBU'⟩, hsub, ?_⟩
  exact gt_mq_dom hB hBU hl hB' hl' hB2 hU2 hBU' hll

lemma gt_oracle_of {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O₀ : Finset (Fin N))
    (Γ : Finset GTest) (Cb C₁ : ℝ) (hC₁ : 0 ≤ C₁) (hN : 2 ≤ N)
    (hcnt : ∀ σ ∈ Γ, GtOk N σ →
      ((Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ σ 17).card : ℝ) <
        Real.exp 2 * ((N : ℝ) * (C₁ * gt_mq σ)) + Cb * Real.log N + 2)
    (hG : ∀ g : GTest, GtBox N g → ∃ σ ∈ Γ, GtOk N σ ∧ gS φ t₀ g 16 ⊆ gS φ t₀ σ 17 ∧ gt_mq σ ≤ 128 * gt_mq g) :
    GtOracle N φ t₀ Z O₀ C₁ Cb := by
  intro g hg K hK
  exact gt_count_le φ t₀ Z O₀ Γ Cb C₁ hC₁ g K hcnt hK (hG g hg)

/-- The sum condition of `vc_abstract_counts` for a grid of `k + 1` indices. -/
lemma gt_sum_one (N Cg : ℕ) (hN : 4 ≤ N) (k : ℕ) (hk : k ≤ (2 * N) ^ Cg) :
    ((k : ℝ) + 1) * Real.exp (-((4 * (Cg : ℝ) + 4) * Real.log N) / 2) ≤ 1 := by
  have hP4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hP0 : (0 : ℝ) < N := by linarith
  have hP1 : (1 : ℝ) ≤ N := by linarith
  set P : ℝ := (N : ℝ) with hPdef
  have hE : Real.exp (-((4 * (Cg : ℝ) + 4) * Real.log P) / 2) = P ^ (-(2 * (Cg : ℝ) + 2)) := by
    rw [Real.rpow_def_of_pos hP0]
    congr 1
    ring
  rw [hE]
  have hk' : (k : ℝ) ≤ (2 * P) ^ Cg := by
    have : ((k : ℕ) : ℝ) ≤ (((2 * N) ^ Cg : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this
    exact this
  have h2P : 2 * P ≤ P ^ 2 := by nlinarith
  have hkP : (k : ℝ) ≤ P ^ (2 * Cg : ℕ) := by
    refine hk'.trans ?_
    calc (2 * P) ^ Cg ≤ (P ^ 2) ^ Cg := pow_le_pow_left₀ (by positivity) h2P Cg
      _ = P ^ (2 * Cg : ℕ) := (pow_mul P 2 Cg).symm
  have hsplit : P ^ (2 * Cg : ℕ) * P ^ (-(2 * (Cg : ℝ) + 2)) = P ^ (-(2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hP0]
    congr 1
    push_cast
    ring
  have hE0 : 0 ≤ P ^ (-(2 * (Cg : ℝ) + 2)) := Real.rpow_nonneg hP0.le _
  have hle : P ^ (-(2 * (Cg : ℝ) + 2)) ≤ P ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [(Nat.cast_nonneg Cg : (0 : ℝ) ≤ Cg)])
  have hq : P ^ (-(2 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hP0.le]
    have h4 : (4 : ℝ) ≤ P ^ (2 : ℝ) := by
      rw [Real.rpow_two]; nlinarith
    have : (P ^ (2 : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      simpa using h4
    exact this
  have hkE : ((k : ℝ) + 1) * P ^ (-(2 * (Cg : ℝ) + 2)) ≤
      P ^ (2 * Cg : ℕ) * P ^ (-(2 * (Cg : ℝ) + 2)) + P ^ (-(2 * (Cg : ℝ) + 2)) := by
    nlinarith [hkP, hE0]
  rw [hsplit] at hkE
  linarith

/-- Bounds of `(gt_b-type)` count: the tests of the velocity-type fields. -/
lemma gt_bnd_tracks (N : ℕ) (Cb C₁ K : ℝ) (hCb : 0 ≤ Cb) (hK : 0 ≤ K) (hC₁ : 0 ≤ C₁) (hN : 2 ≤ N) :
    Real.exp 2 * (128 * (C₁ * K)) + Cb * Real.log N + 2 ≤
      (Real.exp 2 * (128 * (C₁ * K)) + Cb + 2) * logScale N := by
  have hL : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have he := Real.exp_one_lt_d9
    have h1 : Real.log (Real.exp 1) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (Real.exp_pos _) (by linarith)
    rw [Real.log_exp] at h1
    exact h1
  have hlog : Real.log N ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log (by positivity) (by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have hA : 0 ≤ Real.exp 2 * (128 * (C₁ * K)) := by positivity
  nlinarith

lemma gt_inv8_le (N : ℕ) (hN : 1 ≤ N) (y : ℝ) (hy : -8 ≤ y) : 1 / (N : ℝ) ^ 8 ≤ sc y N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e : 1 / (N : ℝ) ^ 8 = (N : ℝ) ^ (-8 : ℝ) := by
    rw [Real.rpow_neg hN0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp
  rw [e]
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le hN1 hy

lemma gt_scD_facts (N : ℕ) (hN : 1 ≤ N) : 0 < scD N ∧ scD N ≤ 1 ∧ 1 / (N : ℝ) ≤ scD N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < scD N := by unfold scD; exact Real.rpow_pos_of_pos hN0 _
  have hle : scD N ≤ 1 := by
    unfold scD
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hc := gt_scD_cube N hN
  have hsq : scD N ^ 2 ≤ 1 := by nlinarith
  have h3 : scD N ^ 3 ≤ scD N := by
    calc scD N ^ 3 = scD N * scD N ^ 2 := by ring
      _ ≤ scD N * 1 := mul_le_mul_of_nonneg_left hsq hpos.le
      _ = scD N := mul_one _
  have hinv : 1 / (N : ℝ) ≤ scD N := by
    rw [← hc]; exact h3
  exact ⟨hpos, hle, hinv⟩

/-- The short width is at most the velocity `U` once `10⁴ N^{h_s+d_s} ≤ N^{2 e_{U_m}}`. -/
lemma gt_short_B_le (N : ℕ) (hN : 1 ≤ N) (U : ℝ) (hU : sc eUm N ≤ U) (hUpos : 0 < U)
    (hthr : 10000 * sc (ehs + eds) N ≤ sc eUm N ^ 2) :
    10000 * (sc (ehs + eds) N / min 1 U) ≤ U := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS0 : 0 < sc eUm N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hS1 : sc eUm N ≤ 1 := by
    unfold sc
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eUm, eU, eP, lStar, eta])
  rcases le_total U 1 with h | h
  · rw [min_eq_right h, mul_div_assoc', div_le_iff₀ hUpos]
    have : sc eUm N ^ 2 ≤ U * U := by nlinarith
    nlinarith
  · rw [min_eq_left h]
    have h2 : sc eUm N ^ 2 ≤ 1 := by nlinarith
    simp only [div_one]
    linarith

/-- The tube count bound for a test with box parameters, from the oracle. -/
lemma gt_tube_count {N : ℕ} (hN : 2 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O₀ O' : Finset (Fin N)) (hO : O₀ ⊆ O') (C₁ Cb K : ℝ) (hOr : GtOracle N φ t₀ Z O₀ C₁ Cb)
    (u₁ u₂ w U : ℝ) (z : Phase) (hU5 : U ≤ (N : ℝ) ^ 5) (hUlow : 0 < U)
    (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂ : u₂ ≤ 3 * sc eH N) (hw0 : 0 < w) (hwU : w ≤ U)
    (hw8 : 1 / (N : ℝ) ^ 8 ≤ w) (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7)
    (hmq : (N : ℝ) * gt_mq ⟨z, u₁, u₂ - u₁, w, U⟩ ≤ K) :
    ((tubeCount φ t₀ Z (live O' fun _ => True) (Icc u₁ u₂) w U z).card : ℝ) ≤
      Real.exp 2 * (128 * (C₁ * K)) + Cb * Real.log N + 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN8 : (N : ℝ) ^ 7 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN58 : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have hbox : GtBox N ⟨z, u₁, u₂ - u₁, w, U⟩ := by
    refine ⟨?_, ?_, ⟨hu₁, by linarith, ?_, hw0, hwU⟩, hw8, hU5.trans hN58⟩
    · show ‖z.1‖ ≤ (N : ℝ) ^ 8
      linarith [norm_nonneg z.1, norm_nonneg z.2]
    · show ‖z.2‖ ≤ (N : ℝ) ^ 8
      linarith [norm_nonneg z.1, norm_nonneg z.2]
    · show u₁ + (u₂ - u₁) ≤ 3 * sc eH N
      linarith
  have hsub := gt_tube_sub φ t₀ Z O₀ O' hO u₁ u₂ w U z
  have hc : ((tubeCount φ t₀ Z (live O' fun _ => True) (Icc u₁ u₂) w U z).card : ℝ) ≤
      ((Finset.univ.filter fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ ⟨z, u₁, u₂ - u₁, w, U⟩ 16).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hc.trans (hOr _ hbox K hmq)

end ChaosF.Proofs
