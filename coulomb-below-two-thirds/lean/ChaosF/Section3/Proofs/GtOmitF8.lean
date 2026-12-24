module

public import ChaosF.Section3.Proofs.GtOmitA
public import ChaosF.Section3.Proofs.GtOmitB
public import ChaosF.Section3.Proofs.GtOmitC
public import ChaosF.Section3.Proofs.GtOmitU
public import ChaosF.Section3.Proofs.GtOmitF1
public import ChaosF.Section3.Proofs.GtOmitF2
public import ChaosF.Section3.Proofs.GtOmitF4
public import ChaosF.Section3.Proofs.GtOmitF5
public import ChaosF.Section3.Proofs.GtOmitF6
public import ChaosF.Section3.Proofs.GtOmitF7
public import ChaosF.Section3.Proofs.GtOmitF5b
public import ChaosF.Section3.Proofs.GtEdgeCost
public import ChaosF.Section3.Proofs.GtEdge
public import ChaosF.Section3.Proofs.GtGrid
public import ChaosF.Section3.Proofs.GtMass
public import ChaosF.Section3.Proofs.GtOmitVel
public import ChaosF.Section3.Proofs.GtAll

/-! # The omitted classes: the fields of `RefTests` for the labels outside `O'` (`gg_omit`)

Four samples (`gg_omit_chain` twice, `gg_omit_pair`, `gg_omit_vel`) with one constant `C₀`, intersected;
the fields of `RefTests` for the omitted classes are then given by `gf_omit_fields`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

/-- The velocity constant `c = 25 (m₀ + 1)` of the group velocity bound. -/
noncomputable def gg_c (m₀ : ℕ) : ℝ := 25 * ((m₀ : ℝ) + 1)

/-- The constant `C₀` of the four omitted samples. -/
noncomputable def gg_C₀ (K : ℝ) (m₀ : ℕ) : ℝ :=
  10 ^ 13 * (1 + gg_c m₀ ^ 3) + 2 * (1 + K) * K ^ 2 + (1 + K) * K ^ 2 * (gg_c m₀ ^ 3 + gg_c m₀) + 64000

/-- The side conditions of `gf_side_all` at one `N`. -/
def gf_SideAll (N : ℕ) (K c : ℝ) : Prop :=
  7 ≤ N ∧ 10000 * sc eh0 N ≤ sc eWr N ∧ 10000 * sc ehe N ≤ sc eWr N ∧
    10000 * sc ehe N ≤ c * sc eU N ∧ K * sc (eB lStar) N ≤ sc eUm N ∧
    K * sc eb N ≤ sc (2 * eUm) N ∧ K * sc eh0 N ≤ c * sc eU N ∧
    40 * sc (eB aStar) N ≤ c * sc eU N ∧ c ≤ (N : ℝ) ^ 8 ∧
    1 / (N : ℝ) ^ 8 ≤ sc eh0 N ∧ 1 / (N : ℝ) ^ 8 ≤ sc ebs N ∧ 1 / (N : ℝ) ^ 8 ≤ sc (eB lStar) N ∧
    1 / (N : ℝ) ^ 8 ≤ sc ehe N ∧ 1 / (N : ℝ) ^ 8 ≤ sc (eB aStar) N ∧
    1 / (N : ℝ) ^ 8 ≤ K * sc (eB lStar) N ∧ 1 / (N : ℝ) ^ 8 ≤ 40 * sc ebs N ∧
    1 / (N : ℝ) ^ 8 ≤ 40 * sc (eB aStar) N

/-- The fields of the omitted classes of `RefTests`, for the labels outside `O`. -/
structure gg_OmitTests {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ) (K C : ℝ)
    (O : Finset (Fin N)) : Prop where
  ball_medium : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x : Pos,
    ((ballCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .medium) u (20 * sc (eB aStar) N) x).card : ℝ) ≤ C
  ball_secondary : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x : Pos,
    ((ballCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .secondary) u (20 * sc ebs N) x).card : ℝ) ≤ C
  tracks_sec : ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc eh0 N / U →
      ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .secondary ∧ ¬ AddMedium φ t₀ Z m₀ O j)
        (Icc u₁ u₂) (10000 * tubeWidth N (sc ebs N) U) U z).card : ℝ) ≤ C * logScale N
  tracks_med : ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc eh0 N / U →
      ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .medium ∧ ¬ AddMedium φ t₀ Z m₀ O j)
        (Icc u₁ u₂) (10000 * tubeWidth N (sc (eB lStar) N) U) U z).card : ℝ) ≤ C * logScale N
  tracks_mid : ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc ehe N / U →
      ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => cls φ t₀ Z m₀ O j = .medium) (Icc u₁ u₂)
        (10000 * midWidth N U) U z).card : ℝ) ≤ C * logScale N
  tracks_add : ∀ e ∈ ({eUm, eU, eW} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    sc eUm N ≤ U → U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N),
      u₂ - u₁ ≤ sc eh0 N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun j => AddMedium φ t₀ Z m₀ O j) (Icc u₁ u₂)
        (K * max (sc (eB lStar) N) (sc eb N / U)) U z).card : ℝ) ≤ C * logScale N

lemma gf_C₀_bounds (K : ℝ) (m₀ : ℕ) (hK : 0 < K) :
    10 ^ 13 * (1 + gg_c m₀ ^ 3) ≤ gg_C₀ K m₀ ∧ 2 * (1 + K) * K ^ 2 ≤ gg_C₀ K m₀ ∧
      (1 + K) * K ^ 2 * (gg_c m₀ ^ 3 + gg_c m₀) ≤ gg_C₀ K m₀ ∧ (64000 : ℝ) ≤ gg_C₀ K m₀ ∧
      0 < gg_C₀ K m₀ := by
  have hc0 : (0 : ℝ) ≤ gg_c m₀ := by unfold gg_c; positivity
  have h3 : 0 ≤ gg_c m₀ ^ 3 := pow_nonneg hc0 3
  have hA : 0 ≤ (1 + K) * K ^ 2 := mul_nonneg (by linarith) (sq_nonneg K)
  have hB : 0 ≤ (1 + K) * K ^ 2 * (gg_c m₀ ^ 3 + gg_c m₀) := mul_nonneg hA (by linarith)
  have hB2 : 0 ≤ 2 * (1 + K) * K ^ 2 := by nlinarith
  unfold gg_C₀
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma gf_exp_pair : (1 + eh0 + 2 * eB lStar) + (1 + eH + 2 * ebs + 4 * eU + 1 / 10000) + (eRhoS + 1 / 10000) < 0 := by
  norm_num [eRhoS, eRhoM, eh0, ebs, eB, eb, eU, eH, lStar, eP, eta, aStar, EStar]

lemma gf_exp_vel : 1 + eh0 + 2 * eb < 0 := by
  norm_num [eh0, eb, eta, eP, eU, eH, lStar, aStar]

/-- The mass bound of the relation `Rc` (the cost of the reference meeting), with `ρ₁ = 1 + eH + 2 ebs + 4 eU + 10⁻⁴`. -/
lemma gf_mass_rc (T pad Cf cf : ℝ) : ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ t₀ ∈ Icc 0 T, ∀ z : Phase,
      markLaw f t₀ {y | (z, y) ∈ gt_RC φ N t₀} ≤
        ENNReal.ofReal ((N : ℝ) ^ (1 + eH + 2 * ebs + 4 * eU + 1 / 10000 - 1)) := by
  obtain ⟨C, hC, N₁, hm⟩ := gt_RC_cost T pad Cf cf
  obtain ⟨N₂, hN₂⟩ := gd_pow_eventually 0 (1 / 10000) C (by norm_num)
  refine ⟨max N₁ N₂, fun f hf φ hφ N hN hN2 t₀ ht z => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hgrow : C ≤ (N : ℝ) ^ (1 / 10000 : ℝ) := by simpa using hN₂ N hN2'
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_trans (hm f hf φ hφ N hN1 hN2 t₀ ht z) (ENNReal.ofReal_le_ofReal ?_)
  rw [show 1 + eH + 2 * ebs + 4 * eU + 1 / 10000 - 1 = (eH + 2 * ebs + 4 * eU) + 1 / 10000 by ring,
    Real.rpow_add hpos]
  unfold sc
  calc C * (N : ℝ) ^ (eH + 2 * ebs + 4 * eU)
      ≤ (N : ℝ) ^ (1 / 10000 : ℝ) * (N : ℝ) ^ (eH + 2 * ebs + 4 * eU) :=
        mul_le_mul_of_nonneg_right hgrow (Real.rpow_nonneg hpos.le _)
    _ = (N : ℝ) ^ (eH + 2 * ebs + 4 * eU) * (N : ℝ) ^ (1 / 10000 : ℝ) := mul_comm _ _

/-- The fields of the omitted classes, for one configuration and one omitted set `O'`. -/
lemma gf_omit_fields {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O' : Finset (Fin N))
    (m₀ : ℕ) (K C₀ C : ℝ) (bs bm bp bc : ℕ) (hK : 0 < K)
    (hsd : gf_SideAll N K (gg_c m₀))
    (hC1 : 10 ^ 13 * (1 + gg_c m₀ ^ 3) ≤ C₀) (hC2 : 2 * (1 + K) * K ^ 2 ≤ C₀)
    (hC3 : (1 + K) * K ^ 2 * (gg_c m₀ ^ 3 + gg_c m₀) ≤ C₀) (hC4 : (64000 : ℝ) ≤ C₀)
    (hCb : (bs : ℝ) + bm + bp * bc + bc ≤ C)
    (hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀)
    (hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N)
    (hlip : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ z z' : Phase, ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖)
    (hS : gf_ChainH φ t₀ Z O' m₀ (gt_RDs φ N t₀) C₀ (1 + eh0 + 2 * ebs) bs)
    (hM : gf_ChainH φ t₀ Z O' m₀ (gt_RDm φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bm)
    (hP : gf_PairH φ t₀ Z O' m₀ (gt_RC φ N t₀) (gt_RDs φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bp)
    (hV : gf_VelH φ t₀ Z O' C₀ (1 + eh0 + 2 * eb) bc)
    (hgv : ∀ i j k : Fin N, j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ →
      (Z j, Z k) ∈ gt_RC φ N t₀ → ‖(Z i).2 - (Z k).2‖ ≤ gg_c m₀ * sc eU N) :
    gg_OmitTests φ t₀ Z m₀ K C O' := by
  obtain ⟨hN7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17⟩ := hsd
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN7' : 7 ≤ N := hN7
  have hc1 : (1 : ℝ) ≤ gg_c m₀ := by
    unfold gg_c
    have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    linarith
  have hc0 : (0 : ℝ) < gg_c m₀ := by linarith
  have hc3 : 0 ≤ gg_c m₀ ^ 3 := pow_nonneg hc0.le 3
  have hC0' : (10 : ℝ) ^ 13 ≤ C₀ := by linarith
  have hbs0 : (0 : ℝ) ≤ bs := Nat.cast_nonneg _
  have hbm0 : (0 : ℝ) ≤ bm := Nat.cast_nonneg _
  have hbc0 : (0 : ℝ) ≤ bc := Nat.cast_nonneg _
  have hbp0 : (0 : ℝ) ≤ bp := Nat.cast_nonneg _
  have hpc0 : (0 : ℝ) ≤ (bp : ℝ) * bc := mul_nonneg hbp0 hbc0
  have hC0 : 0 ≤ C := by linarith
  have hsp8 : ∀ k, k ∉ O' → ‖(Z k).2‖ ≤ (N : ℝ) ^ 8 := fun k hk =>
    (hsp k hk).1.trans (gf_logScale_sq hN2)
  have hbig : ∀ x : ℝ, x ≤ C → x ≤ C * logScale N := fun x hx => by
    have := (gt_L_facts N hN2).1
    nlinarith [mul_nonneg hC0 (sub_nonneg.2 this)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu x
    have hb := gf_ball_med hN7' φ t₀ Z O' m₀ (gg_c m₀) C₀ bm bp bc hc1 hC4 hO hsp hM hP hV hgv s9 s8 s17
      hlip
    have h := hb u hu x
    have h2 := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h2
    linarith
  · intro u hu x
    have hb := gf_ball_sec hN7' φ t₀ Z O' m₀ C₀ bs hC4 hO hsp hS s16 hlip
    have h := hb u hu x
    have h2 := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h2
    linarith
  · intro e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
    have hU0 : 0 < U := mul_pos (by positivity) (gf_sc_pos hN1 e)
    have hUge : sc eWr N ≤ U := gt_U_ge N hN1 he l
    have hlen : (u₂ - u₁) * U ≤ sc eh0 N := (le_div_iff₀ hU0).1 hdiv
    have hB8 := gf_tw_lb hN1 ebs U hU0 s10 s11
    have hB0 : 0 < 10000 * tubeWidth N (sc ebs N) U := lt_of_lt_of_le (by positivity) hB8
    have hBU : 10000 * tubeWidth N (sc ebs N) U ≤ U := by
      have h1 : tubeWidth N (sc ebs N) U ≤ sc eh0 N := by unfold tubeWidth; exact min_le_left _ _
      linarith
    have hb := gf_tracks_sec hN1 φ t₀ Z O' m₀ C₀ bs hC0' hO hS u₁ u₂ U z hU0 hu₁.1 hu₂.1 hu₂.2 hlen hz
      hB0 hBU hB8 hU5
    have hR : ((tubeCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .secondary ∧
        ¬ AddMedium φ t₀ Z m₀ O' j) (Icc u₁ u₂) (10000 * tubeWidth N (sc ebs N) U) U z).card : ℝ) ≤ bs := by
      exact_mod_cast hb
    linarith [hbig bs (by linarith)]
  · intro e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
    have hU0 : 0 < U := mul_pos (by positivity) (gf_sc_pos hN1 e)
    have hUge : sc eWr N ≤ U := gt_U_ge N hN1 he l
    have hlen : (u₂ - u₁) * U ≤ sc eh0 N := (le_div_iff₀ hU0).1 hdiv
    have hB8 := gf_tw_lb hN1 (eB lStar) U hU0 s10 s12
    have hB0 : 0 < 10000 * tubeWidth N (sc (eB lStar) N) U := lt_of_lt_of_le (by positivity) hB8
    have hBU : 10000 * tubeWidth N (sc (eB lStar) N) U ≤ U := by
      have h1 : tubeWidth N (sc (eB lStar) N) U ≤ sc eh0 N := by unfold tubeWidth; exact min_le_left _ _
      linarith
    have hb := gf_tracks_med hN2 φ t₀ Z O' m₀ C₀ bm hC0' hO hM u₁ u₂ U z hU0 hu₁.1 hu₂.1 hu₂.2 hlen hz
      hB0 hBU hB8 hU5
    have hR : ((tubeCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .medium ∧
        ¬ AddMedium φ t₀ Z m₀ O' j) (Icc u₁ u₂) (10000 * tubeWidth N (sc (eB lStar) N) U) U z).card : ℝ) ≤ bm := by
      exact_mod_cast hb
    linarith [hbig bm (by linarith)]
  · intro e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
    have hU0 : 0 < U := mul_pos (by positivity) (gf_sc_pos hN1 e)
    have hUw : sc eWr N ≤ U := gt_U_ge N hN1 he l
    have hlen : (u₂ - u₁) * U ≤ sc ehe N := (le_div_iff₀ hU0).1 hdiv
    have hb := gf_tracks_mid hN2 φ t₀ Z O' m₀ (gg_c m₀) C₀ bm bp bc hc1 hC1 hO hM hP hV hgv hsp8 s9 s3 s4
      s13 s14 u₁ u₂ U z hU0 hUw (by linarith [hu₂.1]) hu₁.1 hu₂.1 hu₂.2 hlen hz hU5
    have hR : ((tubeCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .medium) (Icc u₁ u₂)
        (10000 * midWidth N U) U z).card : ℝ) ≤ bm + bp * bc := by
      exact_mod_cast hb
    linarith [hbig (bm + bp * bc) (by linarith)]
  · intro e he l U hUm hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
    have hU0 : 0 < U := lt_of_lt_of_le (gf_sc_pos hN1 eUm) hUm
    have hlen : (u₂ - u₁) * U ≤ sc eh0 N := (le_div_iff₀ hU0).1 hdiv
    have hb := gf_tracks_add hN2 φ t₀ Z O' m₀ K (gg_c m₀) C₀ bp bc hK hc1 hC2 hC3 hO hP hV hgv hsp8 s9
      s5 s6 s7 s15 u₁ u₂ U z hU0 hUm (by linarith [hu₂.1]) hu₁.1 hu₂.1 hu₂.2 hlen hz hU5
    have hR : ((tubeCount φ t₀ Z (live O' fun j => AddMedium φ t₀ Z m₀ O' j) (Icc u₁ u₂)
        (K * max (sc (eB lStar) N) (sc eb N / U)) U z).card : ℝ) ≤ bp * bc := by
      exact_mod_cast hb
    linarith [hbig (bp * bc) (by linarith)]

/-- **The omitted classes**: outside a union of groups of size `O(p)`, the fields of the omitted classes hold. -/
theorem gg_omit (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ : ℕ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' →
            (∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀ ∧ ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N) →
            gg_OmitTests φ t₀ Z m₀ K C O' := by
  obtain ⟨bs, Cs, hCs, hchs⟩ := gg_omit_chain T pad Cf cf (a + 2) (by linarith) m₀
    (1 + eh0 + 2 * ebs) (eRhoS + 1 / 10000) gf_exp_sec
  obtain ⟨bm, Cm, hCm, hchm⟩ := gg_omit_chain T pad Cf cf (a + 2) (by linarith) m₀
    (1 + eh0 + 2 * eB lStar) (eRhoM + 1 / 10000) gf_exp_med
  obtain ⟨bp, Cp, hCp, hchp⟩ := gg_omit_pair T pad Cf cf (a + 2) (by linarith) m₀
    (1 + eh0 + 2 * eB lStar) (1 + eH + 2 * ebs + 4 * eU + 1 / 10000) (eRhoS + 1 / 10000) gf_exp_pair
  obtain ⟨bc, Cc, hCc, hvel⟩ := gg_omit_vel T pad Cf cf (a + 2) (by linarith) (1 + eh0 + 2 * eb) gf_exp_vel
  refine ⟨Cs + Cm + Cp + Cc, by linarith, fun K hK => ?_⟩
  by_cases hp : 0 < pad
  swap
  · exact ⟨1, one_pos, 0, fun f hf => (hp hf.pad_pos).elim⟩
  obtain ⟨hC1, hC2, hC3, hC4, hC₀pos⟩ := gf_C₀_bounds K m₀ hK
  obtain ⟨Ns, hs⟩ := hchs (gg_C₀ K m₀) hC₀pos
  obtain ⟨Nm, hm⟩ := hchm (gg_C₀ K m₀) hC₀pos
  obtain ⟨Np, hpr⟩ := hchp (gg_C₀ K m₀) hC₀pos
  obtain ⟨Nv, hv⟩ := hvel (gg_C₀ K m₀) hC₀pos
  obtain ⟨Nms, hms⟩ := gf_mass_s T pad Cf cf
  obtain ⟨Nmm, hmm⟩ := gf_mass_m T pad Cf cf
  obtain ⟨Nmr, hmr⟩ := gf_mass_rc T pad Cf cf
  obtain ⟨Ngv, -, hgv⟩ := gg_group_vel_u T pad Cf cf
  have hc1 : (1 : ℝ) ≤ gg_c m₀ := by
    unfold gg_c
    have : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg _
    linarith
  have hc0 : (0 : ℝ) < gg_c m₀ := by linarith
  obtain ⟨Nsd, hsd⟩ := gf_side_all K (gg_c m₀) hK hc0
  obtain ⟨N8, h8⟩ := gf_pow8 (gg_c m₀)
  obtain ⟨H, hH1, hH2, hHpos⟩ : ∃ H : ℝ, H ≤ pad / 8 ∧ H ≤ 1 / (6 * max 1 Cf) ∧ 0 < H :=
    ⟨min (pad / 8) (1 / (6 * max 1 Cf)), min_le_left _ _, min_le_right _ _,
      lt_min (by linarith) (div_pos one_pos (mul_pos (by norm_num) (lt_of_lt_of_le one_pos (le_max_left _ _))))⟩
  have hmx : 0 < max 1 Cf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hHK : max 1 Cf * (3 * H) ≤ 1 / 2 := by
    have h1 : max 1 Cf * H ≤ max 1 Cf * (1 / (6 * max 1 Cf)) := mul_le_mul_of_nonneg_left hH2 hmx.le
    have e : max 1 Cf * (1 / (6 * max 1 Cf)) = 1 / 6 := by field_simp
    rw [e] at h1
    linarith
  obtain ⟨NH, hNH⟩ := gm_small_H H hHpos
  obtain ⟨NHp, hNHp⟩ := gm_small_H (pad / 4) (by linarith)
  refine ⟨(bs : ℝ) + bm + bp * bc + bc + 1, by positivity,
    Ns + Nm + Np + Nv + Ngv + Nms + Nmm + Nmr + Nsd + N8 + NH + NHp + 2, ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht₀
  have hpad : 0 < pad := hf.pad_pos
  have hT : 0 < T := hf.T_pos
  have hN1 : 1 ≤ N := by omega
  have hsH : sc eH N ≤ H := hNH N (by omega) hN1
  have hH : 2 * sc eH N < pad := by
    have := hNHp N (by omega) hN1
    linarith
  obtain ⟨Gs, hGs, hOs⟩ := hs f hf φ hφ N (by omega) hN2 t₀ ht₀ (gt_RDs φ N t₀)
    (gf_RDs_meas T pad f φ hφ hpad hT t₀ ht₀ N hN2 hH) (fun z z' h => gf_RDs_symm φ t₀ z z' h)
    (fun z z' h => gf_RDs_linked φ t₀ hN1 z z' h) (fun z => hms f hf φ hφ N (by omega) hN2 t₀ ht₀ z)
  obtain ⟨Gm, hGm, hOm⟩ := hm f hf φ hφ N (by omega) hN2 t₀ ht₀ (gt_RDm φ N t₀)
    (gf_RDm_meas T pad f φ hφ hpad hT t₀ ht₀ N hN2 hH) (fun z z' h => gf_RDm_symm φ t₀ z z' h)
    (fun z z' h => gf_RDm_linked φ t₀ hN1 z z' h) (fun z => hmm f hf φ hφ N (by omega) hN2 t₀ ht₀ z)
  obtain ⟨Gp, hGp, hOp⟩ := hpr f hf φ hφ N (by omega) hN2 t₀ ht₀ (gt_RC φ N t₀) (gt_RDs φ N t₀)
    (gt_meet_measurable T pad f φ hφ hpad hT t₀ ht₀ N hH (sc ebs N) (sc eU N))
    (gf_RDs_meas T pad f φ hφ hpad hT t₀ ht₀ N hN2 hH) (fun z z' h => gf_RDs_symm φ t₀ z z' h)
    (fun z z' h => gf_RDs_linked φ t₀ hN1 z z' h) (fun z => hmr f hf φ hφ N (by omega) hN2 t₀ ht₀ z)
    (fun z => hms f hf φ hφ N (by omega) hN2 t₀ ht₀ z)
  obtain ⟨Gv, hGv, hOv⟩ := hv f hf φ hφ N (by omega) hN2 t₀ ht₀
  have hI1 : SampleGood (a + 2) 1 (productLaw f t₀ N) (Gs ∩ Gm) :=
    gf_inter_good hN2 (a + 2) (productLaw f t₀ N) Gs Gm hGs hGm
  have hI2 : SampleGood (a + 2) 1 (productLaw f t₀ N) (Gp ∩ Gv) :=
    gf_inter_good hN2 (a + 2) (productLaw f t₀ N) Gp Gv hGp hGv
  have hI1' : SampleGood (a + 1 + 1) 1 (productLaw f t₀ N) (Gs ∩ Gm) := by
    rw [show a + 1 + 1 = a + 2 by ring]; exact hI1
  have hI2' : SampleGood (a + 1 + 1) 1 (productLaw f t₀ N) (Gp ∩ Gv) := by
    rw [show a + 1 + 1 = a + 2 by ring]; exact hI2
  refine ⟨(Gs ∩ Gm) ∩ (Gp ∩ Gv), gf_inter_good hN2 (a + 1) (productLaw f t₀ N) _ _ hI1' hI2', ?_⟩
  rintro Z ⟨⟨hZs, hZm⟩, hZp, hZv⟩
  obtain ⟨Os, hOsc, hOsG⟩ := hOs Z hZs
  obtain ⟨Om, hOmc, hOmG⟩ := hOm Z hZm
  obtain ⟨Op, hOpc, hOpG⟩ := hOp Z hZp
  obtain ⟨Ov, hOvc, hOvG⟩ := hOv Z hZv
  refine ⟨Os ∪ Om ∪ Op ∪ Ov, ?_, ?_⟩
  · have h1 := Finset.card_union_le (Os ∪ Om ∪ Op) Ov
    have h2 := Finset.card_union_le (Os ∪ Om) Op
    have h3 := Finset.card_union_le Os Om
    have h4 : (Os ∪ Om ∪ Op ∪ Ov).card ≤ Os.card + Om.card + Op.card + Ov.card := by omega
    have h5 : ((Os ∪ Om ∪ Op ∪ Ov).card : ℝ) ≤ Os.card + Om.card + Op.card + Ov.card := by
      exact_mod_cast h4
    have h6 : (Cs + Cm + Cp + Cc) * likelihoodScale N = Cs * likelihoodScale N + Cm * likelihoodScale N +
        Cp * likelihoodScale N + Cc * likelihoodScale N := by ring
    rw [h6]
    linarith
  · intro O' hO' hGC hsp'
    have hOs' : Os ⊆ O' := fun x hx =>
      hO' (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    have hOm' : Om ⊆ O' := fun x hx =>
      hO' (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have hOp' : Op ⊆ O' := fun x hx => hO' (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hOv' : Ov ⊆ O' := fun x hx => hO' (Finset.mem_union_right _ hx)
    have hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀ := fun i hi => (hsp' i hi).1
    have hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N :=
      fun i hi => ⟨(hsp' i hi).2.1, (hsp' i hi).2.2⟩
    have hlip : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ z z' : Phase,
        ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖ := by
      intro u hu z z'
      exact gg_ref_lip T pad Cf cf f hf φ hφ t₀ ht₀ H hH1 hHK u hu.1 (by linarith [hu.2]) z z'
    have hgv' : ∀ i j k : Fin N, j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ →
        (Z j, Z k) ∈ gt_RC φ N t₀ → ‖(Z i).2 - (Z k).2‖ ≤ gg_c m₀ * sc eU N :=
      fun i j k hj hc hk => hgv f hf φ hφ t₀ ht₀ N (by omega) Z i j k m₀ hj hc hk
    exact gf_omit_fields φ t₀ Z O' m₀ K (gg_C₀ K m₀)
      ((bs : ℝ) + bm + bp * bc + bc + 1) bs bm bp bc hK (hsd N (by omega)) hC1 hC2 hC3 hC4
      (by linarith) hO hsp hlip (hOsG O' hOs' hGC) (hOmG O' hOm' hGC) (hOpG O' hOp' hGC)
      (hOvG O' hOv') hgv'

end ChaosF.Proofs
