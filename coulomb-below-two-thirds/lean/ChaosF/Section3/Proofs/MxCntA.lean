module

public import ChaosF.Section3.Proofs.MxCnt
public import ChaosF.Section3.Proofs.RegBasicRef

/-! # Part F, Section 3: counting lemmas of `mixed_impulse`, second file (FILE MxCntA, prefix `mx_`)

Statement c0 (backward reference; its proof is an a priori bound along the segment between the
two times, using the field bound `rg_E_bound`). -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- A priori bound for the backward flow `φ t₀ τ p` on the segment `[t₀, τ]` of length at most `1`. -/
lemma mx_back_bound (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) (t₀ τ : ℝ) (p : Phase)
    (h0 : t₀ ∈ paddedWindow T pad) (hτ : τ ∈ paddedWindow T pad) (hle : t₀ ≤ τ) (_hu : τ - t₀ ≤ 1) :
    ‖(φ t₀ τ p).1‖ ≤ ‖p.1‖ + (‖p.2‖ + Cf * (τ - t₀)) * (τ - t₀) ∧
    ‖(φ t₀ τ p).2‖ ≤ ‖p.2‖ + Cf * (τ - t₀) := by
  have hCf : 0 ≤ Cf := le_trans (norm_nonneg _) (rg_E_bound hf h0 (0 : Phase))
  have hs : ∀ s ∈ Icc t₀ τ, s ∈ paddedWindow T pad := fun s hs' =>
    ⟨by linarith [h0.1, hs'.1], by linarith [hτ.2, hs'.2]⟩
  have hτ0 : φ τ τ p = p := hφ.self τ hτ p
  -- the velocity component: its derivative is the force, bounded by `Cf`
  have hV : ∀ r ∈ Icc t₀ τ, ‖(φ r τ p).2 - p.2‖ ≤ Cf * (τ - t₀) := by
    intro r hr
    have hd : ∀ x ∈ Icc t₀ τ, HasDerivWithinAt (fun x => (φ x τ p).2)
        (E f x (φ x τ p).1) (Icc t₀ τ) x := by
      intro x hx
      have h1 := hφ.deriv τ hτ x (hs x hx) p
      have h2 : HasDerivAt (fun u => (φ u τ p).2) (E f x (φ x τ p).1) x :=
        (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h1
      exact h2.hasDerivWithinAt
    have hb : ∀ x ∈ Icc t₀ τ, ‖E f x (φ x τ p).1‖ ≤ Cf := fun x hx => rg_E_bound hf (hs x hx) _
    have key := (convex_Icc t₀ τ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      (x := τ) (y := r) ⟨hle, le_rfl⟩ hr
    have hdist : ‖r - τ‖ ≤ τ - t₀ := by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]
    try dsimp only at key
    rw [hτ0] at key
    exact le_trans key (mul_le_mul_of_nonneg_left hdist hCf)
  have hX : ‖(φ t₀ τ p).1 - p.1‖ ≤ (‖p.2‖ + Cf * (τ - t₀)) * (τ - t₀) := by
    have hdX : ∀ x ∈ Icc t₀ τ, HasDerivWithinAt (fun x => (φ x τ p).1) ((φ x τ p).2) (Icc t₀ τ) x := by
      intro x hx
      have h1 := hφ.deriv τ hτ x (hs x hx) p
      have h2 : HasDerivAt (fun u => (φ u τ p).1) (φ x τ p).2 x :=
        (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h1
      exact h2.hasDerivWithinAt
    have hbX : ∀ x ∈ Icc t₀ τ, ‖(φ x τ p).2‖ ≤ ‖p.2‖ + Cf * (τ - t₀) := by
      intro x hx
      have h3 := norm_sub_norm_le (φ x τ p).2 p.2
      linarith [hV x hx]
    have key := (convex_Icc t₀ τ).norm_image_sub_le_of_norm_hasDerivWithin_le hdX hbX
      (x := τ) (y := t₀) ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
    try dsimp only at key
    rw [hτ0] at key
    have hdist : ‖t₀ - τ‖ = τ - t₀ := by
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hdist] at key
    exact key
  refine ⟨?_, ?_⟩
  · have h1 := norm_sub_norm_le (φ t₀ τ p).1 p.1
    linarith [hX]
  · have h1 := norm_sub_norm_le (φ t₀ τ p).2 p.2
    linarith [hV t₀ ⟨le_rfl, hle⟩]

/-- c0: backward reference. Every polynomially bounded phase point is the image of a polynomially bounded mark. -/
theorem mx_c0 (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → ∀ D : Block N, Block.Ready T pad Cf cf m₀ m₁ K CR f D →
      ∀ u ∈ Icc 0 D.tf, ∀ p : Phase, ‖p‖ ≤ (N : ℝ) ^ 6 →
        ∃ z : Phase, ref D.φ D.t₀ u z = p ∧ ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 := by
  by_cases hp : 0 < pad
  swap
  · exact ⟨0, fun f N _ D hR => absurd hR.data.pad_pos hp⟩
  obtain ⟨N₁, hN₁⟩ := mx_absorb (2 / min 1 (pad / 2)) eH 0 (by norm_num [eH, eta])
  refine ⟨max (max N₁ ⌈4 + 2 * |Cf|⌉₊) 2, fun f N hN D hR u hu p hp' => ?_⟩
  have hpad : 0 < pad := hR.data.pad_pos
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : ⌈4 + 2 * |Cf|⌉₊ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN2' : 4 + 2 * |Cf| ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN2)
  have hN3 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : (0 : ℝ) < N := by linarith
  have hm : 0 < min 1 (pad / 2) := lt_min one_pos (by linarith)
  have hsc : 2 * sc eH N ≤ min 1 (pad / 2) := by
    have h := hN₁ N hN1
    have h0 : sc 0 N = 1 := by unfold sc; simp
    rw [h0, div_mul_eq_mul_div, div_le_one hm] at h
    exact h
  have hCf : 0 ≤ Cf := le_trans (norm_nonneg _) (rg_E_bound hR.data (show D.t₀ ∈ paddedWindow T pad from
    ⟨by linarith [hR.physical.start.1], by linarith [hR.physical.start.2]⟩) (0 : Phase))
  have hCfa : |Cf| = Cf := abs_of_nonneg hCf
  rw [hCfa] at hN2'
  have hu0 : 0 ≤ u := hu.1
  have huf : u ≤ 2 * sc eH N := le_trans hu.2 hR.physical.range.2
  have hu1 : u ≤ min 1 (pad / 2) := le_trans huf hsc
  have hu1' : u ≤ 1 := le_trans hu1 (min_le_left _ _)
  have hup : u ≤ pad / 2 := le_trans hu1 (min_le_right _ _)
  have ht0 := hR.physical.start
  have h0win : D.t₀ ∈ paddedWindow T pad := ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
  have hτwin : D.t₀ + u ∈ paddedWindow T pad := ⟨by linarith [ht0.1], by linarith [ht0.2]⟩
  have hflow := hR.physical.flow
  refine ⟨D.φ D.t₀ (D.t₀ + u) p, ?_, ?_⟩
  · show D.φ (D.t₀ + u) D.t₀ (D.φ D.t₀ (D.t₀ + u) p) = p
    rw [hflow.comp (D.t₀ + u) hτwin D.t₀ h0win (D.t₀ + u) hτwin p, hflow.self (D.t₀ + u) hτwin p]
  · have hb := mx_back_bound T pad Cf cf f hR.data D.φ hflow D.t₀ (D.t₀ + u) p h0win hτwin
      (by linarith) (by linarith)
    have hsub : D.t₀ + u - D.t₀ = u := by ring
    rw [hsub] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have hp1 : ‖p.1‖ ≤ (N : ℝ) ^ 6 := le_trans (norm_fst_le p) hp'
    have hp2 : ‖p.2‖ ≤ (N : ℝ) ^ 6 := le_trans (norm_snd_le p) hp'
    have hM1 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hNr
    have hM0 : (0 : ℝ) ≤ (N : ℝ) ^ 6 := by linarith
    have hCu : Cf * u ≤ Cf := by nlinarith
    have hA : ‖p.2‖ + Cf * u ≤ (N : ℝ) ^ 6 + Cf := by linarith
    have hB : (‖p.2‖ + Cf * u) * u ≤ ((N : ℝ) ^ 6 + Cf) * 1 :=
      mul_le_mul hA hu1' hu0 (by linarith)
    have hz1 : ‖(D.φ D.t₀ (D.t₀ + u) p).1‖ ≤ 2 * (N : ℝ) ^ 6 + Cf := by linarith
    have hz2 : ‖(D.φ D.t₀ (D.t₀ + u) p).2‖ ≤ (N : ℝ) ^ 6 + Cf := by linarith
    have key1 : (4 + 2 * Cf) * (N : ℝ) ^ 6 ≤ (N : ℝ) * (N : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_right hN2' hM0
    have key2 : Cf ≤ Cf * (N : ℝ) ^ 6 := le_mul_of_one_le_right hCf hM1
    have hN7 : (N : ℝ) ^ 7 = (N : ℝ) * (N : ℝ) ^ 6 := by ring
    rw [hN7]
    nlinarith

/-- The width of the test is nonnegative. -/
lemma mx_width_nonneg {N : ℕ} (hN : (0 : ℝ) < N) (κ : Cls) (U : ℝ) (hU : 0 < U) : 0 ≤ mx_width N κ U := by
  unfold mx_width
  apply le_min
  · cases κ <;> exact (mx_sc_pos _ N hN).le
  · have hA : 0 ≤ mx_A0 N κ := by cases κ <;> first | exact mx_sc_nonneg _ N | exact le_rfl
    have hB : 0 ≤ mx_bcl N κ := by cases κ <;> exact mx_sc_nonneg _ N
    exact add_nonneg hA (div_nonneg hB (le_min zero_le_one (Real.rpow_nonneg hU.le _)))

/-- A label of class `secondary` is secondary. -/
lemma mx_cls_sec {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (m₀ : ℕ) (O : Finset (Fin N))
    (j : Fin N) (h : cls φ t₀ Z m₀ O j = .secondary) : Secondary φ t₀ Z j := by
  unfold cls at h
  split_ifs at h with h1 <;> first | exact h1 | exact absurd h (by simp)

/-- The labels of one class, of one dyadic level, lie in the tube count of the reference test. -/
lemma mx_c1_sub {N : ℕ} (D : Block N) (κ : Cls) (u U : ℝ) (X : Fin N → Pos) (p z : Phase)
    (Q : Fin N → Prop) (W : ℝ)
    (hz : ref D.φ D.t₀ u z = p) (hQ : ∀ j, D.kind j = κ → j ∉ D.O → Q j) (hW : 2000 * mx_width N κ U ≤ W) :
    (Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
      ‖X j - (D.bar u j).1‖ ≤ 1000 * mx_width N κ U ∧ ‖p.1 - X j‖ ≤ 1000 * mx_width N κ U ∧
      ‖p.2 - (D.bar u j).2‖ ≤ 8 * U) ⊆
    tubeCount D.φ D.t₀ (D.γ 0) (live D.O Q) (Icc u u) W U z := by
  intro j hj
  obtain ⟨-, hk, hO, h1, h2, h3⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hO, hQ j hk hO⟩,
    ⟨u, Set.mem_Icc.2 ⟨le_rfl, le_rfl⟩, ?_, ?_⟩⟩
  · show ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ W
    rw [hz]
    have htri := norm_sub_le_norm_sub_add_norm_sub p.1 (X j) (D.bar u j).1
    linarith
  · show ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U
    rw [hz]
    linarith [norm_nonneg (p.2 - (D.bar u j).2)]

/-- c1: one dyadic level of speeds, at most `CR logScale N` labels of the class `κ`. -/
theorem mx_c1 (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → ∀ D : Block N, Block.Ready T pad Cf cf m₀ m₁ K CR f D →
      ∀ κ : Cls, ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eWr N → U ≤ (N : ℝ) ^ 5 →
      ∀ u ∈ Icc 0 D.tf, ∀ X : Fin N → Pos, ∀ p : Phase, ‖p‖ ≤ (N : ℝ) ^ 6 →
        ((Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
          ‖X j - (D.bar u j).1‖ ≤ 1000 * mx_width N κ U ∧ ‖p.1 - X j‖ ≤ 1000 * mx_width N κ U ∧
          ‖p.2 - (D.bar u j).2‖ ≤ 8 * U).card : ℝ) ≤ CR * logScale N := by
  obtain ⟨N₀, hN₀⟩ := mx_c0 T pad Cf cf m₀ m₁ K CR
  refine ⟨max N₀ 2, fun f N hN D hR κ l U hU hU5 u hu X p hp => ?_⟩
  have hN' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨z, hz, hzN⟩ := hN₀ f N hN' D hR u hu p hp
  have hkeq : ∀ j, D.kind j = cls D.φ D.t₀ (D.γ 0) m₀ D.O j := fun j => by
    unfold Block.kind; rw [hR.m₀_eq]
  have hUpos : 0 < U := by rw [hU]; exact mul_pos (by positivity) (mx_sc_pos _ N hNp)
  have hU5' : 2 ^ l * sc eWr N ≤ (N : ℝ) ^ 5 := by rw [← hU]; exact hU5
  have hu3 : u ≤ 3 * sc eH N := le_trans hu.2 (by linarith [hR.physical.range.2, mx_sc_nonneg eH N])
  have hum : u ∈ Icc 0 (3 * sc eH N) := ⟨hu.1, hu3⟩
  have hum2 : u ∈ Icc u (3 * sc eH N) := ⟨le_rfl, hu3⟩
  have hmxnn := mx_width_nonneg hNp κ U hUpos
  have hdur : ∀ e : ℝ, u - u ≤ sc e N / (2 ^ l * sc eWr N) := fun e => by
    rw [sub_self, ← hU]; exact div_nonneg (mx_sc_nonneg _ N) hUpos.le
  cases κ with
  | primary =>
    have hT := hR.ref.tracks_alpha (2 * cStar) (Or.inr rfl) eWr (by simp) l hU5' u hum u hum2
      (hdur _) z hzN
    rw [← hU] at hT
    have hα : eb + 2 * cStar / 2 * eP = eb + cStar * eP := by ring
    have hmx : mx_width N .primary U ≤ min (sc (eh0 - 2 * cStar * eP) N)
        (sc (eb + 2 * cStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1) := by
      refine le_of_eq ?_
      show min (sc (eh0 - 2 * cStar * eP) N) (0 + sc (eb + cStar * eP) N / min 1 (U ^ (3 / 2 : ℝ))) =
        min (sc (eh0 - 2 * cStar * eP) N) (sc (eb + 2 * cStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1)
      rw [hα, zero_add, min_comm (1 : ℝ) (U ^ (3 / 2 : ℝ))]
    have hsub := mx_c1_sub D .primary u U X p z (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .primary)
      (10000 * min (sc (eh0 - 2 * cStar * eP) N) (sc (eb + 2 * cStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1))
      hz (fun j hk _ => (hkeq j).symm.trans hk) (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT
  | medium =>
    have hT := hR.ref.tracks_mid eWr (by simp) l hU5' u hum u hum2 (hdur _) z hzN
    rw [← hU] at hT
    have hmx : mx_width N .medium U ≤ midWidth N U := le_rfl
    have hsub := mx_c1_sub D .medium u U X p z (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .medium)
      (10000 * midWidth N U) hz (fun j hk _ => (hkeq j).symm.trans hk) (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT
  | secondary =>
    have hT := hR.ref.tracks .secondary eWr (by simp) l hU5' u hum u hum2 (hdur _) z hzN
    rw [← hU] at hT
    have hsc_le : sc (eh0 - aStar * eP) N ≤ sc eh0 N := by
      unfold sc; exact Real.rpow_le_rpow_of_exponent_le hNr (by norm_num [eP, eta, aStar])
    have hmx : mx_width N .secondary U ≤ tubeWidth N (sc ebs N) U := by
      show min (sc (eh0 - aStar * eP) N) (0 + sc ebs N / min 1 (U ^ (3 / 2 : ℝ))) ≤
        min (sc eh0 N) (sc ebs N / min (U ^ (3 / 2 : ℝ)) 1)
      rw [zero_add, min_comm (1 : ℝ) (U ^ (3 / 2 : ℝ))]
      exact le_min (le_trans (min_le_left _ _) hsc_le) (min_le_right _ _)
    have hsub := mx_c1_sub D .secondary u U X p z
      (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .secondary ∧
        ¬ AddMedium D.φ D.t₀ (D.γ 0) m₀ D.O j)
      (10000 * tubeWidth N (sc ebs N) U) hz
      (fun j hk hO => ⟨(hkeq j).symm.trans hk, fun hA => hA.1 (mx_cls_sec _ _ _ _ _ j ((hkeq j).symm.trans hk))⟩)
      (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT


end Proofs

end ChaosF
