module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.ListCountsAux
public import ChaosF.Section3.Proofs.ListNum
public import ChaosF.Section3.Proofs.ListMean
public import ChaosF.Section3.Proofs.GroupOmit
public import ChaosF.Section3.Proofs.OneList

/-! # The list counts (Job 3, `list_counts_proof`)

For each fixed `K κ c₁ m m₀`, the constant `C = 2` and the level `N₀` give, outside an event of
probability `≤ exp(-a p)` with `p = likelihoodScale N`, a set `O` of fewer than `2p` labels such that
every list pair of `ListOK` has at most `2 p sc(-κ eP) N` live or tree counts. The argument: the lists
are replaced by types in the finite set `lc_Ty` (`lc_dom`), the expected number of batches is bounded
by `lm_mean`, and the omission lemma `group_omit_proof` applies on the product law. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

lemma lcm_L_nonneg (N : ℕ) : 0 ≤ likelihoodScale N := by
  unfold likelihoodScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma lcm_sc_nonneg (e : ℝ) (N : ℕ) : 0 ≤ sc e N := by
  unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem list_counts_proof (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ K κ c₁ : ℝ, 0 < K → 0 < κ → κ ≤ 1 → 0 < c₁ → ∀ m m₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase,
        ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧ ListOK φ t₀ Z O m m₀ K κ c₁ C := by
  refine ⟨2, by norm_num, fun K κ c₁ hK hκ hκ1 hc₁ m m₀ => ?_⟩
  have hm₀1 : 1 ≤ max m₀ 1 := le_max_right _ _
  have hm₀m : m₀ ≤ max m₀ 1 := le_max_left _ _
  obtain ⟨C₂, hC₂, NL, hNL⟩ :=
    lm_mean T pad Cf cf K (c₁ / 2) hK (by linarith) (ld_m' m + 2) (max m₀ 1)
  have hCm : (0 : ℝ) ≤ 2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4) := by positivity
  obtain ⟨NLn, hNLn⟩ :=
    ln_numeric a κ (2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4)) (1025 * C₂)
      (max m₀ 1) ha hκ hκ1 hCm (by linarith) hm₀1
  obtain ⟨NT, hNT⟩ := ol_thresh pad (max Cf 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  obtain ⟨N₁, hN₁⟩ := lca_thr (ld_m' m) c₁ hc₁
  refine ⟨2, by norm_num, NL + NLn + NT + N₁, fun f hf φ hφ N hN hN2 t₀ ht => ?_⟩
  have hN_L : NL ≤ N := by omega
  have hN_Ln : NLn ≤ N := by omega
  have hN_T : NT ≤ N := by omega
  have hN_1 : N₁ ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hε0 : 0 < vc_eps N (ld_m' m) := by
    unfold vc_eps
    apply div_pos one_pos
    apply mul_pos (pow_pos hNr 3)
    exact pow_pos (pow_pos hNr _) 3
  haveI hμ : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)).1
  have hprodEq : RepulsiveChaos.productLaw f t₀ N =
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)).2 N
  obtain ⟨hH1, hHpad, hHg0, hH0⟩ := hNT N hN_T hN2 hf.pad_pos
  have hmx : max 1 (max Cf 1) = max 1 Cf := by rw [max_comm Cf 1, ← max_assoc, max_self]
  have hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21 := by rw [← hmx]; exact hHg0
  obtain ⟨hεsm, -⟩ := ld_eps_small (m := m) (m' := ld_m' m) hN2 (ld_m'_ge m)
  obtain ⟨hthr1, hthr2⟩ := hN₁ N hN_1 hN2
  -- the probability parameters
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = ⌈likelihoodScale N * sc (-κ * eP) N⌉₊ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌈likelihoodScale N / (((max m₀ 1 : ℕ) : ℝ) * (b : ℝ))⌉₊ := ⟨_, rfl⟩
  obtain ⟨A₀, hA⟩ : ∃ A₀ : ℝ, A₀ = likelihoodScale N * sc (-(2 * κ) * eP) N := ⟨_, rfl⟩
  obtain ⟨hb1, hbU, hr1, hrU, hA9, hAL, hLN, hfin⟩ := hNLn N hN_Ln b r A₀ hb hr hA
  have hL0 : 0 ≤ likelihoodScale N := lcm_L_nonneg N
  have hsc0 : 0 ≤ sc (-κ * eP) N := lcm_sc_nonneg _ N
  have hA0 : 0 ≤ A₀ := by rw [hA]; exact mul_nonneg hL0 (lcm_sc_nonneg _ N)
  have hMnn : 0 ≤ 1025 * C₂ * A₀ := mul_nonneg (by linarith) hA0
  -- the types and the group
  let E : ↥(lc_Ty φ t₀ N m A₀) → (n : ℕ) → Set (Fin (n + 1) → Phase) :=
    fun σ n => lcE φ t₀ N K (c₁ / 2) σ.1.1 σ.1.2.1 σ.1.2.2 n
  have hM : ∀ σ : ↥(lc_Ty φ t₀ N m A₀), ∑ n ∈ Finset.range (max m₀ 1), (N : ℝ) ^ (n + 1) *
      (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀) (E σ n)).toReal ≤
        1025 * C₂ * A₀ := by
    intro σ
    obtain ⟨hpos, hcond, hsumσ⟩ := (Finset.mem_filter.1 σ.2).2
    have hlm := hNL f hf φ hφ N hN_L hN2 t₀ ht σ.1.1 σ.1.2.1 σ.1.2.2 hpos hcond
    calc _ ≤ C₂ * ((N : ℝ) * ∑ τ ∈ σ.1.1, ∑ τ' ∈ σ.1.2.1, τ.meanSharp σ.1.2.2 τ') := hlm
      _ ≤ C₂ * (1025 * A₀) := mul_le_mul_of_nonneg_left hsumσ hC₂.le
      _ = 1025 * C₂ * A₀ := by ring
  obtain ⟨G, hGmeas, hGbd, hG⟩ :=
    group_omit_proof (RepulsiveChaos.markLaw f t₀) (Ty := ↥(lc_Ty φ t₀ N m A₀)) (N := N)
      (m₀ := max m₀ 1) hm₀1 E (1025 * C₂ * A₀) hMnn hM b r (by omega) hr1
  refine ⟨G, ⟨hGmeas, ?_⟩, fun Z hZ => ?_⟩
  · rw [hprodEq]
    refine hGbd.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcardb : ((lc_Ty φ t₀ N m A₀).card : ℝ) ≤
        Real.exp ((2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4)) * logScale N * (1 + A₀)) :=
      lc_card φ t₀ N m A₀ hN2 hA0
    have hpow : ((Fintype.card ↥(lc_Ty φ t₀ N m A₀) : ℕ) : ℝ) ^ r ≤
        Real.exp ((2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4)) * logScale N * (1 + A₀) * r) := by
      rw [Fintype.card_coe]
      calc ((lc_Ty φ t₀ N m A₀).card : ℝ) ^ r
          ≤ (Real.exp ((2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4)) * logScale N * (1 + A₀))) ^ r :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcardb r
        _ = Real.exp ((2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4)) * logScale N * (1 + A₀) * r) := by
            rw [ln_exp_pow]; congr 1; ring
    have hxy : Real.exp 1 * (1025 * C₂ * A₀) / (b : ℝ) = Real.exp 1 * (1025 * C₂) * A₀ / (b : ℝ) := by ring
    rw [hxy, one_mul, neg_mul]
    calc ((Fintype.card ↥(lc_Ty φ t₀ N m A₀) : ℕ) : ℝ) ^ r * (Real.exp 1 * (1025 * C₂) * A₀ / (b : ℝ)) ^ (r * b)
        ≤ Real.exp ((2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4)) * logScale N * (1 + A₀) * r) *
            (Real.exp 1 * (1025 * C₂) * A₀ / (b : ℝ)) ^ (r * b) :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg (div_nonneg
            (mul_nonneg (mul_nonneg (Real.exp_pos 1).le (by linarith)) hA0) (Nat.cast_nonneg _)) _)
      _ ≤ Real.exp (-(a * likelihoodScale N)) := hfin
  · obtain ⟨O, hOlt, hOs⟩ := hG Z hZ
    have hOr : (O.card : ℝ) < (r : ℝ) * b * ((max m₀ 1 : ℕ) : ℝ) := by exact_mod_cast hOlt
    refine ⟨O, by linarith, ?_⟩
    intro L₁ L₂ D' hL hD'raw hc1 hc2 hsum
    rw [← hA] at hc1 hc2 hsum
    have hcv : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
      rw [Real.rpow_neg hNr.le, Real.rpow_natCast]
    rw [hcv] at hD'raw
    have hD'0 : 0 ≤ D' := le_trans (inv_nonneg.2 (pow_nonneg hNr.le _)) hD'raw
    have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1r
    have hXpos : (0 : ℝ) < (N : ℝ) ^ m := pow_pos hNr m
    rcases le_or_gt D' 1 with hD1 | hD1
    · -- the short-separation case
      obtain ⟨Λ₁, Λ₂, hΛ1, hΛ2, hok, hgm, hsumL, hhit⟩ :=
        lc_dom hf hφ ht hN2 hK hH1 hHpad hHg hH0 hD'raw L₁ L₂ hL hA0 hc1 hc2 hsum
      obtain ⟨hD0lo, hD0hi, hD0up⟩ := ld_D0_bounds hX1 hε0 hεsm hD'raw
      have hD₀pos : 0 < ld_D0 (vc_eps N (ld_m' m)) D' := by
        have : 0 < ((N : ℝ) ^ m)⁻¹ / 2 := div_pos (inv_pos.2 hXpos) two_pos
        linarith
      have hσmem : (Λ₁, Λ₂, ld_D0 (vc_eps N (ld_m' m)) D') ∈ lc_Ty φ t₀ N m A₀ :=
        lc_mem φ t₀ N m A₀ _ Λ₁ Λ₂ (fun τ hτ => hgm τ (Finset.mem_union_left _ hτ))
          (fun τ hτ => hgm τ (Finset.mem_union_right _ hτ))
          (le_trans (by exact_mod_cast hΛ1) hc1) (le_trans (by exact_mod_cast hΛ2) hc2)
          (lc_D0_mem N m D' hD'0 hD1 hε0) hD₀pos hok (hsumL.trans hA9)
      set σ₀ : ↥(lc_Ty φ t₀ N m A₀) := ⟨(Λ₁, Λ₂, ld_D0 (vc_eps N (ld_m' m)) D'), hσmem⟩ with hσ₀
      have hO_live : ∀ j, (∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)) →
          (fun _ : Fin 1 => Z j) ∈ E σ₀ 0 := by
        intro j hj
        obtain ⟨τ₁, h1, τ₂, h2, hH⟩ := hhit (Z j) (Z j) hj
        exact ⟨τ₁, h1, τ₂, h2, hH⟩
      refine ⟨?_, ?_⟩
      · have hlive := lca_live (by omega) E b Z O hOs σ₀ _ hO_live
        have hcast : ((live O fun j => ∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)).card : ℝ) < b := by
          exact_mod_cast hlive
        have e : 2 * likelihoodScale N * sc (-κ * eP) N = 2 * (likelihoodScale N * sc (-κ * eP) N) := by ring
        rw [e]
        exact le_of_lt (lt_of_lt_of_le hcast hbU)
      · intro hthr 𝒯 hdisj hT
        have hD₀thr : ¬ ld_D0 (vc_eps N (ld_m' m)) D' < sc (2 * eH) N * (N : ℝ) ^ (c₁ / 2) := by
          push_neg
          linarith
        have hX : ∀ Tr ∈ 𝒯, ∃ x : GoTup N (max m₀ 1), goSupp x = Tr ∧ Function.Injective x.2 ∧
            (fun j => Z (x.2 j)) ∈ E σ₀ x.1.val := by
          intro Tr hTr
          obtain ⟨hdO, hTree, hit'⟩ := hT Tr hTr
          obtain ⟨hne, hcardm, hconn⟩ := hTree
          obtain ⟨n, hn⟩ : ∃ n, Tr.card = n + 1 := ⟨Tr.card - 1, by have := Finset.card_pos.2 hne; omega⟩
          have hnlt : n < max m₀ 1 := by omega
          obtain ⟨j, hj, j', hj', τ, hτ, τ', hτ', hH⟩ := hit'
          obtain ⟨σ₁, h1, σ₂, h2, hH'⟩ := hhit (Z j) (Z j') ⟨τ, hτ, τ', hτ', hH⟩
          obtain ⟨t, hti, hrange, hmem⟩ :=
            lcn_tree_mem (φ := φ) (t₀ := t₀) (K := K) (c₁ := c₁ / 2) (D₀ := ld_D0 (vc_eps N (ld_m' m)) D')
              Z Λ₁ Λ₂ n Tr hn hconn hD₀thr ⟨j, hj, j', hj', σ₁, h1, σ₂, h2, hH'⟩
          refine ⟨⟨⟨n, hnlt⟩, t⟩, ?_, hti, hmem⟩
          unfold goSupp
          exact Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange])
        have hTO : ∀ Tr ∈ 𝒯, ∀ j ∈ Tr, j ∉ O := fun Tr hTr j hj => Finset.disjoint_left.1 (hT Tr hTr).1 hj
        have hlt := lca_gen (by omega) (by omega) E b Z O hOs σ₀ 𝒯 hdisj hTO hX
        have hcast : ((𝒯.card : ℕ) : ℝ) < b := by exact_mod_cast hlt
        have e : 2 * likelihoodScale N * sc (-κ * eP) N = 2 * (likelihoodScale N * sc (-κ * eP) N) := by ring
        rw [e]
        exact le_of_lt (lt_of_lt_of_le hcast hbU)
    · -- the long-separation case: no double visit
      have h3 : 3 * sc eH N ≤ 1 := hH1
      constructor
      · have hz : (live O fun j => ∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' (Z j) (Z j)).card = 0 := by
          rw [Finset.card_eq_zero]
          ext j
          simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨-, τ, hτ, τ', hτ', hH⟩
          exact lca_hit_small (hL τ (Finset.mem_union_left _ hτ)).1 (hL τ' (Finset.mem_union_right _ hτ')).1 hD1 h3 hH
        rw [hz, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (by norm_num) hL0) (lcm_sc_nonneg _ N)
      · intro _ 𝒯 _ hT
        rcases 𝒯.eq_empty_or_nonempty with hemp | ⟨T₀, hT₀⟩
        · rw [hemp, Finset.card_empty, Nat.cast_zero]
          exact mul_nonneg (mul_nonneg (by norm_num) hL0) (lcm_sc_nonneg _ N)
        · exfalso
          obtain ⟨-, -, hit⟩ := hT T₀ hT₀
          obtain ⟨j, -, j', -, τ, hτ, τ', hτ', hH⟩ := hit
          exact lca_hit_small (hL τ (Finset.mem_union_left _ hτ)).1 (hL τ' (Finset.mem_union_right _ hτ')).1 hD1 h3 hH

end ChaosF.Proofs
