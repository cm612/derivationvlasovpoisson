module

public import ChaosF.Section3.Proofs.GtOmitF8
public import ChaosF.Section3.Proofs.GtAllMain
public import ChaosF.Section3.Proofs.GtBig
public import ChaosF.Section3.Proofs.GtMarksMain

/-! # The proof of `groups_tests` (`GtFinal`)

The labels outside the union `O` of the groups of the exceptional labels satisfy all the tests
`RefTests`: the tests of all marks (`gg_all`), of the marks of the sparse families (`gg_marks`),
and of the omitted classes (`gg_omit`); the groups of size above `100` form the set `Ob`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

lemma gf_group_eq {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) {i j : Fin N}
    (h : j ∈ group φ t₀ Z i) : group φ t₀ Z j = group φ t₀ Z i := by
  have hij : (linkGraph φ t₀ Z).Reachable i j := by simpa [group] using h
  ext k
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk => hij.trans hk, fun hk => hij.symm.trans hk⟩

lemma gf_self_mem {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i : Fin N) :
    i ∈ group φ t₀ Z i := by
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
  exact SimpleGraph.Reachable.refl i

lemma gf_live_mono {N : ℕ} (O : Finset (Fin N)) (Q Q' : Fin N → Prop) (h : ∀ j, Q j → Q' j) :
    live O Q ⊆ live O Q' := by
  intro j hj
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, h j hj.2⟩

lemma gf_tube_card_mono {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (J J' : Finset (Fin N)) (h : J ⊆ J') (I : Set ℝ) (w U : ℝ) (z : Phase) :
    ((tubeCount φ t₀ Z J I w U z).card : ℝ) ≤ ((tubeCount φ t₀ Z J' I w U z).card : ℝ) := by
  have hs : tubeCount φ t₀ Z J I w U z ⊆ tubeCount φ t₀ Z J' I w U z := by
    intro x hx
    simp only [tubeCount, Finset.mem_filter] at hx ⊢
    exact ⟨h hx.1, hx.2⟩
  exact_mod_cast Finset.card_le_card hs

/-- **The three classes of groups** (`groups:tests`): outside an exceptional event of the prescribed confidence there is a union `O` of groups with `O_a(p)` labels such that every test holds for the
labels outside `O`, and also outside any larger union of groups `O'` (with the classes recomputed).  Later omissions of whole groups therefore keep all tests.  The bound `m₀`
of the sizes and the constant `C_a` do not depend on the constant `C₁` in `k ≤ C₁ p` (it is `C_*`, chosen after them). -/
theorem groups_tests_proof (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ m₀ : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ K C₁ : ℝ, 0 < K → 1 ≤ C₁ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
          GroupClosed φ t₀ Z O ∧ ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → RefTests φ t₀ β k Z m₀ K C O' := by
  obtain ⟨Ca₁, hCa₁, Cal, hCal, N₀al, hall⟩ := gg_all T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Ca₃, hCa₃, hmarks⟩ := gg_marks T pad Cf cf (a + 1) (by linarith)
  obtain ⟨N₀b, hbig⟩ := gg_big T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Ca₄, hCa₄, hom⟩ := gg_omit T pad Cf cf (a + 1) (by linarith) 100
  refine ⟨100, 1 + 100 * (Ca₁ + Ca₃ + Ca₄), by linarith, fun K C₁ hK hC₁ => ?_⟩
  obtain ⟨Cm, hCm, N₀m, hmk⟩ := hmarks C₁ hC₁
  obtain ⟨Cω, hCω, N₀ω, hω⟩ := hom K hK
  refine ⟨Cal + Cm + Cω, by linarith, N₀al + N₀m + N₀b + N₀ω + 2, ?_⟩
  intro β hβ f hf φ hφ N hN hN2 t₀ ht₀ k hk1 hk2
  have hL : 0 ≤ logScale N := by linarith [(gt_L_facts N hN2).1]
  have hCle1 : Cal ≤ Cal + Cm + Cω := by linarith
  have hCle2 : Cω ≤ Cal + Cm + Cω := by linarith
  have hCle3 : Cm ≤ Cal + Cm + Cω := by linarith
  obtain ⟨G₁, hG₁, hO₁⟩ := hall f hf φ hφ N (by omega) hN2 t₀ ht₀
  obtain ⟨G₂, hG₂, hO₂⟩ := hmk β hβ f hf φ hφ N (by omega) hN2 t₀ ht₀ k hk1 hk2
  obtain ⟨G₃, hG₃, hO₃⟩ := hbig f hf φ hφ N (by omega) hN2 t₀ ht₀
  obtain ⟨G₄, hG₄, hO₄⟩ := hω f hf φ hφ N (by omega) hN2 t₀ ht₀
  have hI1 : SampleGood (a + 1) 1 (productLaw f t₀ N) (G₁ ∩ G₂) :=
    gf_inter_good hN2 (a + 1) (productLaw f t₀ N) G₁ G₂ hG₁ hG₂
  have hI2 : SampleGood (a + 1) 1 (productLaw f t₀ N) (G₃ ∩ G₄) :=
    gf_inter_good hN2 (a + 1) (productLaw f t₀ N) G₃ G₄ hG₃ hG₄
  refine ⟨(G₁ ∩ G₂) ∩ (G₃ ∩ G₄), gf_inter_good hN2 a (productLaw f t₀ N) _ _ hI1 hI2, ?_⟩
  rintro Z ⟨⟨hZ1, hZ2⟩, hZ3, hZ4⟩
  obtain ⟨O₁, hO₁c, hO₁G⟩ := hO₁ Z hZ1
  obtain ⟨O₂, hO₂c, hO₂G⟩ := hO₂ Z hZ2
  obtain ⟨O₄, hO₄c, hO₄G⟩ := hO₄ Z hZ4
  have hB3 := hO₃ Z hZ3
  obtain ⟨Ob, hOb⟩ : ∃ Ob : Finset (Fin N), Ob = Finset.univ.filter fun i => 100 < (group φ t₀ Z i).card :=
    ⟨_, rfl⟩
  rw [← hOb] at hB3
  have hmemOb : ∀ i, i ∈ Ob ↔ 100 < (group φ t₀ Z i).card := by
    intro i; rw [hOb]; simp
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin N), S = (O₁ ∪ O₂ ∪ O₄).filter fun i => (group φ t₀ Z i).card ≤ 100 :=
    ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin N), O = Ob ∪ S.biUnion fun i => group φ t₀ Z i := ⟨_, rfl⟩
  have hSc : S.card ≤ O₁.card + O₂.card + O₄.card := by
    rw [hS]
    have h1 := Finset.card_union_le (O₁ ∪ O₂) O₄
    have h2 := Finset.card_union_le O₁ O₂
    have h3 := Finset.card_filter_le (O₁ ∪ O₂ ∪ O₄) (fun i => (group φ t₀ Z i).card ≤ 100)
    omega
  have hbiU : (S.biUnion fun i => group φ t₀ Z i).card ≤ 100 * S.card := by
    calc (S.biUnion fun i => group φ t₀ Z i).card ≤ ∑ i ∈ S, (group φ t₀ Z i).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ i ∈ S, 100 := by
          apply Finset.sum_le_sum
          intro i hi
          rw [hS] at hi
          exact (Finset.mem_filter.1 hi).2
      _ = 100 * S.card := by simp [mul_comm]
  have hcardN : O.card ≤ Ob.card + 100 * (O₁.card + O₂.card + O₄.card) := by
    rw [hO]
    have h1 := Finset.card_union_le Ob (S.biUnion fun i => group φ t₀ Z i)
    omega
  have hcardR : (O.card : ℝ) ≤ (Ob.card : ℝ) + 100 * ((O₁.card : ℝ) + O₂.card + O₄.card) := by
    exact_mod_cast hcardN
  have hO₀ : ∀ i, i ∈ O₁ ∪ O₂ ∪ O₄ → i ∈ O := by
    intro i hi
    rw [hO]
    by_cases hsm : (group φ t₀ Z i).card ≤ 100
    · have hiS : i ∈ S := by
        rw [hS]; exact Finset.mem_filter.2 ⟨hi, hsm⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hiS, gf_self_mem φ t₀ Z i⟩)
    · exact Finset.mem_union_left _ ((hmemOb i).2 (not_le.1 hsm))
  have hsub1 : O₁ ⊆ O := fun i hi => hO₀ i (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  have hsub2 : O₂ ⊆ O := fun i hi => hO₀ i (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
  have hsub4 : O₄ ⊆ O := fun i hi => hO₀ i (Finset.mem_union_right _ hi)
  refine ⟨O, ?_, ?_, ?_⟩
  · have e : (1 + 100 * (Ca₁ + Ca₃ + Ca₄)) * likelihoodScale N =
        likelihoodScale N + 100 * (Ca₁ * likelihoodScale N) + 100 * (Ca₃ * likelihoodScale N) +
          100 * (Ca₄ * likelihoodScale N) := by ring
    rw [e]
    linarith
  · intro i hi j hj
    rw [hO, Finset.mem_union] at hi
    rcases hi with hi | hi
    · rw [hO]
      apply Finset.mem_union_left
      have hgj : group φ t₀ Z j = group φ t₀ Z i := gf_group_eq φ t₀ Z hj
      exact (hmemOb j).2 (by rw [hgj]; exact (hmemOb i).1 hi)
    · obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.1 hi
      have hgi : group φ t₀ Z i = group φ t₀ Z s := gf_group_eq φ t₀ Z his
      rw [hO]
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.2 ⟨s, hs, by rw [← hgi]; exact hj⟩
  · intro O' hOO' hGC'
    have h1 : O₁ ⊆ O' := hsub1.trans hOO'
    have h2 : O₂ ⊆ O' := hsub2.trans hOO'
    have h4 : O₄ ⊆ O' := hsub4.trans hOO'
    have hsz : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ 100 := by
      intro i hi
      by_contra hc
      exact hi (hOO' (by rw [hO]; exact Finset.mem_union_left _ ((hmemOb i).2 (not_le.1 hc))))
    have hA := hO₁G O' h1
    have hM := hO₂G O' h2
    have hW := hO₄G O' h4 hGC' (fun i hi => ⟨hsz i hi, hA.speed i hi⟩)
    refine ⟨hsz, hA.speed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu x
      exact (hA.ball u hu x).trans (mul_le_mul_of_nonneg_right hCle1 (pow_nonneg hL 3))
    · intro u hu x
      exact (hW.ball_medium u hu x).trans hCle2
    · intro u hu x
      exact (hW.ball_secondary u hu x).trans hCle2
    · intro κ e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
      cases κ
      · exact le_trans (gf_tube_card_mono φ t₀ Z _ _ (gf_live_mono O' _ (fun _ => True) (fun _ _ => trivial))
          (Icc u₁ u₂) _ U z)
          ((hA.tracks e he l hU5 u₁ hu₁ u₂ hu₂ hdiv z hz).trans (mul_le_mul_of_nonneg_right hCle1 hL))
      · exact (hW.tracks_med e he l hU5 u₁ hu₁ u₂ hu₂ hdiv z hz).trans (mul_le_mul_of_nonneg_right hCle2 hL)
      · exact (hW.tracks_sec e he l hU5 u₁ hu₁ u₂ hu₂ hdiv z hz).trans (mul_le_mul_of_nonneg_right hCle2 hL)
    · intro α hα e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
      exact le_trans (gf_tube_card_mono φ t₀ Z _ _ (gf_live_mono O' _ (fun _ => True) (fun _ _ => trivial))
          (Icc u₁ u₂) _ U z)
          ((hA.tracks_alpha α hα e he l hU5 u₁ hu₁ u₂ hu₂ hdiv z hz).trans (mul_le_mul_of_nonneg_right hCle1 hL))
    · intro l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
      exact (hA.tracks_short l hU5 u₁ hu₁ u₂ hu₂ hdiv z hz).trans (mul_le_mul_of_nonneg_right hCle1 hL)
    · intro e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
      exact (hW.tracks_mid e he l hU5 u₁ hu₁ u₂ hu₂ hdiv z hz).trans (mul_le_mul_of_nonneg_right hCle2 hL)
    · intro e he l U hUm hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
      exact (hW.tracks_add e he l hUm hU5 u₁ hu₁ u₂ hu₂ hdiv z hz).trans (mul_le_mul_of_nonneg_right hCle2 hL)
    · intro V hV n hn c
      have h := hM V hV n hn c
      by_cases hM0 : 0 ≤ markMean (params β N k) N V
      · exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle3 (pow_nonneg hL 40)) hM0)
      · exfalso
        have hneg : Cm * logScale N ^ 40 * markMean (params β N k) N V < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hCm (pow_pos (by linarith [(gt_L_facts N hN2).1]) 40)) (lt_of_not_ge hM0)
        exact absurd (h.trans_lt hneg) (not_lt.2 (Nat.cast_nonneg _))

end ChaosF.Proofs
