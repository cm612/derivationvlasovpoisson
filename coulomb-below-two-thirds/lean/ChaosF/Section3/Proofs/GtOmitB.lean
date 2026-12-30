module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.GtOmitA
public import ChaosF.Section3.Proofs.GtOmitBMean

/-! # Contact with a second group (`gg_omit_pair`, File B)

A bad label `i` (a label of a group without a `D`-pair, which has a witness pair `j, k`: `j` in the
group of `i`, `k` in a group `K` with a `D`-pair, and `(Z j, Z k) ∈ Rc`) gives a chain: a path of
`Linked` edges from `i` to `j`, the edge `Rc` to `k`, a path to the `D`-pair of `K`, and the last
`D` edge (`gg_pair_seq`).  The witness of a group is chosen once for the whole group, so the bad
labels are covered by the groups `Ks` of the witnesses; a batch of `b₁` chains with distinct witness
groups is blocked only by a label of `O'`, which contradicts `GroupClosed`. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma ggb_eq_of_mem {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) {a b z : Fin N}
    (h1 : z ∈ group φ t₀ Z a) (h2 : z ∈ group φ t₀ Z b) : group φ t₀ Z a = group φ t₀ Z b :=
  (gga_group_eq φ t₀ Z h1).symm.trans (gga_group_eq φ t₀ Z h2)

/-- The pattern of a pair chain, in the labels `Z`. -/
lemma ggb_pattern {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (Rc D : Set (Phase × Phase)) (hDsym : ∀ z z', (z, z') ∈ D → (z', z) ∈ D)
    (hDL : ∀ z z', (z, z') ∈ D → Linked φ N t₀ z z')
    (i j k p p' : Fin N) (hij : (linkGraph φ t₀ Z).Reachable i j)
    (hk : ¬ (linkGraph φ t₀ Z).Reachable i k) (hpr : (linkGraph φ t₀ Z).Reachable k p)
    (hDpp : (Z p, Z p') ∈ D) (hpp : p ≠ p') (hjk : (Z j, Z k) ∈ Rc) :
    ∃ l n : ℕ, ∃ z : Fin (l + n + 2 + 1) → Fin N, Function.Injective z ∧ z ⟨0, by omega⟩ = i ∧
      (∀ a : Fin (l + n + 2 + 1), (a : ℕ) ≤ l → (linkGraph φ t₀ Z).Reachable i (z a)) ∧
      (∀ a : Fin (l + n + 2 + 1), l < (a : ℕ) → (linkGraph φ t₀ Z).Reachable k (z a)) ∧
      (∀ u : Fin (l + n + 2), (Z (z u.castSucc), Z (z u.succ)) ∈
        gg_pairRel {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D l n u) := by
  have hDs : ∀ a b, (fun a b => a ≠ b ∧ (Z a, Z b) ∈ D) a b →
      (fun a b => a ≠ b ∧ (Z a, Z b) ∈ D) b a :=
    fun a b h => ⟨h.1.symm, hDsym _ _ h.2⟩
  have hDG : ∀ a b, (fun a b => a ≠ b ∧ (Z a, Z b) ∈ D) a b → (linkGraph φ t₀ Z).Adj a b :=
    fun a b h => by
      unfold linkGraph
      exact (SimpleGraph.fromRel_adj _ a b).2 ⟨h.1, Or.inl (hDL _ _ h.2)⟩
  obtain ⟨l, n, z, hinj, hz0, hR1, hR2, hedge⟩ := gg_pair_seq (linkGraph φ t₀ Z)
    (fun a b => a ≠ b ∧ (Z a, Z b) ∈ D) hDs hDG i j k p p' hij hk hpr ⟨hpp, hDpp⟩ hpp
  refine ⟨l, n, z, hinj, hz0, hR1, hR2, fun u => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hedge u
  unfold gg_pairRel
  by_cases hA1 : (u : ℕ) < l
  · rw [if_pos hA1]
    rcases gga_adj_linked φ t₀ Z (e1 hA1) with h | h
    · exact h
    · exact te_linked_symm h
  · by_cases hA2 : (u : ℕ) = l
    · rw [if_neg hA1, if_pos hA2]
      obtain ⟨hz1, hz2⟩ := e2 hA2
      rw [hz1, hz2]
      exact hjk
    · by_cases hA3 : (u : ℕ) ≤ l + n
      · rw [if_neg hA1, if_neg hA2, if_pos hA3]
        rcases gga_adj_linked φ t₀ Z (e3 (by omega) hA3) with h | h
        · exact h
        · exact te_linked_symm h
      · rw [if_neg hA1, if_neg hA2, if_neg hA3]
        exact (e4 (by omega)).2

/-- The positive-`pad` case of `gg_omit_pair`. -/
theorem gg_omit_pair_pos (T pad Cf cf a : ℝ) (ha : 0 < a) (hp : 0 < pad) (m₀ : ℕ) (e ρ₁ ρ₂ : ℝ)
    (he : e + ρ₁ + ρ₂ < 0) :
    ∃ b : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ Rc D : Set (Phase × Phase), MeasurableSet Rc → MeasurableSet D →
        (∀ z z', (z, z') ∈ D → (z', z) ∈ D) → (∀ z z', (z, z') ∈ D → Linked φ N t₀ z z') →
        (∀ z, RepulsiveChaos.markLaw f t₀ {y | (z, y) ∈ Rc} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ₁ - 1))) →
        (∀ z, RepulsiveChaos.markLaw f t₀ {y | (z, y) ∈ D} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ₂ - 1))) →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → ∀ g : GTest, GtBox N g →
              (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ e →
              ∃ Ks : Finset (Fin N), Ks.card ≤ b ∧ ∀ i : Fin N, i ∉ O' → (group φ t₀ Z i).card ≤ m₀ →
                Z i ∈ gS φ t₀ g 16 →
                (¬ ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D) →
                (∃ j ∈ group φ t₀ Z i, ∃ k, k ∉ O' ∧ (group φ t₀ Z k).card ≤ m₀ ∧
                  (∃ j' ∈ group φ t₀ Z k, ∃ k' ∈ group φ t₀ Z k, j' ≠ k' ∧ (Z j', Z k') ∈ D) ∧
                  (Z j, Z k) ∈ Rc) →
                ∃ j ∈ group φ t₀ Z i, ∃ k ∈ Ks, k ∉ O' ∧ (Z j, Z k) ∈ Rc := by
  obtain ⟨Cg, N₀g, hgrid⟩ := gt_grid_valid T pad Cf cf hp 8
  obtain ⟨C₁, hC₁, N₀m, hmass⟩ := gg_mass T pad Cf cf 17 (by norm_num)
  obtain ⟨CL, hCL, N₀L, hLc⟩ := gt_linked_cost T pad Cf cf
  obtain ⟨N₀H, hNH⟩ := gm_small_H (pad / 8) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -(e + ρ₁ + ρ₂) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  obtain ⟨b₁, hb₁, Ca, hCa, N₀B, hbase⟩ :=
    gt_omit_base_sample a c ha hc0 Cg (2 * m₀ + 1) (by omega)
  refine ⟨b₁ * m₀, Ca, hCa, fun C₀ hC₀ => ?_⟩
  obtain ⟨N₀K, hK⟩ := gd_pow_eventually 0 c
    (((2 * m₀ + 1 : ℕ) : ℝ) * (((2 * m₀ + 1 : ℕ) : ℝ) * (128 * C₁ * C₀ * (max 1 CL) ^ (2 * m₀ + 1))))
    hc0
  refine ⟨N₀g + N₀m + N₀B + N₀L + N₀H + N₀K + 2, fun f hf φ hφ N hN hN2 t₀ ht₀ Rc D hRcm hDm hDsym hDL hRcc hDc => ?_⟩
  have hNg : N₀g ≤ N := by omega
  have hNm : N₀m ≤ N := by omega
  have hNB : N₀B ≤ N := by omega
  have hNL : N₀L ≤ N := by omega
  have hNH' : N₀H ≤ N := by omega
  have hNK : N₀K ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hsc := hNH N hNH' hN1
  have hsmall : 3 * sc eH N < pad := by linarith
  have hH2 : 2 * sc eH N < pad := by linarith
  have hLm : MeasurableSet {q : Phase × Phase | Linked φ N t₀ q.1 q.2} :=
    gt_linked_measurable T pad f φ hφ hp hf.T_pos t₀ ht₀ N hH2
  obtain ⟨Γ, Δ, hΓcard, -, hgrid'⟩ := hgrid f hf φ hφ N hNg t₀ ht₀
  have hGdom : ∀ g : GTest, ‖g.z.1‖ ≤ (N : ℝ) ^ 8 → ‖g.z.2‖ ≤ (N : ℝ) ^ 8 → 0 ≤ g.s → 0 ≤ g.l →
      g.s + g.l ≤ 3 * sc eH N → 1 / (N : ℝ) ^ 8 ≤ g.B → g.B ≤ g.U → g.U ≤ (N : ℝ) ^ 8 →
      ∃ g' ∈ Γ, 0 ≤ g'.s ∧ 0 ≤ g'.l ∧ 0 < g'.B ∧ g'.s + g'.l ≤ 3 * sc eH N ∧ g'.B ≤ 2 * g.B ∧
        g'.U ≤ 2 * g.U ∧ g'.B ≤ g'.U ∧ g'.l ≤ 2 * g.l + g.B / g.U ∧
        ∀ K : ℝ, 0 ≤ K → gS φ t₀ g K ⊆ gS φ t₀ g' (K + 1) := by
    intro g h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨g', hg', x1, x2, x3, x4, x5, x6, x7, x8, hK'⟩ := hgrid' g h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨g', hg', x1, x2, x3, x4, x5, x6, x7, x8, fun K hK0 => (hK' K hK0).1⟩
  obtain ⟨hprob, hprodEq⟩ :=
    dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht₀)
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) := hprob
  set F : Finset GTest := Γ.filter fun σ => GtOk N σ ∧ (N : ℝ) * gt_mq σ ≤ 128 * C₀ * (N : ℝ) ^ e with hF
  have hFmem : ∀ σ ∈ F, GtOk N σ ∧ (N : ℝ) * gt_mq σ ≤ 128 * C₀ * (N : ℝ) ^ e :=
    fun σ hσ => (Finset.mem_filter.1 hσ).2
  have hcardTy : Fintype.card ↥F ≤ (2 * N) ^ Cg := by
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans hΓcard
  have hK0' : 0 ≤ 128 * C₁ * C₀ := mul_nonneg (mul_nonneg (by norm_num) hC₁.le) hC₀.le
  have hQ1 : (1 : ℝ) ≤ max 1 CL := le_max_left _ _
  have hQ0 : (0 : ℝ) ≤ max 1 CL := le_trans zero_le_one hQ1
  have hKN := hK N hNK
  rw [sub_zero] at hKN
  have hEpos : (0 : ℝ) ≤ (N : ℝ) ^ (e + ρ₁ + ρ₂) := Real.rpow_nonneg hNpos.le _
  have hM : ∀ σ : ↥F, ∑ n ∈ Finset.range (2 * m₀ + 1), (N : ℝ) ^ (n + 1) *
      (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        (ggpE (gS φ t₀ σ.1 17) {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D n)).toReal
        ≤ (N : ℝ) ^ (-c) := by
    intro σ
    obtain ⟨hσok, hσN⟩ := hFmem σ.1 σ.2
    have hs : 0 ≤ σ.1.s := hσok.1
    have hl : 0 ≤ σ.1.l := hσok.2.1
    have hsl : σ.1.s + σ.1.l ≤ 3 * sc eH N := hσok.2.2.1
    have hB : 0 < σ.1.B := hσok.2.2.2.1
    have hBU : σ.1.B ≤ σ.1.U := hσok.2.2.2.2
    have hμS : RepulsiveChaos.markLaw f t₀ (gS φ t₀ σ.1 17) ≤ ENNReal.ofReal (C₁ * gt_mq σ.1) := by
      refine (hmass f hf φ hφ N hNm hN2 t₀ ht₀ σ.1 hs hl hsl hB hBU).1.trans
        (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      unfold gt_mq
      ring
    have hSm : MeasurableSet (gS φ t₀ σ.1 17) :=
      gm_gS_measurable T pad f φ hφ hp t₀ ht₀ σ.1 17 hs (by linarith)
    have hK0 : 0 ≤ C₁ * gt_mq σ.1 := mul_nonneg hC₁.le (gt_mq_nonneg hσok)
    have hAN : (C₁ * gt_mq σ.1) * N ≤ (128 * C₁ * C₀) * (N : ℝ) ^ e := by
      calc (C₁ * gt_mq σ.1) * N = C₁ * ((N : ℝ) * gt_mq σ.1) := by ring
        _ ≤ C₁ * (128 * C₀ * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hσN hC₁.le
        _ = (128 * C₁ * C₀) * (N : ℝ) ^ e := by ring
    have hterm : ∀ n ∈ Finset.range (2 * m₀ + 1), (N : ℝ) ^ (n + 1) *
        (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
          (ggpE (gS φ t₀ σ.1 17) {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D n)).toReal
          ≤ ((2 * m₀ + 1 : ℕ) : ℝ) * ((128 * C₁ * C₀) * ((max 1 CL) ^ (2 * m₀ + 1) * (N : ℝ) ^ (e + ρ₁ + ρ₂))) := by
      intro n hn
      have hn' : n < 2 * m₀ + 1 := Finset.mem_range.1 hn
      have key := ggp_term N hN1 (RepulsiveChaos.markLaw f t₀) (gS φ t₀ σ.1 17) hSm
        {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D hLm hRcm hDm (C₁ * gt_mq σ.1) CL ρ₁ ρ₂ e
        (128 * C₁ * C₀) hK0 hCL.le hK0' hμS (hLc f hf φ hφ N hNL hN2 t₀ ht₀) hRcc hDc hAN n
      refine key.trans ?_
      have hM0 : (0 : ℝ) ≤ ((2 * m₀ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hn1 : (n : ℝ) + 1 ≤ ((2 * m₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n + 1 ≤ 2 * m₀ + 1)
      have hQn : (max 1 CL) ^ n ≤ (max 1 CL) ^ (2 * m₀ + 1) := pow_le_pow_right₀ hQ1 (by omega)
      have hinner : (128 * C₁ * C₀) * ((max 1 CL) ^ n * (N : ℝ) ^ (e + ρ₁ + ρ₂))
          ≤ (128 * C₁ * C₀) * ((max 1 CL) ^ (2 * m₀ + 1) * (N : ℝ) ^ (e + ρ₁ + ρ₂)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQn hEpos) (by positivity)
      exact mul_le_mul hn1 hinner
        (mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hQ0 n) hEpos)) hM0
    calc ∑ n ∈ Finset.range (2 * m₀ + 1), (N : ℝ) ^ (n + 1) *
          (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
            (ggpE (gS φ t₀ σ.1 17) {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D n)).toReal
        ≤ ∑ _n ∈ Finset.range (2 * m₀ + 1), ((2 * m₀ + 1 : ℕ) : ℝ) *
            ((128 * C₁ * C₀) * ((max 1 CL) ^ (2 * m₀ + 1) * (N : ℝ) ^ (e + ρ₁ + ρ₂))) :=
          Finset.sum_le_sum hterm
      _ = (((2 * m₀ + 1 : ℕ) : ℝ) * (((2 * m₀ + 1 : ℕ) : ℝ) * (128 * C₁ * C₀ * (max 1 CL) ^ (2 * m₀ + 1)))) *
            (N : ℝ) ^ (e + ρ₁ + ρ₂) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ (e + ρ₁ + ρ₂) :=
          mul_le_mul_of_nonneg_right hKN hEpos
      _ = (N : ℝ) ^ (-c) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          rw [hc]
          ring
  obtain ⟨G, hGS, hGgood⟩ :=
    hbase N hNB f t₀ hprob hprodEq ↥F
      (fun σ n => ggpE (gS φ t₀ σ.1 17) {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D n) hcardTy hM
  refine ⟨G, hGS, fun Z hZ => ?_⟩
  obtain ⟨O, hOc, hOblock⟩ := hGgood Z hZ
  refine ⟨O, hOc, fun O' hOO' hcl g hg hgC => ?_⟩
  obtain ⟨σ0, hσΓ, hσok, hσS, hσmq⟩ := gt_dom_of_grid φ t₀ Γ hGdom g hg
  have hσle : (N : ℝ) * gt_mq σ0 ≤ 128 * C₀ * (N : ℝ) ^ e := by
    have h1 := mul_le_mul_of_nonneg_left hσmq hNpos.le
    linarith
  have hσF : σ0 ∈ F := Finset.mem_filter.2 ⟨hσΓ, hσok, hσle⟩
  set Bad : Finset (Fin N) := Finset.univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧
    Z i ∈ gS φ t₀ g 16 ∧ (¬ ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D) ∧
    ∃ j ∈ group φ t₀ Z i, ∃ k, k ∉ O' ∧ (group φ t₀ Z k).card ≤ m₀ ∧
      (∃ j' ∈ group φ t₀ Z k, ∃ k' ∈ group φ t₀ Z k, j' ≠ k' ∧ (Z j', Z k') ∈ D) ∧
      (Z j, Z k) ∈ Rc with hBad
  set Gs : Finset (Finset (Fin N)) := Bad.image (group φ t₀ Z) with hGs
  -- the witness of each group: a label of the group, and a label of a group with a `D`-pair
  have hwit : ∀ G0 : Finset (Fin N), ∃ jk : Fin N × Fin N, G0 ∈ Gs →
      (jk.1 ∈ G0 ∧ jk.2 ∉ O' ∧ (group φ t₀ Z jk.2).card ≤ m₀ ∧
        (∃ p ∈ group φ t₀ Z jk.2, ∃ p' ∈ group φ t₀ Z jk.2, p ≠ p' ∧ (Z p, Z p') ∈ D) ∧
        (Z jk.1, Z jk.2) ∈ Rc) := by
    intro G0
    by_cases hG : G0 ∈ Gs
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hG
      obtain ⟨-, -, -, -, j, hj, k, hk, hkc, hkD, hjk⟩ := (Finset.mem_filter.1 hi).2
      exact ⟨(j, k), fun _ => ⟨hj, hk, hkc, hkD, hjk⟩⟩
    · exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), fun h => absurd h hG⟩
  choose jk hjk using hwit
  have hrep : ∀ G0 : Finset (Fin N), ∃ i : Fin N, G0 ∈ Gs → i ∈ Bad ∧ group φ t₀ Z i = G0 := by
    intro G0
    by_cases h : G0 ∈ Gs
    · obtain ⟨i, hi, hiG⟩ := Finset.mem_image.1 h
      exact ⟨i, fun _ => ⟨hi, hiG⟩⟩
    · exact ⟨⟨0, by omega⟩, fun h' => absurd h' h⟩
  choose rp hrp using hrep
  set 𝒦 : Finset (Finset (Fin N)) := Gs.image (fun G0 => group φ t₀ Z (jk G0).2) with h𝒦
  have hsecP : ∀ K : Finset (Fin N), ∃ G0 : Finset (Fin N), K ∈ 𝒦 →
      (G0 ∈ Gs ∧ group φ t₀ Z (jk G0).2 = K) := by
    intro K
    by_cases hK : K ∈ 𝒦
    · obtain ⟨G0, hG0, hEq⟩ := Finset.mem_image.1 hK
      exact ⟨G0, fun _ => ⟨hG0, hEq⟩⟩
    · exact ⟨∅, fun h => absurd h hK⟩
  choose sec hsec using hsecP
  have hgrp : ∀ K ∈ 𝒦, group φ t₀ Z (rp (sec K)) = sec K := fun K hK =>
    (hrp (sec K) (hsec K hK).1).2
  have hwgr : ∀ K ∈ 𝒦, group φ t₀ Z (jk (sec K)).2 = K := fun K hK => (hsec K hK).2
  have hrpBad : ∀ K ∈ 𝒦, rp (sec K) ∈ Bad := fun K hK => (hrp (sec K) (hsec K hK).1).1
  -- the chain of each witness group
  have hchainK : ∀ K : Finset (Fin N), ∃ x : GoTup N (2 * m₀ + 1), K ∈ 𝒦 →
      (x.2 0 = rp (sec K) ∧ Function.Injective x.2 ∧
        (fun t => Z (x.2 t)) ∈ ggpE (gS φ t₀ σ0 17) {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D x.1.val ∧
        ∀ t, x.2 t ∈ group φ t₀ Z (rp (sec K)) ∪ K) := by
    intro K
    by_cases hK : K ∈ 𝒦
    · have hG0 := (hsec K hK).1
      have hwK := (hsec K hK).2
      obtain ⟨hrB, hrG⟩ := hrp (sec K) hG0
      obtain ⟨hjG, hkO, hkc, ⟨p, hp, p', hp', hpp, hpD⟩, hjkRc⟩ := hjk (sec K) hG0
      have hjI : (jk (sec K)).1 ∈ group φ t₀ Z (rp (sec K)) := by rw [hrG]; exact hjG
      have hk : ¬ (linkGraph φ t₀ Z).Reachable (rp (sec K)) (jk (sec K)).2 := by
        intro hr
        have hkI : (jk (sec K)).2 ∈ group φ t₀ Z (rp (sec K)) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩
        have hpI : p ∈ group φ t₀ Z (rp (sec K)) := by
          rw [← gga_group_eq φ t₀ Z hkI]; exact hp
        have hp'I : p' ∈ group φ t₀ Z (rp (sec K)) := by
          rw [← gga_group_eq φ t₀ Z hkI]; exact hp'
        exact (Finset.mem_filter.1 hrB).2.2.2.2.1 ⟨p, hpI, p', hp'I, hpp, hpD⟩
      obtain ⟨l, n, z, hinj, hz0, hR1, hR2, hpat⟩ := ggb_pattern φ t₀ Z Rc D hDsym hDL
        (rp (sec K)) (jk (sec K)).1 (jk (sec K)).2 p p' (Finset.mem_filter.1 hjI).2 hk
        (Finset.mem_filter.1 hp).2 hpD hpp hjkRc
      have hlen : l + n + 2 + 1 ≤ 2 * m₀ := by
        have hsub : Finset.univ.image z ⊆ group φ t₀ Z (rp (sec K)) ∪ group φ t₀ Z (jk (sec K)).2 := by
          intro y hy
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
          by_cases ha : (a : ℕ) ≤ l
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hR1 a ha⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hR2 a (by omega)⟩)
        have hc1 : (Finset.univ.image z).card = l + n + 2 + 1 := by
          rw [Finset.card_image_of_injective _ hinj]
          simp
        have hc2 := Finset.card_le_card hsub
        have hc3 := Finset.card_union_le (group φ t₀ Z (rp (sec K))) (group φ t₀ Z (jk (sec K)).2)
        have hc4 : (group φ t₀ Z (rp (sec K))).card ≤ m₀ := (Finset.mem_filter.1 hrB).2.2.1
        have hc5 : (group φ t₀ Z (jk (sec K)).2).card ≤ m₀ := hkc
        omega
      have hKgrp : ∀ y, (linkGraph φ t₀ Z).Reachable (jk (sec K)).2 y → y ∈ K := fun y hy => by
        rw [← hwK]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
      refine ⟨⟨⟨l + n + 2, by omega⟩, z⟩, fun _ => ⟨hz0, hinj, ?_, ?_⟩⟩
      · have h0 : Z (z 0) ∈ gS φ t₀ σ0 17 := by
          have hz0' : z 0 = rp (sec K) := hz0
          rw [hz0']
          exact hσS (Finset.mem_filter.1 hrB).2.2.2.1
        exact ggp_mem _ _ _ _ l n (fun t => Z (z t)) h0 hpat
      · intro t
        by_cases ht : (t : ℕ) ≤ l
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hR1 t ht⟩)
        · exact Finset.mem_union_right _ (hKgrp _ (hR2 t (by omega)))
    · exact ⟨⟨⟨0, by omega⟩, fun _ => ⟨0, by omega⟩⟩, fun h => absurd h hK⟩
  choose xs hxs using hchainK
  have hK𝒦card : 𝒦.card < b₁ := by
    by_contra hge
    push_neg at hge
    obtain ⟨T₁, hT₁𝒦, hT₁card⟩ := Finset.exists_subset_card_eq hge
    have hinjK : Set.InjOn xs T₁ := by
      intro K hK K' hK' h
      have hKm := hT₁𝒦 hK
      have hKm' := hT₁𝒦 hK'
      have e1 := (hxs K hKm).1
      have e2 := (hxs K' hKm').1
      rw [h] at e1
      have hr : rp (sec K) = rp (sec K') := e1.symm.trans e2
      have hss : sec K = sec K' :=
        (hgrp K hKm).symm.trans ((congrArg (group φ t₀ Z) hr).trans (hgrp K' hKm'))
      exact (hwgr K hKm).symm.trans
        ((congrArg (fun G => group φ t₀ Z (jk G).2) hss).trans (hwgr K' hKm'))
    have hBcard : (T₁.image xs).card = b₁ := by
      rw [Finset.card_image_of_injOn hinjK, hT₁card]
    have hbatch : GoBatch
        (fun σ n => ggpE (gS φ t₀ σ.1 17) {q : Phase × Phase | Linked φ N t₀ q.1 q.2} Rc D n)
        b₁ Z (⟨σ0, hσF⟩ : ↥F) (T₁.image xs) := by
      refine ⟨hBcard, ?_, ?_⟩
      · intro x hx
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨-, hinjx, hmem, -⟩ := hxs K (hT₁𝒦 hK)
        exact ⟨hinjx, hmem⟩
      · intro x hx y hy hxy
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨K', hK', rfl⟩ := Finset.mem_image.1 hy
        have hKK : K ≠ K' := fun h => hxy (by rw [h])
        have hKm := hT₁𝒦 hK
        have hKm' := hT₁𝒦 hK'
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        unfold goSupp at hz1 hz2
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hz1
        obtain ⟨a', -, ha'⟩ := Finset.mem_image.1 hz2
        have hA := (hxs K hKm).2.2.2 a
        have hB := (hxs K' hKm').2.2.2 a'
        rw [ha] at hA
        rw [ha'] at hB
        obtain ⟨-, -, -, ⟨p, hp, p', hp', hpp, hpD⟩, -⟩ := hjk (sec K) (hsec K hKm).1
        obtain ⟨-, -, -, ⟨q, hq, q', hq', hqq, hqD⟩, -⟩ := hjk (sec K') (hsec K' hKm').1
        rcases Finset.mem_union.1 hA with hA | hA <;> rcases Finset.mem_union.1 hB with hB | hB
        · have hsame := ggb_eq_of_mem φ t₀ Z hA hB
          have hss : sec K = sec K' := (hgrp K hKm).symm.trans (hsame.trans (hgrp K' hKm'))
          exact hKK ((hwgr K hKm).symm.trans
            ((congrArg (fun G => group φ t₀ Z (jk G).2) hss).trans (hwgr K' hKm')))
        · have hB2 : z ∈ group φ t₀ Z (jk (sec K')).2 := by rw [hwgr K' hKm']; exact hB
          have hsame := ggb_eq_of_mem φ t₀ Z hA hB2
          have hq1 : q ∈ group φ t₀ Z (rp (sec K)) := by rw [hsame]; exact hq
          have hq2 : q' ∈ group φ t₀ Z (rp (sec K)) := by rw [hsame]; exact hq'
          exact (Finset.mem_filter.1 (hrpBad K hKm)).2.2.2.2.1 ⟨q, hq1, q', hq2, hqq, hqD⟩
        · have hA2 : z ∈ group φ t₀ Z (jk (sec K)).2 := by rw [hwgr K hKm]; exact hA
          have hsame := ggb_eq_of_mem φ t₀ Z hA2 hB
          have hp1 : p ∈ group φ t₀ Z (rp (sec K')) := by rw [← hsame]; exact hp
          have hp2 : p' ∈ group φ t₀ Z (rp (sec K')) := by rw [← hsame]; exact hp'
          exact (Finset.mem_filter.1 (hrpBad K' hKm')).2.2.2.2.1 ⟨p, hp1, p', hp2, hpp, hpD⟩
        · have hA2 : z ∈ group φ t₀ Z (jk (sec K)).2 := by rw [hwgr K hKm]; exact hA
          have hB2 : z ∈ group φ t₀ Z (jk (sec K')).2 := by rw [hwgr K' hKm']; exact hB
          have hsame := ggb_eq_of_mem φ t₀ Z hA2 hB2
          exact hKK ((hwgr K hKm).symm.trans (hsame.trans (hwgr K' hKm')))
    obtain ⟨x, hxB, j, hj⟩ := hOblock ⟨σ0, hσF⟩ (T₁.image xs) hbatch
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hxB
    have hKm := hT₁𝒦 hK
    have hO' : (xs K).2 j ∈ O' := hOO' hj
    have hlab := (hxs K hKm).2.2.2 j
    have hcl' := hcl ((xs K).2 j) hO'
    rcases Finset.mem_union.1 hlab with h1 | h1
    · have hmem : rp (sec K) ∈ group φ t₀ Z ((xs K).2 j) := by
        rw [gga_group_eq φ t₀ Z h1]
        exact gga_self φ t₀ Z _
      exact (Finset.mem_filter.1 (hrpBad K hKm)).2.1 (hcl' hmem)
    · have h1' : (xs K).2 j ∈ group φ t₀ Z (jk (sec K)).2 := by rw [hwgr K hKm]; exact h1
      have hmem : (jk (sec K)).2 ∈ group φ t₀ Z ((xs K).2 j) := by
        rw [gga_group_eq φ t₀ Z h1']
        exact gga_self φ t₀ Z _
      exact (hjk (sec K) (hsec K hKm).1).2.1 (hcl' hmem)
  refine ⟨𝒦.biUnion id, ?_, fun i hiO hcard hZi hnoD hW => ?_⟩
  · calc (𝒦.biUnion id).card ≤ 𝒦.card * m₀ := by
          apply Finset.card_biUnion_le_card_mul
          intro K hK
          obtain ⟨G0, hG0, hEq⟩ := Finset.mem_image.1 hK
          show K.card ≤ m₀
          rw [← hEq]
          exact (hjk G0 hG0).2.2.1
      _ ≤ b₁ * m₀ := Nat.mul_le_mul_right m₀ (le_of_lt hK𝒦card)
  · have hiBad : i ∈ Bad := Finset.mem_filter.2 ⟨Finset.mem_univ _, hiO, hcard, hZi, hnoD, hW⟩
    have hG0 : group φ t₀ Z i ∈ Gs := Finset.mem_image.2 ⟨i, hiBad, rfl⟩
    have hK𝒦 : group φ t₀ Z (jk (group φ t₀ Z i)).2 ∈ 𝒦 :=
      Finset.mem_image.2 ⟨group φ t₀ Z i, hG0, rfl⟩
    refine ⟨(jk (group φ t₀ Z i)).1, (hjk (group φ t₀ Z i) hG0).1, (jk (group φ t₀ Z i)).2, ?_,
      (hjk (group φ t₀ Z i) hG0).2.1, (hjk (group φ t₀ Z i) hG0).2.2.2.2⟩
    exact Finset.mem_biUnion.2 ⟨_, hK𝒦, gga_self φ t₀ Z _⟩

/-- **Contact with a second group** (`gg_omit_pair`). -/
theorem gg_omit_pair (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ : ℕ) (e ρ₁ ρ₂ : ℝ)
    (he : e + ρ₁ + ρ₂ < 0) :
    ∃ b : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ Rc D : Set (Phase × Phase), MeasurableSet Rc → MeasurableSet D →
        (∀ z z', (z, z') ∈ D → (z', z) ∈ D) → (∀ z z', (z, z') ∈ D → Linked φ N t₀ z z') →
        (∀ z, RepulsiveChaos.markLaw f t₀ {y | (z, y) ∈ Rc} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ₁ - 1))) →
        (∀ z, RepulsiveChaos.markLaw f t₀ {y | (z, y) ∈ D} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ₂ - 1))) →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → ∀ g : GTest, GtBox N g →
              (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ e →
              ∃ Ks : Finset (Fin N), Ks.card ≤ b ∧ ∀ i : Fin N, i ∉ O' → (group φ t₀ Z i).card ≤ m₀ →
                Z i ∈ gS φ t₀ g 16 →
                (¬ ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D) →
                (∃ j ∈ group φ t₀ Z i, ∃ k, k ∉ O' ∧ (group φ t₀ Z k).card ≤ m₀ ∧
                  (∃ j' ∈ group φ t₀ Z k, ∃ k' ∈ group φ t₀ Z k, j' ≠ k' ∧ (Z j', Z k') ∈ D) ∧
                  (Z j, Z k) ∈ Rc) →
                ∃ j ∈ group φ t₀ Z i, ∃ k ∈ Ks, k ∉ O' ∧ (Z j, Z k) ∈ Rc := by
  by_cases hp : 0 < pad
  · exact gg_omit_pair_pos T pad Cf cf a ha hp m₀ e ρ₁ ρ₂ he
  · exact ⟨0, 1, one_pos, fun C₀ _ => ⟨0, fun f hf => absurd hf.pad_pos hp⟩⟩

end ChaosF.Proofs
