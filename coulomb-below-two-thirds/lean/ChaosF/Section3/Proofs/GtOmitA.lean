module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.GtOmitAMean
public import ChaosF.Section3.Proofs.GtOmitBase
public import ChaosF.Section3.Proofs.GtOmitVel
public import ChaosF.Section3.Proofs.GtGridValid
public import ChaosF.Section3.Proofs.GtAllBase
public import ChaosF.Section3.Proofs.GtAllVC
public import ChaosF.Section3.Proofs.GtMeas
public import ChaosF.Section3.Proofs.TreeEnum

/-! # Chains inside a group (`gg_omit_chain`, File A)

The labels `i` with a pair `j ≠ k` of the group of `i` joined by `D` (a `D`-pair in the group) are
few.  For a bad label `i`, `gg_path` gives a chain of `Linked` edges from `i` to the `D`-pair, which
lies in the group of `i`.  Two bad labels in different groups give disjoint chains; a family of
`b₁` of them is a batch of `gt_omit_base_sample`, whose blocking label would lie in `O'`. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma gga_group_eq {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) {i j : Fin N}
    (h : j ∈ group φ t₀ Z i) : group φ t₀ Z j = group φ t₀ Z i := by
  have hr : (linkGraph φ t₀ Z).Reachable i j := (Finset.mem_filter.1 h).2
  ext k
  simp only [group, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk => hr.trans hk, fun hk => hr.symm.trans hk⟩

lemma gga_self {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (i : Fin N) :
    i ∈ group φ t₀ Z i :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩

lemma gga_adj_linked {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) {a b : Fin N}
    (h : (linkGraph φ t₀ Z).Adj a b) : Linked φ N t₀ (Z a) (Z b) ∨ Linked φ N t₀ (Z b) (Z a) := by
  unfold linkGraph at h
  exact ((SimpleGraph.fromRel_adj _ a b).1 h).2

/-- A chain of `n + 2` labels with `Linked` edges and a last edge in `D` lies in the chain event. -/
lemma gga_chain_mem {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (D : Set (Phase × Phase)) (Z : Config N)
    (σ : GTest) (n : ℕ) (x : Fin (n + 2) → Fin N)
    (hadj : ∀ u : Fin n, (linkGraph φ t₀ Z).Adj (x u.castSucc.castSucc) (x u.succ.castSucc))
    (hD' : (Z (x (Fin.last n).castSucc), Z (x (Fin.last (n + 1)))) ∈ D)
    (hy0 : Z (x 0) ∈ gS φ t₀ σ 17) :
    (fun j => Z (x j)) ∈ ggaE N φ t₀ D σ (n + 1) := by
  simp only [ggaE, gg_chainSet, Set.mem_setOf_eq]
  refine ⟨hy0, fun u => ?_⟩
  unfold ggaR
  split_ifs with hu
  · have hu' : (u : ℕ) < n := by omega
    have ha : (⟨u, hu'⟩ : Fin n).castSucc.castSucc = u.castSucc := Fin.ext (by simp)
    have hb : (⟨u, hu'⟩ : Fin n).succ.castSucc = u.succ := Fin.ext (by simp)
    have h := gga_adj_linked φ t₀ Z (hadj ⟨u, hu'⟩)
    rw [ha, hb] at h
    rcases h with h | h
    · exact h
    · exact te_linked_symm h
  · have hun : u = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hun
    simpa [Fin.succ_last] using hD'

/-- The positive-`pad` case of `gg_omit_chain`. -/
theorem gg_omit_chain_pos (T pad Cf cf a : ℝ) (ha : 0 < a) (hp : 0 < pad) (m₀ : ℕ) (e ρ : ℝ) (he : e + ρ < 0) :
    ∃ b : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ D : Set (Phase × Phase), MeasurableSet D → (∀ z z', (z, z') ∈ D → (z', z) ∈ D) →
        (∀ z z', (z, z') ∈ D → Linked φ N t₀ z z') →
        (∀ z, RepulsiveChaos.markLaw f t₀ {y | (z, y) ∈ D} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ - 1))) →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → ∀ g : GTest, GtBox N g →
              (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ e →
              (Finset.univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ Z i ∈ gS φ t₀ g 16 ∧
                ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D).card ≤ b := by
  obtain ⟨Cg, N₀g, hgrid⟩ := gt_grid_valid T pad Cf cf hp 8
  obtain ⟨C₁, hC₁, N₀m, hmass⟩ := gg_mass T pad Cf cf 17 (by norm_num)
  obtain ⟨CL, hCL, N₀L, hLc⟩ := gt_linked_cost T pad Cf cf
  obtain ⟨N₀H, hNH⟩ := gm_small_H (pad / 8) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -(e + ρ) / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  obtain ⟨b₁, hb₁, Ca, hCa, N₀B, hbase⟩ := gt_omit_base_sample a c ha hc0 Cg (m₀ + 1) (by omega)
  refine ⟨b₁ * m₀, Ca, hCa, fun C₀ hC₀ => ?_⟩
  obtain ⟨N₀K, hK⟩ := gd_pow_eventually 0 c
    (((m₀ + 1 : ℕ) : ℝ) * (128 * C₁ * C₀ * (max 1 CL) ^ (m₀ + 1))) hc0
  refine ⟨N₀g + N₀m + N₀B + N₀L + N₀H + N₀K + 2, fun f hf φ hφ N hN hN2 t₀ ht₀ D hDm hDsym hDL hDc => ?_⟩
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
  have hLm : MeasurableSet {p : Phase × Phase | Linked φ N t₀ p.1 p.2} :=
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
  -- the types: the grid tests which are well defined and small
  set F : Finset GTest := Γ.filter fun σ => GtOk N σ ∧ (N : ℝ) * gt_mq σ ≤ 128 * C₀ * (N : ℝ) ^ e with hF
  have hFmem : ∀ σ ∈ F, GtOk N σ ∧ (N : ℝ) * gt_mq σ ≤ 128 * C₀ * (N : ℝ) ^ e :=
    fun σ hσ => (Finset.mem_filter.1 hσ).2
  have hcardTy : Fintype.card ↥F ≤ (2 * N) ^ Cg := by
    rw [Fintype.card_coe]
    exact (Finset.card_filter_le _ _).trans hΓcard
  have hK0' : 0 ≤ 128 * C₁ * C₀ := mul_nonneg (mul_nonneg (by norm_num) hC₁.le) hC₀.le
  have hCM : ∀ m : ℕ, m < m₀ + 1 → CL ^ m ≤ (max 1 CL) ^ (m₀ + 1) := by
    intro m hm
    calc CL ^ m ≤ (max 1 CL) ^ m := pow_le_pow_left₀ hCL.le (le_max_right _ _) m
      _ ≤ (max 1 CL) ^ (m₀ + 1) := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  have hCMnn : 0 ≤ (max 1 CL) ^ (m₀ + 1) := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have hKN := hK N hNK
  rw [sub_zero] at hKN
  have hM : ∀ σ : ↥F, ∑ n ∈ Finset.range (m₀ + 1), (N : ℝ) ^ (n + 1) *
      (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀) (ggaE N φ t₀ D σ.1 n)).toReal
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
    have hterm : ∀ n ∈ Finset.range (m₀ + 1), (N : ℝ) ^ (n + 1) *
        (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀) (ggaE N φ t₀ D σ.1 n)).toReal
          ≤ (128 * C₁ * C₀) * (max 1 CL) ^ (m₀ + 1) * (N : ℝ) ^ (e + ρ) := by
      intro n hn
      have hn' : n < m₀ + 1 := Finset.mem_range.1 hn
      rcases n with _ | m
      · have h0 : ggaE N φ t₀ D σ.1 0 = ∅ := rfl
        simp only [h0, measure_empty, ENNReal.toReal_zero, mul_zero]
        have := Real.rpow_nonneg hNpos.le (e + ρ)
        positivity
      · have key := gga_term N hN1 φ t₀ D hLm hDm (RepulsiveChaos.markLaw f t₀) (gS φ t₀ σ.1 17) hSm
          (C₁ * gt_mq σ.1) CL ρ e (128 * C₁ * C₀) hK0 hCL.le hμS (hLc f hf φ hφ N hNL hN2 t₀ ht₀) hDc hAN m
        have key' : (N : ℝ) ^ (m + 1 + 1) * (Measure.pi (fun _ : Fin (m + 1 + 1) => RepulsiveChaos.markLaw f t₀)
            (ggaE N φ t₀ D σ.1 (m + 1))).toReal
            ≤ (128 * C₁ * C₀) * (CL ^ m * (N : ℝ) ^ (e + ρ)) := key
        refine key'.trans ?_
        have hpow : CL ^ m * (N : ℝ) ^ (e + ρ) ≤ (max 1 CL) ^ (m₀ + 1) * (N : ℝ) ^ (e + ρ) :=
          mul_le_mul_of_nonneg_right (hCM m (by omega)) (Real.rpow_nonneg hNpos.le _)
        calc (128 * C₁ * C₀) * (CL ^ m * (N : ℝ) ^ (e + ρ))
            ≤ (128 * C₁ * C₀) * ((max 1 CL) ^ (m₀ + 1) * (N : ℝ) ^ (e + ρ)) :=
              mul_le_mul_of_nonneg_left hpow hK0'
          _ = (128 * C₁ * C₀) * (max 1 CL) ^ (m₀ + 1) * (N : ℝ) ^ (e + ρ) := by ring
    calc ∑ n ∈ Finset.range (m₀ + 1), (N : ℝ) ^ (n + 1) *
          (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀) (ggaE N φ t₀ D σ.1 n)).toReal
        ≤ ∑ _n ∈ Finset.range (m₀ + 1), (128 * C₁ * C₀) * (max 1 CL) ^ (m₀ + 1) * (N : ℝ) ^ (e + ρ) :=
          Finset.sum_le_sum hterm
      _ = ((m₀ + 1 : ℕ) : ℝ) * (128 * C₁ * C₀ * (max 1 CL) ^ (m₀ + 1)) * (N : ℝ) ^ (e + ρ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ (e + ρ) :=
          mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (-c) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          rw [hc]
          ring
  obtain ⟨G, hGS, hGgood⟩ :=
    hbase N hNB f t₀ hprob hprodEq ↥F (fun σ n => ggaE N φ t₀ D σ.1 n) hcardTy hM
  refine ⟨G, hGS, fun Z hZ => ?_⟩
  obtain ⟨O, hOc, hOblock⟩ := hGgood Z hZ
  refine ⟨O, hOc, fun O' hOO' hcl g hg hgC => ?_⟩
  obtain ⟨σ0, hσΓ, hσok, hσS, hσmq⟩ := gt_dom_of_grid φ t₀ Γ hGdom g hg
  have hσle : (N : ℝ) * gt_mq σ0 ≤ 128 * C₀ * (N : ℝ) ^ e := by
    have h1 := mul_le_mul_of_nonneg_left hσmq hNpos.le
    linarith
  have hσF : σ0 ∈ F := Finset.mem_filter.2 ⟨hσΓ, hσok, hσle⟩
  set Bad : Finset (Fin N) := Finset.univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧
    Z i ∈ gS φ t₀ g 16 ∧ ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D with hBad
  suffices hsuff : Bad.card ≤ b₁ * m₀ from hsuff
  by_contra hcon
  push_neg at hcon
  set Gs : Finset (Finset (Fin N)) := Bad.image (group φ t₀ Z) with hGs
  have hfiber : ∀ G0 ∈ Gs, (Bad.filter fun i => group φ t₀ Z i = G0).card ≤ m₀ := by
    intro G0 hG0
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.1 hG0
    have hsub : Bad.filter (fun i => group φ t₀ Z i = group φ t₀ Z i0) ⊆ group φ t₀ Z i0 := by
      intro i hi
      have hgi := (Finset.mem_filter.1 hi).2
      rw [← hgi]
      exact gga_self φ t₀ Z i
    exact (Finset.card_le_card hsub).trans ((Finset.mem_filter.1 hi0).2.2.1)
  have hcardGs : Bad.card ≤ m₀ * Gs.card :=
    Finset.card_le_mul_card_image (f := group φ t₀ Z) Bad m₀ (fun G0 hG0 => hfiber G0 hG0)
  have hGsCard : b₁ ≤ Gs.card := by
    by_contra hlt
    push_neg at hlt
    have h1 : m₀ * Gs.card ≤ m₀ * b₁ := Nat.mul_le_mul_left m₀ hlt.le
    linarith [mul_comm m₀ b₁, mul_comm b₁ m₀]
  obtain ⟨T₀, hT₀Gs, hT₀card⟩ := Finset.exists_subset_card_eq hGsCard
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hrep : ∀ G0 : Finset (Fin N), ∃ i : Fin N, G0 ∈ Gs → i ∈ Bad ∧ group φ t₀ Z i = G0 := by
    intro G0
    by_cases h : G0 ∈ Gs
    · obtain ⟨i, hi, hiG⟩ := Finset.mem_image.1 h
      exact ⟨i, fun _ => ⟨hi, hiG⟩⟩
    · exact ⟨⟨0, by omega⟩, fun h' => absurd h' h⟩
  choose! rp hrp using hrep
  have hrpB' : ∀ G0 ∈ Gs, rp G0 ∈ Bad := fun G0 hG0 => (hrp G0 hG0).1
  have hrpG' : ∀ G0 ∈ Gs, group φ t₀ Z (rp G0) = G0 := fun G0 hG0 => (hrp G0 hG0).2
  -- the chains from the bad labels
  have hchain' : ∀ i ∈ Bad, ∃ x : GoTup N (m₀ + 1), x.2 0 = i ∧ Function.Injective x.2 ∧
      (fun j => Z (x.2 j)) ∈ ggaE N φ t₀ D σ0 x.1.val ∧ ∀ j, x.2 j ∈ group φ t₀ Z i := by
    intro i hi
    obtain ⟨-, hgc, hZi, j, hj, k, hk, hjk, hDjk⟩ := (Finset.mem_filter.1 hi).2
    let D' : Fin N → Fin N → Prop := fun a b => a ≠ b ∧ (Z a, Z b) ∈ D
    have hDs : ∀ a b, D' a b → D' b a := fun a b h => ⟨h.1.symm, hDsym _ _ h.2⟩
    have hDG : ∀ a b, D' a b → (linkGraph φ t₀ Z).Adj a b := fun a b h => by
      unfold linkGraph
      exact (SimpleGraph.fromRel_adj _ a b).2 ⟨h.1, Or.inl (hDL _ _ h.2)⟩
    obtain ⟨n, x, hxinj, hx0, hadj, hDlast, hreach⟩ :=
      gg_path (linkGraph φ t₀ Z) D' hDs hDG i j k (Finset.mem_filter.1 hj).2 hjk ⟨hjk, hDjk⟩
    have hsub : ∀ a, x a ∈ group φ t₀ Z i := fun a => Finset.mem_filter.2 ⟨Finset.mem_univ _, hreach a⟩
    have hcardx : n + 2 ≤ m₀ := by
      have h1 : (Finset.univ.image x).card = n + 2 := by
        rw [Finset.card_image_of_injective _ hxinj]
        simp
      have h2 : Finset.univ.image x ⊆ group φ t₀ Z i := by
        intro y hy
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
        exact hsub a
      have h3 := Finset.card_le_card h2
      omega
    have hy0 : Z (x 0) ∈ gS φ t₀ σ0 17 := by
      rw [hx0]
      exact hσS hZi
    exact ⟨⟨⟨n + 1, by omega⟩, x⟩, hx0, hxinj,
      gga_chain_mem φ t₀ D Z σ0 n x hadj hDlast.2 hy0, hsub⟩
  have hchain : ∀ i : Fin N, ∃ x : GoTup N (m₀ + 1), i ∈ Bad → (x.2 0 = i ∧ Function.Injective x.2 ∧
      (fun j => Z (x.2 j)) ∈ ggaE N φ t₀ D σ0 x.1.val ∧ ∀ j, x.2 j ∈ group φ t₀ Z i) := by
    intro i
    by_cases hi : i ∈ Bad
    · obtain ⟨x, hx⟩ := hchain' i hi
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨⟨0, by omega⟩, fun _ => ⟨0, by omega⟩⟩, fun h => absurd h hi⟩
  choose xf hxf using hchain
  set Q : Finset (Fin N) := T₀.image rp with hQ
  have hrpinj : Set.InjOn rp T₀ := by
    intro G1 h1 G2 h2 heq
    exact (hrpG' G1 (hT₀Gs h1)).symm.trans ((congrArg (group φ t₀ Z) heq).trans (hrpG' G2 (hT₀Gs h2)))
  have hQcard : Q.card = b₁ := by
    rw [hQ, Finset.card_image_of_injOn hrpinj, hT₀card]
  have hQBad : ∀ i ∈ Q, i ∈ Bad := by
    intro i hi
    obtain ⟨G0, hG0, rfl⟩ := Finset.mem_image.1 hi
    exact hrpB' G0 (hT₀Gs hG0)
  have hQinv : ∀ i ∈ Q, rp (group φ t₀ Z i) = i := by
    intro i hi
    obtain ⟨G0, hG0, rfl⟩ := Finset.mem_image.1 hi
    rw [hrpG' G0 (hT₀Gs hG0)]
  have hxfinj : Set.InjOn xf Q := by
    intro i hi i' hi' h
    have e1 := (hxf i (hQBad i hi)).1
    have e2 := (hxf i' (hQBad i' hi')).1
    rw [h] at e1
    exact e1.symm.trans e2
  have hBcard : (Q.image xf).card = b₁ := by
    rw [Finset.card_image_of_injOn hxfinj, hQcard]
  have hBbatch : GoBatch (fun σ n => ggaE N φ t₀ D σ.1 n) b₁ Z (⟨σ0, hσF⟩ : ↥F) (Q.image xf) := by
    refine ⟨hBcard, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(hxf i (hQBad i hi)).2.1, (hxf i (hQBad i hi)).2.2.1⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hy
      have hii : i ≠ i' := fun h => hxy (by rw [h])
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      unfold goSupp at hz1 hz2
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz1
      obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 hz2
      have h1 : (xf i).2 j ∈ group φ t₀ Z i := (hxf i (hQBad i hi)).2.2.2 j
      have h2 : (xf i).2 j ∈ group φ t₀ Z i' := by
        rw [← hj']
        exact (hxf i' (hQBad i' hi')).2.2.2 j'
      have hgg : group φ t₀ Z i = group φ t₀ Z i' :=
        (gga_group_eq φ t₀ Z h1).symm.trans (gga_group_eq φ t₀ Z h2)
      have hrr : rp (group φ t₀ Z i) = rp (group φ t₀ Z i') := by rw [hgg]
      rw [hQinv i hi, hQinv i' hi'] at hrr
      exact hii hrr
  obtain ⟨x, hxB, j0, hj0⟩ := hOblock ⟨σ0, hσF⟩ (Q.image xf) hBbatch
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hxB
  have hmemO' : (xf i).2 j0 ∈ O' := hOO' hj0
  have hgrp : group φ t₀ Z ((xf i).2 j0) = group φ t₀ Z i :=
    gga_group_eq φ t₀ Z ((hxf i (hQBad i hi)).2.2.2 j0)
  have hi' : i ∈ group φ t₀ Z ((xf i).2 j0) := by
    rw [hgrp]
    exact gga_self φ t₀ Z i
  have hiO' : i ∈ O' := hcl _ hmemO' hi'
  exact (Finset.mem_filter.1 (hQBad i hi)).2.1 hiO'

/-- **The omission of chains inside a group** (`gg_omit_chain`). -/
theorem gg_omit_chain (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ : ℕ) (e ρ : ℝ) (he : e + ρ < 0) :
    ∃ b : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∀ D : Set (Phase × Phase), MeasurableSet D → (∀ z z', (z, z') ∈ D → (z', z) ∈ D) →
        (∀ z z', (z, z') ∈ D → Linked φ N t₀ z z') →
        (∀ z, RepulsiveChaos.markLaw f t₀ {y | (z, y) ∈ D} ≤ ENNReal.ofReal ((N : ℝ) ^ (ρ - 1))) →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ O' : Finset (Fin N), O ⊆ O' → GroupClosed φ t₀ Z O' → ∀ g : GTest, GtBox N g →
              (N : ℝ) * gt_mq g ≤ C₀ * (N : ℝ) ^ e →
              (Finset.univ.filter fun i => i ∉ O' ∧ (group φ t₀ Z i).card ≤ m₀ ∧ Z i ∈ gS φ t₀ g 16 ∧
                ∃ j ∈ group φ t₀ Z i, ∃ k ∈ group φ t₀ Z i, j ≠ k ∧ (Z j, Z k) ∈ D).card ≤ b := by
  by_cases hp : 0 < pad
  · exact gg_omit_chain_pos T pad Cf cf a ha hp m₀ e ρ he
  · exact ⟨0, 1, one_pos, fun C₀ _ => ⟨0, fun f hf => absurd hf.pad_pos hp⟩⟩

end ChaosF.Proofs
