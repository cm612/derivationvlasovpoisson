module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.GtOmitBase
public import ChaosF.Section3.Proofs.GtOmitVel
public import ChaosF.Section3.Proofs.GtGridValid
public import ChaosF.Section3.Proofs.GtAllVC
public import ChaosF.Section3.Proofs.GtMass
public import ChaosF.Section3.Proofs.GtAllBase

/-! # Velocity balls of one label (`gg_omit_vel`, File C)

For a box test `g`, velocity `v` and radius `R`, the grid test `g'` and the pair `p` of `Δ` of
`gt_grid_valid` satisfy `gV g 16 v R ⊆ gV g' 17 p.1 p.2`.  The weight `gvW` of the grid test
dominates the weight of `g` up to the factor `128` (`gvW_dom`), so the expected count of the
single labels in the balls is small, and the omission lemma with `m₀ = 1` (singleton batches)
gives the bound. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The velocity weight of a test with radius `R`. -/
noncomputable def gvW (g : GTest) (R : ℝ) : ℝ :=
  (g.l * g.U / g.B + 1) * g.B ^ 3 * (min (min 1 g.U) R) ^ 3

lemma gvW_nonneg (g : GTest) (R : ℝ) (hl : 0 ≤ g.l) (hB : 0 < g.B) (hBU : g.B ≤ g.U) (hR : 0 < R) :
    0 ≤ gvW g R := by
  unfold gvW
  have hU : 0 < g.U := lt_of_lt_of_le hB hBU
  have h1 : 0 ≤ g.l * g.U / g.B + 1 := by
    have := div_nonneg (mul_nonneg hl hU.le) hB.le
    linarith
  have h2 : 0 ≤ min (min 1 g.U) R := le_min (le_min zero_le_one hU.le) hR.le
  exact mul_nonneg (mul_nonneg h1 (pow_nonneg hB.le 3)) (pow_nonneg h2 3)

/-- Domination of the velocity weights: the factor is `128`. -/
lemma gvW_dom (g g' : GTest) (R R' : ℝ) (hl : 0 ≤ g.l) (hB : 0 < g.B) (hBU : g.B ≤ g.U)
    (hl' : 0 ≤ g'.l) (hB' : 0 < g'.B) (hB'2 : g'.B ≤ 2 * g.B) (hU'2 : g'.U ≤ 2 * g.U)
    (hB'U' : g'.B ≤ g'.U) (hll : g'.l ≤ 2 * g.l + g.B / g.U) (hBR : g.B ≤ R) (hR' : g'.B ≤ R')
    (hR'2 : R' ≤ 2 * R) : gvW g' R' ≤ 128 * gvW g R := by
  have hU : 0 < g.U := lt_of_lt_of_le hB hBU
  have hU' : 0 < g'.U := lt_of_lt_of_le hB' hB'U'
  have hR'0 : 0 < R' := lt_of_lt_of_le hB' hR'
  have hBdiv : 0 ≤ g.B / g.U := div_nonneg hB.le hU.le
  have k1 : g'.l * g'.U ≤ 4 * (g.l * g.U) + 2 * g.B := by
    have h := mul_le_mul hll hU'2 hU'.le (by linarith)
    have e : (2 * g.l + g.B / g.U) * (2 * g.U) = 4 * (g.l * g.U) + 2 * g.B := by
      field_simp
      ring
    linarith
  have k2 : g'.l * g'.U + g'.B ≤ 4 * (g.l * g.U + g.B) := by linarith
  have k3 : g'.B ^ 2 ≤ 4 * g.B ^ 2 := by nlinarith
  have hpos : 0 ≤ 4 * (g.l * g.U + g.B) := by
    have := mul_nonneg hl hU.le
    linarith
  have t1 : (g'.l * g'.U / g'.B + 1) * g'.B ^ 3 ≤ 16 * ((g.l * g.U / g.B + 1) * g.B ^ 3) := by
    have e1 : (g'.l * g'.U / g'.B + 1) * g'.B ^ 3 = (g'.l * g'.U + g'.B) * g'.B ^ 2 := by
      field_simp
    have e2 : (g.l * g.U / g.B + 1) * g.B ^ 3 = (g.l * g.U + g.B) * g.B ^ 2 := by
      field_simp
    rw [e1, e2]
    have h := mul_le_mul k2 k3 (sq_nonneg _) hpos
    nlinarith [h]
  have hmin1 : min 1 g'.U ≤ 2 * min 1 g.U := by
    rcases le_total 1 g.U with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith)
  have hm2 : min (min 1 g'.U) R' ≤ 2 * min (min 1 g.U) R := by
    rcases le_total (min 1 g.U) R with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans hmin1
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hR'2
  have hm0 : 0 ≤ min (min 1 g'.U) R' := le_min (le_min zero_le_one hU'.le) hR'0.le
  have hm3 : (min (min 1 g'.U) R') ^ 3 ≤ 8 * (min (min 1 g.U) R) ^ 3 := by
    have h := pow_le_pow_left₀ hm0 hm2 3
    have e : (2 * min (min 1 g.U) R) ^ 3 = 8 * (min (min 1 g.U) R) ^ 3 := by ring
    linarith
  have hT0 : 0 ≤ (g.l * g.U / g.B + 1) * g.B ^ 3 :=
    mul_nonneg (by have := div_nonneg (mul_nonneg hl hU.le) hB.le; linarith) (pow_nonneg hB.le 3)
  unfold gvW
  calc (g'.l * g'.U / g'.B + 1) * g'.B ^ 3 * (min (min 1 g'.U) R') ^ 3
      ≤ 16 * ((g.l * g.U / g.B + 1) * g.B ^ 3) * (8 * (min (min 1 g.U) R) ^ 3) :=
        mul_le_mul t1 hm3 (pow_nonneg hm0 3) (by linarith)
    _ = 128 * ((g.l * g.U / g.B + 1) * g.B ^ 3 * (min (min 1 g.U) R) ^ 3) := by ring

/-- A singleton of a label: the one-mark set of the balls. -/
lemma gvC_pi_one (μ : Measure Phase) [IsProbabilityMeasure μ] (S : Set Phase) :
    Measure.pi (fun _ : Fin (0 + 1) => μ) {y : Fin (0 + 1) → Phase | y 0 ∈ S} = μ S := by
  have : {y : Fin (0 + 1) → Phase | y 0 ∈ S} = Set.pi univ (fun _ => S) := by
    ext y
    simp [Fin.forall_fin_one]
  rw [this, Measure.pi_pi]
  simp

/-- The positive-`pad` case of `gg_omit_vel`. -/
theorem gg_omit_vel_pos (T pad Cf cf a : ℝ) (ha : 0 < a) (hp : 0 < pad) (e : ℝ) (he : e < 0) :
    ∃ b : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ O' : Finset (Fin N), O ⊆ O' → ∀ g : GTest, GtBox N g → ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ 8 →
              ∀ R : ℝ, g.B ≤ R → R ≤ (N : ℝ) ^ 8 →
              (N : ℝ) * ((g.l * g.U / g.B + 1) * g.B ^ 3 * (min (min 1 g.U) R) ^ 3) ≤ C₀ * (N : ℝ) ^ e →
              (Finset.univ.filter fun i => i ∉ O' ∧ Z i ∈ gV φ t₀ g 16 v R).card ≤ b := by
  obtain ⟨Cg, N₀g, hgrid⟩ := gt_grid_valid T pad Cf cf hp 8
  obtain ⟨C₁, hC₁, N₀m, hmass⟩ := gg_mass T pad Cf cf 17 (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -e / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; linarith
  obtain ⟨b₁, hb₁, Ca, hCa, N₀B, hbase⟩ := gt_omit_base_sample a c ha hc0 (2 * Cg) 1 le_rfl
  refine ⟨b₁, Ca, hCa, fun C₀ hC₀ => ?_⟩
  obtain ⟨N₀K, hK⟩ := gd_pow_eventually 0 c (128 * C₁ * C₀) hc0
  refine ⟨N₀g + N₀m + N₀B + N₀K + 2, fun f hf φ hφ N hN hN2 t₀ ht₀ => ?_⟩
  have hNg : N₀g ≤ N := by omega
  have hNm : N₀m ≤ N := by omega
  have hNB : N₀B ≤ N := by omega
  have hNK : N₀K ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hKN : 128 * C₁ * C₀ ≤ (N : ℝ) ^ c := by
    have := hK N hNK
    rwa [sub_zero] at this
  obtain ⟨Γ, Δ, hΓcard, hΔcard, hgrid'⟩ := hgrid f hf φ hφ N hNg t₀ ht₀
  obtain ⟨hprob, hprodEq⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht₀)
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) := hprob
  -- the types: pairs of a grid test and a velocity ball, with small weight
  set F : Finset (GTest × (Pos × ℝ)) := (Γ ×ˢ Δ).filter fun q =>
    GtOk N q.1 ∧ (N : ℝ) * gvW q.1 (max q.2.2 q.1.B) ≤ 128 * C₀ * (N : ℝ) ^ e with hF
  have hFmem : ∀ q ∈ F, GtOk N q.1 ∧ (N : ℝ) * gvW q.1 (max q.2.2 q.1.B) ≤ 128 * C₀ * (N : ℝ) ^ e :=
    fun q hq => (Finset.mem_filter.1 hq).2
  have hcardTy : Fintype.card ↥F ≤ (2 * N) ^ (2 * Cg) := by
    rw [Fintype.card_coe]
    refine (Finset.card_filter_le _ _).trans ?_
    have hpow : (2 * N) ^ (2 * Cg) = (2 * N) ^ Cg * (2 * N) ^ Cg := by
      rw [← pow_add]
      congr 1
      ring
    rw [Finset.card_product, hpow]
    exact Nat.mul_le_mul hΓcard hΔcard
  set S : GTest × (Pos × ℝ) → Set Phase := fun q => gV φ t₀ q.1 17 q.2.1 (max q.2.2 q.1.B) with hS
  have hM : ∀ q : ↥F, ∑ n ∈ Finset.range 1, (N : ℝ) ^ (n + 1) *
      (Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        {y : Fin (n + 1) → Phase | y 0 ∈ S q.1}).toReal ≤ (N : ℝ) ^ (-c) := by
    intro q
    obtain ⟨hqok, hqN⟩ := hFmem q.1 q.2
    obtain ⟨hs, hl, hsl, hB, hBU⟩ := hqok
    have hRpos : 0 < max q.1.2.2 q.1.1.B := lt_of_lt_of_le hB (le_max_right _ _)
    have hμS : RepulsiveChaos.markLaw f t₀ (S q.1) ≤
        ENNReal.ofReal (C₁ * gvW q.1.1 (max q.1.2.2 q.1.1.B)) := by
      have h := (hmass f hf φ hφ N hNm hN2 t₀ ht₀ q.1.1 hs hl hsl hB hBU).2 (max q.1.2.2 q.1.1.B) hRpos
        (le_max_right _ _) q.1.2.1
      refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      unfold gvW
      ring
    have hT : (RepulsiveChaos.markLaw f t₀ (S q.1)).toReal ≤ C₁ * gvW q.1.1 (max q.1.2.2 q.1.1.B) :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC₁.le (gvW_nonneg _ _ hl hB hBU hRpos)) hμS
    rw [Finset.sum_range_one, gvC_pi_one, zero_add, pow_one]
    calc (N : ℝ) * (RepulsiveChaos.markLaw f t₀ (S q.1)).toReal
        ≤ (N : ℝ) * (C₁ * gvW q.1.1 (max q.1.2.2 q.1.1.B)) := mul_le_mul_of_nonneg_left hT hNpos.le
      _ = C₁ * ((N : ℝ) * gvW q.1.1 (max q.1.2.2 q.1.1.B)) := by ring
      _ ≤ C₁ * (128 * C₀ * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hqN hC₁.le
      _ = (128 * C₁ * C₀) * (N : ℝ) ^ e := by ring
      _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ e := mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (-c) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          rw [hc]
          ring
  obtain ⟨G, hGS, hGgood⟩ :=
    hbase N hNB f t₀ hprob hprodEq ↥F (fun q n => {y : Fin (n + 1) → Phase | y 0 ∈ S q.1}) hcardTy hM
  refine ⟨G, hGS, fun Z hZ => ?_⟩
  obtain ⟨O, hOc, hOblock⟩ := hGgood Z hZ
  refine ⟨O, hOc, fun O' hOO' g hg v hv R hBR hRN hgC => ?_⟩
  obtain ⟨h1, h2, ⟨hs, hl, hsl, hB, hBU⟩, h4, h5⟩ := hg
  obtain ⟨g', hg', hs', hl', hB'0, hsl', hB'2, hU'2, hB'U', hll', hK'⟩ :=
    hgrid' g h1 h2 hs hl hsl h4 hBU h5
  obtain ⟨-, hV⟩ := hK' 16 (by norm_num)
  obtain ⟨p, hpΔ, hp2, hsub⟩ := hV v hv R (le_trans h4 hBR) hRN
  have h17 : (16 : ℝ) + 1 = 17 := by norm_num
  rw [h17] at hsub
  have hBR2 : g'.B ≤ 2 * R := by linarith
  have hdom : (N : ℝ) * gvW g' (max p.2 g'.B) ≤ 128 * C₀ * (N : ℝ) ^ e := by
    have hgv := gvW_dom g g' R (max p.2 g'.B) hl hB hBU hl' hB'0 hB'2 hU'2 hB'U' hll' hBR
      (le_max_right _ _) (max_le hp2 hBR2)
    have hgC' : (N : ℝ) * gvW g R ≤ C₀ * (N : ℝ) ^ e := hgC
    calc (N : ℝ) * gvW g' (max p.2 g'.B) ≤ (N : ℝ) * (128 * gvW g R) :=
          mul_le_mul_of_nonneg_left hgv hNpos.le
      _ = 128 * ((N : ℝ) * gvW g R) := by ring
      _ ≤ 128 * (C₀ * (N : ℝ) ^ e) := mul_le_mul_of_nonneg_left hgC' (by norm_num)
      _ = 128 * C₀ * (N : ℝ) ^ e := by ring
  set q' : ↥F := ⟨(g', p), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hg', hpΔ⟩,
    ⟨⟨hs', hl', hsl', hB'0, hB'U'⟩, hdom⟩⟩⟩ with hq'
  set Bad : Finset (Fin N) := Finset.univ.filter fun i => i ∉ O' ∧ Z i ∈ gV φ t₀ g 16 v R with hBad
  by_contra hcon
  push_neg at hcon
  obtain ⟨T₀, hT₀, hT₀card⟩ := Finset.exists_subset_card_eq hcon.le
  let tup : Fin N → GoTup N 1 := fun i => ⟨⟨0, by norm_num⟩, fun _ => i⟩
  have htup : Function.Injective tup := fun i i' h => congrArg (fun x : GoTup N 1 => x.2 0) h
  have hBcard : (T₀.image tup).card = b₁ := by
    rw [Finset.card_image_of_injective _ htup, hT₀card]
  have hbatch : GoBatch (fun (q : ↥F) (n : ℕ) => {y : Fin (n + 1) → Phase | y 0 ∈ S q.1}) b₁ Z q'
      (T₀.image tup) := by
    refine ⟨hBcard, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), ?_⟩
      have hZi : Z i ∈ gV φ t₀ g 16 v R := (Finset.mem_filter.1 (hT₀ hi)).2.2
      exact gV_mono_R φ t₀ g' 17 p.1 (le_max_left _ _) (hsub hZi)
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hy
      have hii : i ≠ i' := fun h => hxy (by rw [h])
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      unfold goSupp at hz1 hz2
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hz1
      obtain ⟨a', -, ha'⟩ := Finset.mem_image.1 hz2
      have e1 : i = z := ha
      have e2 : i' = z := ha'
      exact hii (e1.trans e2.symm)
  obtain ⟨x, hxB, j, hj⟩ := hOblock q' (T₀.image tup) hbatch
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hxB
  have hiO : i ∈ O := hj
  exact (Finset.mem_filter.1 (hT₀ hi)).2.1 (hOO' hiO)

/-- **The velocity balls of one label** (`gg_omit_vel`). -/
theorem gg_omit_vel (T pad Cf cf a : ℝ) (ha : 0 < a) (e : ℝ) (he : e < 0) :
    ∃ b : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ C₀ : ℝ, 0 < C₀ → ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ O' : Finset (Fin N), O ⊆ O' → ∀ g : GTest, GtBox N g → ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ 8 →
              ∀ R : ℝ, g.B ≤ R → R ≤ (N : ℝ) ^ 8 →
              (N : ℝ) * ((g.l * g.U / g.B + 1) * g.B ^ 3 * (min (min 1 g.U) R) ^ 3) ≤ C₀ * (N : ℝ) ^ e →
              (Finset.univ.filter fun i => i ∉ O' ∧ Z i ∈ gV φ t₀ g 16 v R).card ≤ b := by
  by_cases hp : 0 < pad
  · exact gg_omit_vel_pos T pad Cf cf a ha hp e he
  · exact ⟨0, 1, one_pos, fun C₀ _ => ⟨0, fun f hf => absurd hf.pad_pos hp⟩⟩

end ChaosF.Proofs
