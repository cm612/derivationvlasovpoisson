module

public import ChaosF.Section9.Proofs.LngAVisitGrid
public import ChaosF.Section3.Proofs.SharpGroup

/-! # Sharp two-visit means on the longer time interval

The subdivision of Section 3, SharpGroup.sg_one, with the slab condition
of the long block and a tolerance allowed to depend on the sample size.
-/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

lemma lngA_grid_pos {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {N m : ℕ} (hN : 2 ≤ N)
    {τ : VisitTest} (hτ : lngA_GridOk φ t₀ H N m τ) :
    0 < τ.len ∧ 0 < τ.U ∧ 0 < τ.B := by
  obtain ⟨_,hu,hb⟩ := lngA_grid_ok_facts hN hτ
  exact ⟨(div_pos hb hu).trans_le hτ.mesh, hu, hb⟩

lemma lngA_piece_ok {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} (hN : 2 ≤ N) {τ : VisitTest}
    (hτ : lngA_GridOk φ t₀ (sc xT N) N m τ) {D' : ℝ} (hD : 0 < D') (hBU : τ.B / τ.U ≤ D' / 8) (i : ℕ) (hi : i < sg_n τ.len D') :
    lngA_GridOk φ t₀ (sc xT N) N m (sg_piece τ D' i) := by
  obtain ⟨hlen, hU0, hB0⟩ := lngA_grid_pos hN hτ
  have hh : 0 < sg_h τ.len D' := sg_h_pos hlen hD
  have hnh := sg_n_mul hlen hD
  have hsl := hτ.slab
  refine ⟨hτ.path, ⟨?_, ?_⟩, ?_, hτ.poly⟩
  · have : 0 ≤ (i : ℝ) * sg_h τ.len D' := mul_nonneg (Nat.cast_nonneg _) hh.le
    show 0 ≤ τ.start + (i : ℝ) * sg_h τ.len D'
    linarith [hsl.1]
  · have hi' : (i : ℝ) + 1 ≤ (sg_n τ.len D' : ℝ) := by exact_mod_cast hi
    have : ((i : ℝ) + 1) * sg_h τ.len D' ≤ (sg_n τ.len D' : ℝ) * sg_h τ.len D' :=
      mul_le_mul_of_nonneg_right hi' hh.le
    show τ.start + (i : ℝ) * sg_h τ.len D' + sg_h τ.len D' ≤ 3 * sc xT N
    have e : τ.start + (i : ℝ) * sg_h τ.len D' + sg_h τ.len D' = τ.start + ((i : ℝ) + 1) * sg_h τ.len D' := by ring
    rw [e]
    linarith [hsl.2]
  · show τ.B / τ.U ≤ sg_h τ.len D'
    by_cases hl : τ.len < D' / 8
    · rw [sg_h_eq hl]; exact hτ.mesh
    · push Not at hl
      exact hBU.trans (sg_h_ge hlen hD hl)

theorem lngA_sharp {N m : ℕ} (hN2 : 2 ≤ N) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t₀ K Cv : ℝ) (hCv : 0 < Cv)
    (hP : ∀ τ τ' : VisitTest, lngA_GridOk φ t₀ (sc xT N) N m τ →
      lngA_GridOk φ t₀ (sc xT N) N m τ' → ∀ D' : ℝ, 0 < D' →
      τ.B / τ.U ≤ D' → τ'.B / τ'.U ≤ D' →
      RepulsiveChaos.markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤ ENNReal.ofReal (Cv * τ.mean₂ D' τ'))
    (τ τ' : VisitTest) (hτ : lngA_GridOk φ t₀ (sc xT N) N m τ)
    (hτ' : lngA_GridOk φ t₀ (sc xT N) N m τ') (D' : ℝ) (hD : 0 < D')
    (hBU : τ.B / τ.U ≤ D' / 8) (hBU' : τ'.B / τ'.U ≤ D' / 8) :
    RepulsiveChaos.markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤
      ENNReal.ofReal ((27 / 8 * Cv) * τ.meanSharp D' τ') := by
  obtain ⟨hlen, hU, hB⟩ := lngA_grid_pos hN2 hτ
  obtain ⟨hlen', hU', hB'⟩ := lngA_grid_pos hN2 hτ'
  have hh : 0 < sg_h τ.len D' := sg_h_pos hlen hD
  have hh' : 0 < sg_h τ'.len D' := sg_h_pos hlen' hD
  have hhD : sg_h τ.len D' ≤ D' / 4 := sg_h_le hlen hD
  have hhD' : sg_h τ'.len D' ≤ D' / 4 := sg_h_le hlen' hD
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : Finset (ℕ × ℕ),
      T₂ = Finset.range (sg_n τ.len D') ×ˢ Finset.range (sg_n τ'.len D') := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ × ℕ → Set Phase, ∀ p, E p = {z | (sg_piece τ D' p.1).Hit₂ φ t₀ K
      (max D' (sg_δp τ τ' D' p)) (sg_piece τ' D' p.2) z z} := ⟨_, fun _ => rfl⟩
  have hcover : {z | τ.Hit₂ φ t₀ K D' τ' z z} ⊆ ⋃ p ∈ T₂, E p := by
    intro z hz
    obtain ⟨u, u', hD2, hu, hu'⟩ := hz
    obtain ⟨i, hi, hiu⟩ := sg_hit_piece hD hlen hu
    obtain ⟨j, hj, hju⟩ := sg_hit_piece hD hlen' hu'
    obtain ⟨-, hg2⟩ := sg_good_of_hit hD hhD hhD' hiu hju hD2
    rw [hT₂]
    refine Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 hj⟩, ?_⟩
    rw [hE]
    exact ⟨u, u', hg2, hiu, hju⟩
  have hE_bound : ∀ p ∈ T₂, RepulsiveChaos.markLaw f t₀ (E p) ≤ ENNReal.ofReal
      (Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) := by
    intro p hp
    rw [hT₂, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    by_cases hg : D' / 2 ≤ sg_δp τ τ' D' p
    · rw [if_pos hg]
      have hpiece := hP (sg_piece τ D' p.1) (sg_piece τ' D' p.2) (lngA_piece_ok hN2 hτ hD hBU p.1 hp.1)
        (lngA_piece_ok hN2 hτ' hD hBU' p.2 hp.2) (max D' (sg_δp τ τ' D' p)) (lt_of_lt_of_le hD (le_max_left _ _))
        (hBU.trans ((by linarith : D' / 8 ≤ D').trans (le_max_left _ _)))
        (hBU'.trans ((by linarith : D' / 8 ≤ D').trans (le_max_left _ _)))
      rw [hE]
      refine hpiece.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      simp only [VisitTest.mean₂, sg_piece]
      ring
    · rw [if_neg hg, mul_zero, ENNReal.ofReal_zero]
      have hempty : E p = ∅ := by
        rw [hE]
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hz
        obtain ⟨u, u', hD2, hu, hu'⟩ := hz
        exact hg (sg_good_of_hit hD hhD hhD' hu hu' (le_trans (le_max_left _ _) hD2)).1
      rw [hempty, measure_empty]
  have hint : ∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) =
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    sg_iter hD (by linarith) (by linarith)
  have hms : τ.meanSharp D' τ' = (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q := by
    unfold VisitTest.meanSharp; rw [hint]
  have hsumT : ∑ p ∈ T₂, (if D' / 2 ≤ sg_δp τ τ' D' p then
      sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) ≤
      27 / 8 * ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q := by
    rw [hT₂]
    exact sg_sum hD hh hh' (sg_n_mul hlen hD) (sg_n_mul hlen' hD) hhD hhD'
  have hKc : 0 ≤ τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hU.le hU'.le) (sq_nonneg _)) (sq_nonneg _)
  have hnn : ∀ p ∈ T₂, 0 ≤ Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
      (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) := by
    intro p _
    split_ifs
    · exact mul_nonneg (mul_nonneg hCv.le hKc)
        (div_nonneg (mul_nonneg hh.le hh'.le) (pow_nonneg (le_max_of_le_left hD.le) 3))
    · simp
  have hI0 : 0 ≤ ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => sg_F_nonneg D' q
  calc RepulsiveChaos.markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z}
      ≤ RepulsiveChaos.markLaw f t₀ (⋃ p ∈ T₂, E p) := measure_mono hcover
    _ ≤ ∑ p ∈ T₂, RepulsiveChaos.markLaw f t₀ (E p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ p ∈ T₂, ENNReal.ofReal (Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) :=
        Finset.sum_le_sum hE_bound
    _ = ENNReal.ofReal (∑ p ∈ T₂, Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
        (if D' / 2 ≤ sg_δp τ τ' D' p then sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0)) :=
        (ENNReal.ofReal_sum_of_nonneg hnn).symm
    _ ≤ ENNReal.ofReal ((27 / 8 * Cv) * τ.meanSharp D' τ') := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hms, ← Finset.mul_sum]
        have h1 : Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ∑ p ∈ T₂, (if D' / 2 ≤ sg_δp τ τ' D' p then
            sg_h τ.len D' * sg_h τ'.len D' / (max D' (sg_δp τ τ' D' p)) ^ 3 else 0) ≤
            Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * (27 / 8 * ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ
              Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) :=
          mul_le_mul_of_nonneg_left hsumT (mul_nonneg hCv.le hKc)
        calc Cv * (τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * ∑ p ∈ T₂, _ ≤ _ := h1
          _ = 27 / 8 * Cv * ((τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) *
              ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q) := by ring

end ChaosF.Proofs
