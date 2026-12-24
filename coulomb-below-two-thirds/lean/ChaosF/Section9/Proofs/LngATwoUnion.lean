module

public import ChaosF.Section9.Proofs.LngASharp
public import ChaosF.Section9.Proofs.LngATwoMass

/-! # Part F, Section 9: the sharp two-visit mass of prescribed lists -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set MeasureTheory Classical
open scoped ENNReal

lemma lngA_meanSharp_nonneg {D' : ℝ} (hD : 0 < D') (τ τ' : VisitTest)
    (hL : 0 ≤ τ.len) (hL' : 0 ≤ τ'.len) (hU : 0 ≤ τ.U) (hU' : 0 ≤ τ'.U) :
    0 ≤ τ.meanSharp D' τ' := by
  have hint : ∫ u in τ.start..(τ.start + τ.len), ∫ u' in τ'.start..(τ'.start + τ'.len),
      (if D' / 2 ≤ |u - u'| then (|u - u'| ^ 3)⁻¹ else 0) =
      ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    sg_iter hD (by linarith) (by linarith)
  have hpos : 0 ≤ ∫ q in Ioc τ.start (τ.start + τ.len) ×ˢ Ioc τ'.start (τ'.start + τ'.len), sg_F D' q :=
    setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => sg_F_nonneg D' q
  rw [VisitTest.meanSharp, hint]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hU hU') (sq_nonneg _)) (sq_nonneg _)) hpos

theorem lngA_two_union (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ K : ℝ, 1 ≤ K → ∀ m : ℕ,
      ∀ D' : ℝ, 0 < D' → ∀ A B : Finset VisitTest,
      (∀ τ ∈ A ∪ B, lngA_GridOk φ t₀ (sc xT N) N m τ ∧ τ.B / τ.U ≤ D' / 8) →
      let S := {z | ∃ τ ∈ A, ∃ τ' ∈ B, τ.Hit₂ φ t₀ K D' τ' z z}
      (RepulsiveChaos.markLaw f t₀ S).toReal ≤ C * K ^ 2 * ∑ τ ∈ A, ∑ τ' ∈ B, τ.meanSharp D' τ' := by
  obtain ⟨C₂, hC₂, N₀, hbound⟩ := lngA_two_mass T pad Cf cf
  let C := 27 / 8 * C₂
  have hC : 0 < C := mul_pos (by norm_num) hC₂
  refine ⟨C, hC, N₀, ?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht₀ K hK m D' hD A B hAB
  let ν := RepulsiveChaos.markLaw f t₀
  let E (τ τ' : VisitTest) : Set Phase := {z | τ.Hit₂ φ t₀ K D' τ' z z}
  let Q (τ τ' : VisitTest) : ℝ := C * K ^ 2 * τ.meanSharp D' τ'
  have hpair (τ : VisitTest) (hτ : τ ∈ A) (τ' : VisitTest) (hτ' : τ' ∈ B) :
      ν (E τ τ') ≤ ENNReal.ofReal (Q τ τ') := by
    obtain ⟨ha, hsa⟩ := hAB τ (Finset.mem_union_left _ hτ)
    obtain ⟨hb, hsb⟩ := hAB τ' (Finset.mem_union_right _ hτ')
    have hCv : 0 < C₂ * K ^ 2 := mul_pos hC₂ (pow_pos (zero_lt_one.trans_le hK) _)
    have hp := lngA_sharp hN f φ t₀ K (C₂ * K ^ 2) hCv
      (hbound f hf φ hφ N hN₀ hN t₀ ht₀ K hK m) τ τ' ha hb D' hD hsa hsb
    simpa only [ν, E, Q, C, mul_assoc] using hp
  have hQ (τ : VisitTest) (hτ : τ ∈ A) (τ' : VisitTest) (hτ' : τ' ∈ B) : 0 ≤ Q τ τ' := by
    obtain ⟨hl, hu, _⟩ := lngA_grid_ok_facts hN (hAB τ (Finset.mem_union_left _ hτ)).1
    obtain ⟨hl', hu', _⟩ := lngA_grid_ok_facts hN (hAB τ' (Finset.mem_union_right _ hτ')).1
    exact mul_nonneg (mul_nonneg hC.le (sq_nonneg K)) (lngA_meanSharp_nonneg hD τ τ' hl hl' hu.le hu'.le)
  have hset : {z | ∃ τ ∈ A, ∃ τ' ∈ B, τ.Hit₂ φ t₀ K D' τ' z z} = ⋃ τ ∈ A, ⋃ τ' ∈ B, E τ τ' := by
    ext z
    simp [E]
  have hmeasure : ν (⋃ τ ∈ A, ⋃ τ' ∈ B, E τ τ') ≤
      ENNReal.ofReal (∑ τ ∈ A, ∑ τ' ∈ B, Q τ τ') := by
    calc
      _ ≤ ∑ τ ∈ A, ν (⋃ τ' ∈ B, E τ τ') := measure_biUnion_finset_le _ _
      _ ≤ ∑ τ ∈ A, ∑ τ' ∈ B, ν (E τ τ') :=
        Finset.sum_le_sum fun τ _ => measure_biUnion_finset_le _ _
      _ ≤ ∑ τ ∈ A, ∑ τ' ∈ B, ENNReal.ofReal (Q τ τ') :=
        Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun τ' hτ' => hpair τ hτ τ' hτ'
      _ = _ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun τ hτ => Finset.sum_nonneg (hQ τ hτ))]
        exact Finset.sum_congr rfl fun τ hτ => (ENNReal.ofReal_sum_of_nonneg (hQ τ hτ)).symm
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeasure
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun τ hτ => Finset.sum_nonneg (hQ τ hτ)))] at hreal
  change (ν {z | ∃ τ ∈ A, ∃ τ' ∈ B, τ.Hit₂ φ t₀ K D' τ' z z}).toReal ≤ _
  rw [hset]
  simpa only [Q, Finset.mul_sum] using hreal

end ChaosF.Proofs
