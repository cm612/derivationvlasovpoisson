module
public import RepulsiveChaos.Long.Affine.Lower
public import RepulsiveChaos.Long.Affine.Defs
public import RepulsiveChaos.Fast.Count.Basic

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- Every group key of a centre family is witnessed by a tent point of that group. -/
theorem groupTentPoint_exists {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (fam : CentreFamily n) (K : GroupKey)
    (hK : K ∈ groupKeys p a H s fam) :
    ∃ z, z ∈ groupTentPoints p a H s fam K := by
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hK
  refine ⟨((fam.centre q).anchor, (fam.centre q).time), ?_⟩
  unfold groupTentPoints
  refine Finset.mem_biUnion.mpr ⟨q, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  · refine Finset.mem_image.mpr ⟨(fam.centre q).time, ?_, rfl⟩
    unfold centreTimes
    cases h : (fam.centre q).previous <;> simp

/-- AC5: bounded frame weights per group, `∑_{b ∈ F} groupChi K b ≤ C`, from one
interior point of the group (its tent point) and the lattice frame sum. -/
theorem group_chi_frame_sum (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho, LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam, ∀ F : Finset Frame,
      ∑ b ∈ F, groupChi p a H s fam K b ≤ C := by
  obtain ⟨Cc, hCc, Nc, hc⟩ := group_chi_le D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cχ, hCχ, hw⟩ := FastProofs.frame_weight_sum
  obtain ⟨N₁, ht⟩ := tentpoint_time_interior D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨Cc * Cχ, mul_pos hCc hCχ, max Nc N₁, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam K hK F
  have hN1 : Nc ≤ p.N := (le_max_left _ _).trans hN
  have hN2 : N₁ ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨z, hz⟩ := groupTentPoint_exists p a H s fam K hK
  have hzI : z.2 ∈ groupInterior p a H s fam K :=
    ht p a hfix hN2 full H s rho hL fam hfam K hK z hz
  have hzL : z.1 ∈ groupLabels p a H s fam K := tent_anchor_label p a H s fam K z hz
  have hb : ∀ b ∈ F, groupChi p a H s fam K b ≤ Cc * frameChi a H z.2 b z.1 :=
    fun b _ => hc p a hfix hN1 full H s rho hL fam hfam K hK b z.1 hzL z.2 hzI
  calc ∑ b ∈ F, groupChi p a H s fam K b
      ≤ ∑ b ∈ F, Cc * frameChi a H z.2 b z.1 := Finset.sum_le_sum hb
    _ = Cc * ∑ b ∈ F, velocityWeight (scaledV a H z.2 z.1 - frameVec b) := by
        rw [Finset.mul_sum]
        rfl
    _ ≤ Cc * Cχ := mul_le_mul_of_nonneg_left (hw F _) hCc.le

end RepulsiveChaos
