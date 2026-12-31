module

public import RieszChaos.ProofsB.Cut.OuterAnnulusRegular

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

lemma cut_outer_annulus_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      |bKernel (cut_annulus_pair α χ a r f) t z z'| ≤ C := by
  have hr : 0 < r := ha.trans_le har
  obtain ⟨C1, hC1, hb1⟩ := msh_rkPhys_bound hα hbase hχ ha
  obtain ⟨C2, hC2, hb2⟩ := msh_rkPhys_bound hα hbase hχ hr
  refine ⟨2 * C1 + 2 * C2, by positivity, fun t ht z z' => ?_⟩
  rw [cut_outer_annulus_eq_rkPhys hbase.toC2 hα hχ ha har ht]
  have h1 := abs_le.1 (hb1 t ht (z, z'))
  have h2 := abs_le.1 (hb1 t ht (z', z))
  have h3 := abs_le.1 (hb2 t ht (z, z'))
  have h4 := abs_le.1 (hb2 t ht (z', z))
  rw [abs_le]
  constructor <;> linarith

lemma cut_outer_annulus_fderiv_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) p‖ ≤ C := by
  have hr : 0 < r := ha.trans_le har
  obtain ⟨C1, hC1, hb1⟩ := rk_rkDg_norm_le hα hbase hχ ha
  obtain ⟨C2, hC2, hb2⟩ := rk_rkDg_norm_le hα hbase hχ hr
  refine ⟨2 * C1 * (1 + ‖mshSwap‖) + 2 * C2 * (1 + ‖mshSwap‖), by positivity, fun t ht p => ?_⟩
  have hd : fderiv ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) p =
      cut_outer_annulus_dg α χ a r f t p :=
    (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har ht p).fderiv
  rw [hd]
  unfold cut_outer_annulus_dg
  have e1 := hb1 t ht p
  have e2 := hb1 t ht (p.2, p.1)
  have e3 := hb2 t ht p
  have e4 := hb2 t ht (p.2, p.1)
  have s1 : ‖(rkDg α χ a f t (p.2, p.1)).comp mshSwap‖ ≤ C1 * ‖mshSwap‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right e2 (norm_nonneg _))
  have s2 : ‖(rkDg α χ r f t (p.2, p.1)).comp mshSwap‖ ≤ C2 * ‖mshSwap‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right e4 (norm_nonneg _))
  have hnn : 0 ≤ ‖mshSwap‖ := norm_nonneg _
  calc _ ≤ ‖rkDg α χ a f t p + (rkDg α χ a f t (p.2, p.1)).comp mshSwap‖ +
        ‖rkDg α χ r f t p + (rkDg α χ r f t (p.2, p.1)).comp mshSwap‖ := norm_sub_le _ _
    _ ≤ (‖rkDg α χ a f t p‖ + ‖(rkDg α χ a f t (p.2, p.1)).comp mshSwap‖) +
        (‖rkDg α χ r f t p‖ + ‖(rkDg α χ r f t (p.2, p.1)).comp mshSwap‖) :=
          add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ 2 * C1 * (1 + ‖mshSwap‖) + 2 * C2 * (1 + ‖mshSwap‖) := by
          nlinarith [e1, e3, s1, s2]

end RieszChaos.ProofsB
