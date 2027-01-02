module

public import VPFPChaos.Tracking.Core.Reg.Kernel
public import VPFPChaos.Tracking.Core.Interface
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Item (2): the integrand `z ↦ J_a(y,(Φ^w_{s,t} z).1)` is `Cⁿ` with bounded derivatives

The kernel `p ↦ J_a(y,p.1)` on the phase space has bounded derivatives of every order
(`trkCR_Jfst_bound`, from `trkCR_Ja_cd` by the linear map `fst`).  Composed with the fixed-noise
flow, whose derivatives of orders `1..n` are bounded uniformly by `trkC_FlowSmooth`, the integrand
has derivatives of orders `0..n` bounded uniformly in `w, s, t, z` (`trkCR_integrand_bound`).
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

/-- The kernel on the phase space, `p ↦ J_a(y,p.1)_jc`: smooth with bounded derivatives. -/
lemma trkCR_Jfst_bound {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos)
    (jc : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Pos × Pos => trkP3_Ja φ a y p.1 jc) ∧
      ∀ j : ℕ, ∃ M : ℝ, ∀ p : Pos × Pos,
        ‖iteratedFDeriv ℝ j (fun p : Pos × Pos => trkP3_Ja φ a y p.1 jc) p‖ ≤ M := by
  obtain ⟨hJcd, hJb⟩ := trkCR_Ja_cd hφ ha y jc
  refine ⟨hJcd.comp contDiff_fst, fun j => ?_⟩
  obtain ⟨M, hM⟩ := hJb j
  refine ⟨M, fun p => ?_⟩
  have hi : ((j : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have key : iteratedFDeriv ℝ j (fun p : Pos × Pos => trkP3_Ja φ a y p.1 jc) p =
      (iteratedFDeriv ℝ j (fun x : Pos => trkP3_Ja φ a y x jc) p.1).compContinuousLinearMap
        fun _ => ContinuousLinearMap.fst ℝ Pos Pos :=
    ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ Pos Pos) hJcd p hi
  have hP : ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Pos Pos)
  calc ‖iteratedFDeriv ℝ j (fun p : Pos × Pos => trkP3_Ja φ a y p.1 jc) p‖
      = ‖(iteratedFDeriv ℝ j (fun x : Pos => trkP3_Ja φ a y x jc) p.1).compContinuousLinearMap
          fun _ => ContinuousLinearMap.fst ℝ Pos Pos‖ := by rw [key]
    _ ≤ ‖iteratedFDeriv ℝ j (fun x : Pos => trkP3_Ja φ a y x jc) p.1‖ *
          ∏ _i : Fin j, ‖ContinuousLinearMap.fst ℝ Pos Pos‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ j (fun x : Pos => trkP3_Ja φ a y x jc) p.1‖ * 1 :=
        mul_le_mul_of_nonneg_left hP (norm_nonneg _)
    _ ≤ M := by rw [mul_one]; exact hM p.1

/-- **Item (2).**  For each `n` there is one constant `M` such that, for all noises `w`, all
`0 ≤ s ≤ t ≤ T` and all `z`, the integrand `z ↦ J_a(y,(Φ^w_{s,t} z).1)` is `Cⁿ` with all its
derivatives of orders `0..n` bounded by `M`.  Uses `trkC_FlowSmooth` for the flow. -/
theorem trkCR_integrand_bound {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hF : trkC_FlowSmooth) (hT : 0 < T) (hν0 : 0 ≤ ν)
    (hE_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bd : ∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M)
    (hField : trkS2_FieldData T C₀ E)
    {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) {a : ℝ} (ha : 0 < a) (y : Pos) (jc : Fin 3)
    (n : ℕ) :
    ∃ M : ℝ, ∀ (w : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      ContDiff ℝ n (fun z : Phase => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) ∧
      ∀ j : ℕ, j ≤ n → ∀ z : Phase,
        ‖iteratedFDeriv ℝ j
          (fun z : Phase => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) z‖ ≤ M := by
  obtain ⟨hJcd', hJb⟩ := trkCR_Jfst_bound hφ ha y jc
  choose Mg hMg using hJb
  obtain ⟨MF, hMF⟩ := hF T C₀ ν E hT.le hν0 hField hE_smooth hE_bd n
  set D : ℝ := max 1 MF with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  set Cg : ℝ := ∑ i ∈ Finset.range (n + 1), |Mg i| with hCg
  have hCg0 : 0 ≤ Cg := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set M : ℝ := ∑ j ∈ Finset.range (n + 1), (j.factorial : ℝ) * Cg * D ^ j with hM
  refine ⟨M, fun w s t hs hst htT => ?_⟩
  obtain ⟨hΦcd, hΦb⟩ := hMF w s t hs hst htT
  have hgcd : ContDiff ℝ n (fun p : Phase => trkP3_Ja φ a y p.1 jc) :=
    hJcd'.of_le (by exact_mod_cast le_top)
  have hcomp : ContDiff ℝ n (fun z : Phase => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) :=
    hgcd.comp hΦcd
  refine ⟨hcomp, fun j hj z => ?_⟩
  have hC : ∀ i, i ≤ j → ‖iteratedFDeriv ℝ i (fun p : Phase => trkP3_Ja φ a y p.1 jc)
      (trkS2_flowMap hField hT.le hν0 w s t z)‖ ≤ Cg := by
    intro i hi
    refine (hMg i _).trans ?_
    exact le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun k => |Mg k|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hj))))
  have hD' : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i (trkS2_flowMap hField hT.le hν0 w s t) z‖
      ≤ D ^ i := by
    intro i hi1 hin
    refine (hΦb i hi1 (hin.trans hj) z).trans ?_
    exact (le_max_right _ _).trans (le_self_pow₀ hD1 (by omega))
  have hΦj : ContDiff ℝ j (trkS2_flowMap hField hT.le hν0 w s t) := hΦcd.of_le (by exact_mod_cast hj)
  have hgj : ContDiff ℝ j (fun p : Phase => trkP3_Ja φ a y p.1 jc) := hgcd.of_le (by exact_mod_cast hj)
  have hbd := norm_iteratedFDeriv_comp_le hgj hΦj (le_refl _) z hC hD'
  calc ‖iteratedFDeriv ℝ j
          (fun z : Phase => trkP3_Ja φ a y (trkS2_flowMap hField hT.le hν0 w s t z).1 jc) z‖
      = ‖iteratedFDeriv ℝ j ((fun p : Phase => trkP3_Ja φ a y p.1 jc) ∘
          trkS2_flowMap hField hT.le hν0 w s t) z‖ := rfl
    _ ≤ (j.factorial : ℝ) * Cg * D ^ j := hbd
    _ ≤ M := by
        refine Finset.single_le_sum (f := fun k : ℕ => (k.factorial : ℝ) * Cg * D ^ k)
          (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end VPFPChaos.Tracking.Core
