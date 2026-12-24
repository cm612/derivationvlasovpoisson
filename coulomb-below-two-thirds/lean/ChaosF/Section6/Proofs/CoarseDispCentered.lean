module
public import ChaosF.Section6.Proofs.CoarseDispTime
public import ChaosF.Section6.Proofs.CoarseDispCap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseCenteredRow (F : Pred) (N : ℕ) (s t : ℝ) (μ : Measure Phase) (Z : Config N) (i : Fin N) : Pos :=
    ∑ j ∈ univ.erase i, (coarseDispPrimitive F N s t (Z i) (Z j) - ∫ z', coarseDispPrimitive F N s t (Z i) z' ∂μ)

theorem coarseDisp_integrable {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (ht : t ∈ F.hor N) (μ : Measure Phase) [IsProbabilityMeasure μ] (z : Phase) :
    Integrable (coarseDispPrimitive F N s t z) μ := by
  have hm := coarseDispPrimitive_meas s t P Bs T pad Cf cf h hP hpad ht
  have hmap : Measurable (fun y : Phase => (z,y)) := measurable_const.prodMk measurable_id
  exact Integrable.of_bound (hm.comp hmap).aestronglyMeasurable _
    (ae_of_all _ fun y => coarseDisp_cap s t P Bs T pad Cf cf h hP hpad hsmall ht z y)

theorem coarseCentered_lip {F : Pred} {N : ℕ} (s t u : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (ht : t ∈ F.hor N) (hu : u ∈ F.hor N)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (Z : Config N) (i : Fin N) :
    ‖coarseCenteredRow F N s t μ Z i-coarseCenteredRow F N s u μ Z i‖ ≤
      2*scTau N*(max 0 (Bs 0)/scRf N^2)*|t-u| := by
  let Y := coarseDispPrimitive F N s t (Z i)
  let Y' := coarseDispPrimitive F N s u (Z i)
  let L := charge N*scTau N*(max 0 (Bs 0)/scRf N^2)*|t-u|
  have hL : 0 ≤ L := by unfold L charge scTau scRf powScale; positivity
  have hY := coarseDisp_integrable s t P Bs T pad Cf cf h hP hpad hsmall ht μ (Z i)
  have hY' := coarseDisp_integrable s u P Bs T pad Cf cf h hP hpad hsmall hu μ (Z i)
  have hYlip (y : Phase) : ‖Y y-Y' y‖ ≤ L := coarseDisp_primitive_lip s t u P Bs T pad Cf cf h hP hpad ht hu (Z i) y
  have hm : ‖(∫ y,Y y ∂μ)-(∫ y,Y' y ∂μ)‖ ≤ L := by
    rw [←integral_sub hY hY']
    simpa using norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ hYlip)
  have hrow (j : Fin N) : ‖(Y (Z j) - ∫ y,Y y ∂μ)-(Y' (Z j)-∫ y,Y' y ∂μ)‖ ≤ 2*L := by
    have he : (Y (Z j) - ∫ y,Y y ∂μ)-(Y' (Z j)-∫ y,Y' y ∂μ) =
        (Y (Z j)-Y' (Z j))-((∫ y,Y y ∂μ)-(∫ y,Y' y ∂μ)) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans ((add_le_add (hYlip (Z j)) hm).trans_eq (by ring))
  unfold coarseCenteredRow
  rw [←sum_sub_distrib]
  change ‖∑ j ∈ univ.erase i, ((Y (Z j)-∫ y,Y y ∂μ)-(Y' (Z j)-∫ y,Y' y ∂μ))‖ ≤ _
  have hcard : ((univ.erase i).card:ℝ) ≤ N := by exact_mod_cast (show (univ.erase i).card ≤ N from by simpa using card_le_univ (univ.erase i))
  have ⟨_,_,_,_,_,_,hq,_,_,_,_,_,_⟩ := coarse_scale_bounds N h.two
  calc
    _ ≤ ∑ j ∈ univ.erase i, ‖(Y (Z j)-∫ y,Y y ∂μ)-(Y' (Z j)-∫ y,Y' y ∂μ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ univ.erase i, 2*L := sum_le_sum fun j _ => hrow j
    _ = ((univ.erase i).card:ℝ)*(2*L) := by simp
    _ ≤ (N:ℝ)*(2*L) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by unfold L; rw [show (N:ℝ)*(2*(charge N*scTau N*(max 0 (Bs 0)/scRf N^2)*|t-u|))=
        ((N:ℝ)*charge N)*(2*scTau N*(max 0 (Bs 0)/scRf N^2)*|t-u|) by ring,hq,one_mul]
end ChaosF.Proofs
