module
public import ChaosF.Section6.Proofs.CoarseDispField

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem coarseDisp_intervalIntegrable {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2) (z z' : Phase) :
    ∀ t ∈ F.hor N, ∀ u ∈ F.hor N, IntervalIntegrable (coarseDispForce F N s z z') volume t u := by
  obtain ⟨k,hke,hc⟩ := coarseDispForce_clamp s P Bs T pad Cf cf h hP hpad
  have hcont := hc.comp ((continuous_const (y:=(z,z'))).prodMk continuous_id)
  have hcont' : ContinuousOn (coarseDispForce F N s z z') (F.hor N) := by
    refine hcont.continuousOn.congr ?_
    intro t ht
    change coarseDispForce F N s z z' t = coarseDispForce F N s z z' (k t)
    rw [hke t ht]
  intro t ht u hu
  exact (hcont'.mono (uIcc_subset_Icc ht hu)).intervalIntegrable

theorem coarseDisp_primitive_delta {F : Pred} {N : ℕ} (s t u : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (ht : t ∈ F.hor N) (hu : u ∈ F.hor N) (z z' : Phase) :
    coarseDispPrimitive F N s t z z' - coarseDispPrimitive F N s u z z' =
      (charge N*scTau N) • ∫ a in u..t, coarseDispForce F N s z z' a := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by linarith [show 0 ≤ scTau N from (Real.rpow_pos_of_pos hn _).le]⟩
  have hi := coarseDisp_intervalIntegrable s P Bs T pad Cf cf h hP hpad z z'
  unfold coarseDispPrimitive
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht.1,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hu.1,←smul_sub]
  congr 1
  exact intervalIntegral.integral_interval_sub_left (hi F.α hα t ht) (hi F.α hα u hu)

theorem coarseDisp_primitive_lip {F : Pred} {N : ℕ} (s t u : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hpad : scTau N ≤ pad/2)
    (ht : t ∈ F.hor N) (hu : u ∈ F.hor N) (z z' : Phase) :
    ‖coarseDispPrimitive F N s t z z' - coarseDispPrimitive F N s u z z'‖ ≤
      charge N*scTau N*(max 0 (Bs 0)/scRf N^2)*|t-u| := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hτ : 0 ≤ scTau N := (Real.rpow_pos_of_pos hn _).le
  rw [coarseDisp_primitive_delta s t u P Bs T pad Cf cf h hP hpad ht hu z z',norm_smul,Real.norm_of_nonneg (mul_nonneg hq hτ)]
  have hh : ‖∫ a in u..t, coarseDispForce F N s z z' a‖ ≤ (max 0 (Bs 0)/scRf N^2)*|t-u| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun a _ =>
      (coarseDispForce_bound s P Bs T pad Cf cf h hP z z' a).trans
        (div_le_div_of_nonneg_left (le_max_left _ _) (by positivity)
          (pow_le_pow_left₀ hR.le (by linarith [norm_nonneg ((F.E.φ a s z).1-(F.E.φ a s z').1)]) _)))
  exact (mul_le_mul_of_nonneg_left hh (mul_nonneg hq hτ)).trans_eq (by ring)

theorem coarseField_primitive_delta {F : Pred} {N : ℕ} (s t u : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (ht : t ∈ F.hor N) (hu : u ∈ F.hor N) (z : Phase) :
    coarseFieldPrimitive F N s t z - coarseFieldPrimitive F N s u z =
      scTau N • ∫ a in u..t, ChaosF.E F.E.f a (F.E.φ a s z).1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by linarith [show 0 ≤ scTau N from (Real.rpow_pos_of_pos hn _).le]⟩
  have hc := coarseField_continuousOn s P Bs T pad Cf cf h hpad z
  have hi (t' : ℝ) (ht' : t' ∈ F.hor N) : IntervalIntegrable (fun u => ChaosF.E F.E.f u (F.E.φ u s z).1) volume F.α t' :=
    (hc.mono (uIcc_subset_Icc hα ht')).intervalIntegrable
  unfold coarseFieldPrimitive
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht.1,
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hu.1,←smul_sub]
  congr 1
  exact intervalIntegral.integral_interval_sub_left (hi t ht) (hi u hu)

theorem coarseField_primitive_bound {F : Pred} {N : ℕ} (s t : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (ht : t ∈ F.hor N) (z : Phase) :
    ‖coarseFieldPrimitive F N s t z‖ ≤ scTau N^2*Cf := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide : 0<2) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  unfold coarseFieldPrimitive
  rw [norm_smul,Real.norm_of_nonneg hτ.le]
  have hh : ‖∫ u in Icc F.α t, ChaosF.E F.E.f u (F.E.φ u s z).1‖ ≤ Cf*scTau N := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht.1]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=Cf) ?_).trans ?_
    · intro u hu
      rw [uIoc_of_le ht.1] at hu
      exact coarseField_bound s P Bs T pad Cf cf h hpad z u ⟨hu.1.le,hu.2.trans ht.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) h.env.data.C_pos.le
  exact (mul_le_mul_of_nonneg_left hh hτ.le).trans_eq (by ring)
end ChaosF.Proofs
