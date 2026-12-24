module
public import RepulsiveChaos.Step.Rest.StepTransfer
public import RepulsiveChaos.Step.Rest.ExteriorSecant
public import RepulsiveChaos.Step.Rest.Rows
public import RepulsiveChaos.Step.Virial.Defs

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

noncomputable def exteriorAbsRow {N : ℕ} (χ : ℝ → ℝ) (δ σ d : ℝ)
    (Z : Config N) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    charge N*‖smallExteriorKernel χ (coreRadius δ N) σ d ((Z i).1-(Z j).1)‖

theorem exteriorAbsRow_continuous {N : ℕ} (hN : 1≤N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (δ σ d : ℝ) (hσ : 0<σ) (hσ' : σ<1) (i : Fin N) :
    Continuous (fun Z : Config N => exteriorAbsRow χ δ σ d Z i) := by
  have hK := (coreForce_bound (coreRadius_pos hN δ) hσ hσ').1
  unfold exteriorAbsRow
  apply continuous_finsetSum
  intro j _
  have hX : Continuous (fun Z : Config N => (Z i).1-(Z j).1) :=
    (continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j))
  have hcut : Continuous (fun Z : Config N => 1-χ (‖(Z i).1-(Z j).1‖/(d/4))) :=
    continuous_const.sub (hχ.smooth.continuous.comp (hX.norm.div_const _))
  simp_rw [smallExteriorKernel_eq]
  exact continuous_const.mul ((hcut.smul (hK.comp hX)).norm)

theorem exteriorAbsRow_cap {N : ℕ} (hN : 1≤N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (δ σ d : ℝ) (hδ : 0<δ) (hσ : 0<σ) (hσ' : σ<1) (Z : Config N) (i : Fin N) :
    0≤exteriorAbsRow χ δ σ d Z i ∧ exteriorAbsRow χ δ σ d Z i≤(N:ℝ)^2 := by
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := by linarith
  have hq : 0≤charge N := by unfold charge; positivity
  have hK (x : Pos) : ‖smallExteriorKernel χ (coreRadius δ N) σ d x‖≤(N:ℝ)^2 := by
    rw [smallExteriorKernel_eq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hχ.range _).2)]
    refine (mul_le_mul_of_nonneg_right (show 1-χ (‖x‖/(d/4))≤1 by linarith [(hχ.range (‖x‖/(d/4))).1]) (norm_nonneg _)).trans ?_
    rw [one_mul]
    refine ((coreForce_bound (coreRadius_pos hN δ) hσ hσ').2 x).trans ?_
    unfold coreRadius
    rw [← Real.rpow_mul hn.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num; linarith)
  unfold exteriorAbsRow
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg hq (norm_nonneg _),?_⟩
  calc
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin N => j ≠ i),charge N*(N:ℝ)^2 :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hK _) hq
    _ ≤ (N:ℝ)*(charge N*(N:ℝ)^2) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)) (by positivity)
    _ = _ := by unfold charge; field_simp

/-- For a WHOLE component union, every outside source lies beyond the
support of the inner cutoff. This is the precise use of separation in GT5. -/
theorem whole_component_exterior_le {N : ℕ} (hN : 1≤N) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (δ σ d a b : ℝ) (hd : 0<d) (γ : ℝ → Config N) (S : Finset (Fin N))
    (hS : WholeComponents γ a b d S) (t : ℝ) (ht : t∈Icc a b) (i : Fin N) (hi : i∈S) :
    (∑ j ∈ Finset.univ.filter (fun j => j∉S), physicalPairForce δ σ (γ t) i j) ≤
      exteriorAbsRow χ δ σ d (γ t) i := by
  unfold exteriorAbsRow
  have hsub : (Finset.univ.filter (fun j => j∉S)) ⊆ Finset.univ.filter (fun j => j≠i) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (Finset.mem_filter.mp hj).2 (h.symm ▸ hi)⟩
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j => j∉S),
         charge N*‖smallExteriorKernel χ (coreRadius δ N) σ d ((γ t i).1-(γ t j).1)‖ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : ¬sameComponent γ a b d i j := fun h => (Finset.mem_filter.mp hj).2 (hS i hi j h)
      have hsep := separation_of_not_same γ a b d hd i j hne t ht
      rw [smallExteriorKernel,small_radial_zero χ hχ δ σ d hd _ (by linarith),sub_zero]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by unfold charge; positivity

end RepulsiveChaos.StepRest
