module
public import ChaosF.Section5.Proofs.MidColourGuard
public import ChaosF.Section5.Proofs.MidColumnTests
public import ChaosF.Section5.Proofs.CentralGramVariance
public import ChaosF.Section5.Proofs.CentralDefectMeas

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical Set MeasureTheory

noncomputable def midClipArray {N : ℕ} (C : Phase→Phase→Phase×ℝ) (w : Config N)
    (i k : Fin N) : Phase×ℝ := if i=k then 0 else C (w i) (w k)

noncomputable def midPartRow {N : ℕ} (C : Phase→Phase→Phase×ℝ) (c : Fin N→Bool) (w : Config N)
    (i : Fin N) : Phase×ℝ := midColourSum (midClipArray C w) c i

noncomputable def midLinearColumn {N : ℕ} (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) (y : Phase) :=
  ∑ i∈S.filter (fun i=>c i=true),G (w i) y (midPartRow C c w i).1

noncomputable def midPositiveColumn {N : ℕ} (W : Phase→Phase→ℝ) (C : Phase→Phase→Phase×ℝ)
    (U ell : ℝ) (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) (y : Phase) :=
  ∑ i∈S.filter (fun i=>c i=true),U*W (w i) y*F0 (4*‖midPartRow C c w i‖/ell)

theorem mid_part_row_meas {N : ℕ} (C : Phase→Phase→Phase×ℝ) (hC : Measurable (Function.uncurry C))
    (c : Fin N→Bool) (i : Fin N) : Measurable (fun w : Config N=>midPartRow C c w i) := by
  unfold midPartRow midColourSum midClipArray
  apply Finset.measurable_sum
  intro k _
  by_cases hc : c k <;> by_cases hk : i=k <;> simp [hc,hk]
  have hm : Measurable (fun w : Config N=>(w i,w k)) := (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  exact hC.comp hm

theorem mid_part_row_congr {N : ℕ} (C : Phase→Phase→Phase×ℝ) (c : Fin N→Bool) (w w' : Config N)
    (h : ∀ i,c i=true→w i=w' i) (i : Fin N) (hi : c i=true) :
    midPartRow C c w i=midPartRow C c w' i := by
  unfold midPartRow midColourSum midClipArray
  apply sum_congr rfl
  intro k _
  by_cases hk : c k=true
  · simp only [hk,ite_true,h i hi,h k hk]
  · simp [hk]

theorem mid_linear_column_meas {N : ℕ} (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (hG : Measurable (Function.uncurry G)) (hC : Measurable (Function.uncurry C))
    (S : Finset (Fin N)) (c : Fin N→Bool) : Measurable (Function.uncurry (midLinearColumn G C S c)) := by
  unfold midLinearColumn Function.uncurry
  apply Finset.measurable_sum
  intro i _
  have hm : Measurable (fun p : Config N×Phase=>(p.1 i,p.2)) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hG' : Measurable (fun p : Config N×Phase=>G (p.1 i) p.2) := hG.comp hm
  exact central_eval_meas hG' (measurable_fst.comp ((mid_part_row_meas C hC c i).comp measurable_fst))

theorem mid_positive_column_meas {N : ℕ} (W : Phase→Phase→ℝ) (C : Phase→Phase→Phase×ℝ)
    (hW : Measurable (Function.uncurry W)) (hC : Measurable (Function.uncurry C))
    (U ell : ℝ) (S : Finset (Fin N)) (c : Fin N→Bool) : Measurable (Function.uncurry (midPositiveColumn W C U ell S c)) := by
  unfold midPositiveColumn Function.uncurry F0
  apply Finset.measurable_sum
  intro i _
  have hm : Measurable (fun p : Config N×Phase=>(p.1 i,p.2)) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hrow : Measurable (fun p : Config N×Phase=>4*‖midPartRow C c p.1 i‖/ell) := (measurable_const.mul ((mid_part_row_meas C hC c i).comp measurable_fst).norm).div_const ell
  exact (measurable_const.mul (hW.comp hm)).mul
    (hrow.mul (hrow.min measurable_const))

theorem mid_linear_column_congr {N : ℕ} (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w w' : Config N)
    (h : ∀ i,c i=true→w i=w' i) (y : Phase) :
    midLinearColumn G C S c w y=midLinearColumn G C S c w' y := by
  unfold midLinearColumn
  apply sum_congr rfl; intro i hi
  rw [h i (mem_filter.mp hi).2,mid_part_row_congr C c w w' h i (mem_filter.mp hi).2]

theorem mid_positive_column_congr {N : ℕ} (W : Phase→Phase→ℝ) (C : Phase→Phase→Phase×ℝ) (U ell : ℝ)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w w' : Config N)
    (h : ∀ i,c i=true→w i=w' i) (y : Phase) :
    midPositiveColumn W C U ell S c w y=midPositiveColumn W C U ell S c w' y := by
  unfold midPositiveColumn
  apply sum_congr rfl; intro i hi
  rw [h i (mem_filter.mp hi).2,mid_part_row_congr C c w w' h i (mem_filter.mp hi).2]

/-- Exact conditional signed variance in the Gram of the derivative,
not a coarser Gram of the visit weight. -/
theorem mid_linear_column_moments {N : ℕ} (hN : 0<N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (hG : Measurable (Function.uncurry G)) (hGc : ∀ x,∫ y,G x y ∂μ=0)
    (M : ℝ) (hM : 0≤M) (hGb : ∀ x y,‖G x y‖≤M)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) (B D₂ : ℝ) (hB : 0≤B)
    (hΓ : ∀ i∈S,∑ j∈S,visitGram μ N (fun x y=>‖G x y‖) (w i) (w j)≤B)
    (hD : ∑ i∈S,‖midPartRow C c w i‖^2≤D₂) :
    Integrable (midLinearColumn G C S c w) μ ∧ Integrable (fun y=>(midLinearColumn G C S c w y)^2) μ ∧
      (∫ y,midLinearColumn G C S c w y ∂μ)=0 ∧
      (N:ℝ)*(∫ y,(midLinearColumn G C S c w y)^2 ∂μ)≤B*D₂ := by
  let T := S.filter (fun i=>c i=true)
  let D := fun i=>‖midPartRow C c w i‖
  let F := fun i y=>G (w i) y (midPartRow C c w i).1
  let W := fun x y=>‖G x y‖
  have hGm (i : Fin N) : Measurable (G (w i)) := hG.comp (measurable_const.prodMk measurable_id)
  have hFm (i : Fin N) : Measurable (F i) := central_eval_meas (hGm i) measurable_const
  have hFb (i : Fin N) (y : Phase) : |F i y|≤1*D i*W (w i) y := by
    have h := (G (w i) y).le_opNorm (midPartRow C c w i).1
    have h' : ‖(midPartRow C c w i).1‖≤D i := le_max_left _ _
    exact h.trans ((mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq (by unfold W; ring))
  have hFI (i : Fin N) : Integrable (F i) μ :=
    (integrable_const (D i*M)).mono' (hFm i).aestronglyMeasurable (ae_of_all _ fun y=>
      (hFb i y).trans (by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hGb _ _) (norm_nonneg _)))
  have hGint (i : Fin N) : Integrable (G (w i)) μ :=
    (integrable_const M).mono' (hGm i).aestronglyMeasurable (ae_of_all _ fun y=>hGb _ _)
  have hFcz (i : Fin N) : ∫ y,F i y ∂μ=0 := by
    unfold F
    rw [←ContinuousLinearMap.integral_apply (hGint i),hGc]
    simp
  have hSum : Integrable (midLinearColumn G C S c w) μ := integrable_finsetSum T (fun i _=>hFI i)
  have hBound (y : Phase) : |midLinearColumn G C S c w y|≤∑ i∈T,D i*M := by
    unfold midLinearColumn
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _=>(hFb i y).trans
      (by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hGb _ _) (norm_nonneg _)))
  have hB0 : 0≤∑ i∈T,D i*M := sum_nonneg fun i _=>mul_nonneg (norm_nonneg _) hM
  have hSq : Integrable (fun y=>(midLinearColumn G C S c w y)^2) μ := by
    exact (integrable_const ((∑ i∈T,D i*M)^2)).mono' (hSum.aestronglyMeasurable.pow 2) (ae_of_all _ fun y=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs (midLinearColumn G C S c w y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound y) 2)
  refine ⟨hSum,hSq,?_,?_⟩
  · unfold midLinearColumn
    rw [integral_finsetSum T (fun i _=>hFI i)]
    simp_rw [hFcz,sum_const_zero]
  · have hΓ' (i : Fin N) (hi : i∈T) : ∑ j∈T,visitGram μ N W (w i) (w j)≤B :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _=>by unfold visitGram W; positivity)).trans (hΓ i (mem_filter.mp hi).1)
    have hr := central_gram_variance μ hN T w W M 1 B hM zero_le_one hG.norm
      (fun x y=>⟨norm_nonneg _,hGb x y⟩) D (fun i=>norm_nonneg _) F hFm hFb hΓ'
    have hD' : ∑ i∈T,(D i)^2≤D₂ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>sq_nonneg _)).trans hD
    exact hr.trans (by simp only [one_pow,one_mul]; exact mul_le_mul_of_nonneg_left hD' hB)

end ChaosF.Proofs
