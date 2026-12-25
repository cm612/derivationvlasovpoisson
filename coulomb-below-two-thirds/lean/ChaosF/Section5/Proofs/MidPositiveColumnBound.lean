module
public import ChaosF.Section5.Proofs.MidLinearColumn

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical Set MeasureTheory

/-- The large positive mean is estimated by the quadratic branch of
F0, while the sample-only column cap uses its linear branch. -/
theorem mid_positive_column_mean {N : ℕ} (hN : 0<N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (W : Phase→Phase→ℝ) (C : Phase→Phase→Phase×ℝ)
    (hW : Measurable (Function.uncurry W)) (U ell M m : ℝ) (hU : 0≤U) (hell : 0<ell)
    (hM : 0≤M) (hm : 0≤m) (hWb : ∀ x y,0≤W x y ∧ W x y≤M)
    (hWr : ∀ x,∫ y,W x y ∂μ≤M*m/N)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) (D₂ : ℝ)
    (hD : ∑ i∈S,‖midPartRow C c w i‖^2≤D₂) :
    Integrable (midPositiveColumn W C U ell S c w) μ ∧
      (∀ y,0≤midPositiveColumn W C U ell S c w y) ∧
      (N:ℝ)*(∫ y,midPositiveColumn W C U ell S c w y ∂μ)≤16*U*M*m/ell^2*D₂ := by
  let T := S.filter (fun i=>c i=true)
  let D := fun i=>‖midPartRow C c w i‖
  let R := fun i=>F0 (4*D i/ell)
  let F := fun i y=>U*W (w i) y*R i
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hD0 (i : Fin N) : 0≤D i := norm_nonneg _
  have hR (i : Fin N) : 0≤R i := by unfold R F0; positivity
  have hR₂ (i : Fin N) : R i≤16*(D i)^2/ell^2 := by
    unfold R F0
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by ring)
  have hWm (i : Fin N) : Measurable (W (w i)) := hW.comp (measurable_const.prodMk measurable_id)
  have hWi (i : Fin N) : Integrable (W (w i)) μ :=
    (integrable_const M).mono' (hWm i).aestronglyMeasurable (ae_of_all _ fun y=>by
      rw [Real.norm_of_nonneg (hWb _ _).1]; exact (hWb _ _).2)
  have hFI (i : Fin N) : Integrable (F i) μ := ((hWi i).const_mul _).mul_const _
  refine ⟨integrable_finsetSum T (fun i _=>hFI i),fun y=>sum_nonneg (fun i _=>mul_nonneg (mul_nonneg hU (hWb _ _).1) (hR i)),?_⟩
  have hterm (i : Fin N) : (N:ℝ)*(∫ y,F i y ∂μ)≤16*U*M*m/ell^2*(D i)^2 := by
    unfold F
    rw [integral_mul_const,integral_const_mul]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hWr (w i)) hU) (hR i)
    calc
      _ ≤ (N:ℝ)*(U*(M*m/N)*R i) := mul_le_mul_of_nonneg_left h hn.le
      _ = U*M*m*R i := by field_simp
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hR₂ i) (by positivity)).trans_eq (by ring)
  have he : (∫ y,midPositiveColumn W C U ell S c w y ∂μ)=∑ i∈T,∫ y,F i y ∂μ :=
    integral_finsetSum T (fun i _=>hFI i)
  rw [he,mul_sum]
  calc
    _ ≤ ∑ i∈T,16*U*M*m/ell^2*(D i)^2 := sum_le_sum fun i _=>hterm i
    _ = 16*U*M*m/ell^2*(∑ i∈T,(D i)^2) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>sq_nonneg _)).trans hD) (by positivity)

theorem mid_column_caps {N : ℕ} (G : Phase→Phase→Phase→L[ℝ]ℝ) (W : Phase→Phase→ℝ)
    (C : Phase→Phase→Phase×ℝ) (U ell J B Cg : ℝ) (hU : 0≤U) (hell : 0<ell)
    (hJ : 0≤J) (hB : 0≤B) (hCg : 0≤Cg)
    (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (hG : ∀ x y,‖G x y‖≤Cg*(U/ell)*W x y)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N)
    (hrow : ∀ j∈S,∑ i∈S.erase j,W (w j) (w i)≤J)
    (hpart : ∀ i∈S,‖midPartRow C c w i‖≤B)
    (j : Fin N) (hj : j∈S) (hjc : c j=false) :
    |midLinearColumn G C S c w (w j)|≤Cg*(U/ell)*J*B ∧
    |midPositiveColumn W C U ell S c w (w j)|≤4*(U/ell)*J*B := by
  let T := S.filter (fun i=>c i=true)
  have hsub : T⊆S.erase j := by
    intro i hi
    obtain ⟨hiS,hic⟩ := mem_filter.mp hi
    refine mem_erase.mpr ⟨?_,hiS⟩
    intro he; subst i; simp [hjc] at hic
  have hcol : ∑ i∈T,W (w i) (w j)≤J := by
    simp_rw [hWs _ (w j)]
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=>hW _ _)).trans (hrow j hj)
  constructor
  · unfold midLinearColumn
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i∈T,(Cg*(U/ell)*B)*W (w i) (w j) := sum_le_sum fun i hi=>by
        have hnorm : ‖(midPartRow C c w i).1‖≤B := (le_max_left _ _).trans (hpart i (mem_filter.mp hi).1)
        exact ((G (w i) (w j)).le_opNorm _).trans ((mul_le_mul (hG _ _) hnorm (norm_nonneg _) (by positivity [hW (w i) (w j)])).trans_eq (by ring))
      _ = Cg*(U/ell)*B*(∑ i∈T,W (w i) (w j)) := by rw [mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hcol (by positivity)).trans_eq (by ring)
  · unfold midPositiveColumn
    rw [abs_of_nonneg (sum_nonneg fun i _=>mul_nonneg (mul_nonneg hU (hW _ _)) (by unfold F0; positivity))]
    calc
      _ ≤ ∑ i∈T,(4*(U/ell)*B)*W (w i) (w j) := sum_le_sum fun i hi=>by
        have ht : F0 (4*‖midPartRow C c w i‖/ell)≤4*B/ell := by
          unfold F0
          refine (mul_le_of_le_one_right (by positivity) (min_le_right _ _)).trans ?_
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hpart i (mem_filter.mp hi).1) (by norm_num)) hell.le
        exact (mul_le_mul_of_nonneg_left ht (mul_nonneg hU (hW _ _))).trans_eq (by ring)
      _ = 4*(U/ell)*B*(∑ i∈T,W (w i) (w j)) := by rw [mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hcol (by positivity)).trans_eq (by ring)

end ChaosF.Proofs
