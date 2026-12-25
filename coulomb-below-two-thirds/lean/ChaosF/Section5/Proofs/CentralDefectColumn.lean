module
public import ChaosF.Section5.Proofs.CentralGramVariance

@[expose] public section
namespace ChaosF.Proofs
open Finset MeasureTheory Set Classical Filter

noncomputable def centralColourRowD {N : ℕ} (d : Phase→Phase→ℝ) (c : Fin N→Bool) (w : Config N) (i : Fin N) : ℝ :=
  ∑ k∈(univ.erase i).filter (fun k=>c k=true),d (w i) (w k)

noncomputable def centralColourRow {N : ℕ} (K : Phase→Phase→Phase→ℝ) (c : Fin N→Bool) (w : Config N) (i : Fin N) (y : Phase) : ℝ :=
  ∑ k∈(univ.erase i).filter (fun k=>c k=true),K (w i) y (w k)

noncomputable def centralColourColumn {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) (y : Phase) : ℝ :=
  ∑ i∈S.filter (fun i=>c i=true),centralColourRow K c w i y

noncomputable def centralColourTotal {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) : ℝ :=
  ∑ j∈S.filter (fun j=>c j=false),centralColourColumn K S c w (w j)

theorem central_colour_row_bound {N : ℕ} (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ)
    (U : ℝ) (hU : 0≤U) (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (c : Fin N→Bool) (w : Config N) (i : Fin N) (y : Phase) :
    |centralColourRow K c w i y|≤U*centralColourRowD d c w i*W (w i) y := by
  unfold centralColourRow centralColourRowD
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum fun k _=>hK _ _ _).trans_eq ?_
  simp_rw [mul_sum, sum_mul]

theorem central_colour_rowD_nonneg {N : ℕ} (d : Phase→Phase→ℝ) (hd : ∀ x y,0≤d x y)
    (c : Fin N→Bool) (w : Config N) (i : Fin N) :
    0≤centralColourRowD d c w i := sum_nonneg fun k _=>hd _ _

theorem central_colour_rowD_le {N : ℕ} (d : Phase→Phase→ℝ) (hd : ∀ x y,0≤d x y)
    (c : Fin N→Bool) (w : Config N) (i : Fin N) :
    centralColourRowD d c w i≤∑ k∈univ.erase i,d (w i) (w k) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _=>hd _ _

theorem central_colour_row_meas {N : ℕ} (K : Phase→Phase→Phase→ℝ)
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (c : Fin N→Bool) (w : Config N) (i : Fin N) : Measurable (centralColourRow K c w i) := by
  have hm (k : Fin N) : Measurable (fun y=>K (w i) y (w k)) :=
    hKm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  exact Finset.measurable_sum _ fun k _=>hm k

theorem central_colour_column_meas {N : ℕ} (K : Phase→Phase→Phase→ℝ)
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) : Measurable (centralColourColumn K S c w) :=
  Finset.measurable_sum _ fun i _=>central_colour_row_meas K hKm c w i

theorem central_colour_total_meas {N : ℕ} (K : Phase→Phase→Phase→ℝ)
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (S : Finset (Fin N)) (c : Fin N→Bool) : Measurable (centralColourTotal K S c) := by
  have hm (i j k : Fin N) : Measurable (fun w : Config N=>K (w i) (w j) (w k)) := by
    have hh : Measurable (fun w : Config N=>(w i,w j,w k)) := (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
    exact hKm.comp hh
  exact Finset.measurable_sum _ fun j _=>Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun k _=>hm i j k

theorem central_colour_column_centring {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ) (U C : ℝ)
    (hC : 0≤C) (hU : 0≤U) (hd : ∀ x y,0≤d x y)
    (hW : ∀ x y,0≤W x y ∧ W x y≤C)
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (hKc : ∀ x z,∫ y,K x y z ∂μ=0)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N) :
    Integrable (centralColourColumn K S c w) μ ∧
    Integrable (fun y=>(centralColourColumn K S c w y)^2) μ ∧
    (∫ y,centralColourColumn K S c w y ∂μ)=0 := by
  have hKi (i k : Fin N) : Integrable (fun y=>K (w i) y (w k)) μ := by
    have hm : Measurable (fun y=>K (w i) y (w k)) := hKm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    apply (integrable_const (U*d (w i) (w k)*C)).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall fun y=>(hK _ _ _).trans (mul_le_mul_of_nonneg_left (hW _ _).2 (mul_nonneg hU (hd _ _)))
  have hRi (i : Fin N) : Integrable (centralColourRow K c w i) μ :=
    integrable_finsetSum _ fun k _=>hKi i k
  have hRi0 (i : Fin N) : ∫ y,centralColourRow K c w i y ∂μ=0 := by
    unfold centralColourRow
    rw [integral_finsetSum _ (fun k _=>hKi i k)]
    simp_rw [hKc,sum_const_zero]
  have hc : ∀ y,|centralColourColumn K S c w y|≤∑ i∈S.filter (fun i=>c i=true),U*centralColourRowD d c w i*C := by
    intro y
    unfold centralColourColumn
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun i _=>(central_colour_row_bound K d W U hU hK c w i y).trans
      (mul_le_mul_of_nonneg_left (hW _ _).2 (mul_nonneg hU (central_colour_rowD_nonneg d hd c w i)))
  refine ⟨integrable_finsetSum _ (fun i _=>hRi i),?_,?_⟩
  · let B := ∑ i∈S.filter (fun i=>c i=true),U*centralColourRowD d c w i*C
    have hB : 0≤B := (abs_nonneg _).trans (hc 0)
    apply (integrable_const (B^2)).mono' ((central_colour_column_meas K hKm S c w).pow_const 2).aestronglyMeasurable
    filter_upwards [] with y
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hc y) 2
  · unfold centralColourColumn
    rw [integral_finsetSum _ (fun i _=>hRi i)]
    simp_rw [hRi0,sum_const_zero]

theorem central_colour_column_variance {N : ℕ} (hN : 0<N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ) (U C B : ℝ)
    (hC : 0≤C) (hU : 0≤U) (hd : ∀ x y,0≤d x y)
    (hWm : Measurable (Function.uncurry W)) (hW : ∀ x y,0≤W x y ∧ W x y≤C)
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (S : Finset (Fin N)) (c : Fin N→Bool) (w : Config N)
    (hΓ : ∀ i∈S.filter (fun i=>c i=true),∑ j∈S.filter (fun j=>c j=true),visitGram μ N W (w i) (w j)≤B) :
    (N:ℝ)*(∫ y,(centralColourColumn K S c w y)^2 ∂μ)≤
      U^2*B*∑ i∈S.filter (fun i=>c i=true),(centralColourRowD d c w i)^2 :=
  central_gram_variance μ hN _ w W C U B hC hU hWm hW _ (central_colour_rowD_nonneg d hd c w)
    _ (central_colour_row_meas K hKm c w) (central_colour_row_bound K d W U hU hK c w) hΓ

end ChaosF.Proofs
