module
public import ChaosF.Section5.Proofs.CentralDefectColumn

@[expose] public section
namespace ChaosF.Proofs
open Finset MeasureTheory Set Classical

/-- The row conditions needed by the two separate-colour estimates.
Only rows of the prescribed list are constrained; source labels
are not restricted to the list. -/
structure CentralDefectGeometry {N : ℕ} (μ : Measure Phase) (W d : Phase→Phase→ℝ)
    (S : Finset (Fin N)) (J G Dmax D₂ : ℝ) (w : Config N) : Prop where
  row : ∀ j∈S, ∑ i∈S.erase j,W (w j) (w i)≤J
  gram : ∀ i∈S,∑ j∈S,visitGram μ N W (w i) (w j)≤G
  max : ∀ i∈S,∑ k∈univ.erase i,d (w i) (w k)≤Dmax
  square : ∑ i∈S,(∑ k∈univ.erase i,d (w i) (w k))^2≤D₂

theorem central_defect_geom_meas {N : ℕ} (μ : Measure Phase) (W d : Phase→Phase→ℝ)
    (hW : Measurable (Function.uncurry W)) (hd : Measurable (Function.uncurry d))
    (hV : Measurable (Function.uncurry (visitGram μ N W)))
    (S : Finset (Fin N)) (J G Dmax D₂ : ℝ) :
    MeasurableSet {w | CentralDefectGeometry μ W d S J G Dmax D₂ w} := by
  have hm (f : Phase→Phase→ℝ) (hf : Measurable (Function.uncurry f)) (i j : Fin N) :
      Measurable (fun w : Config N=>f (w i) (w j)) := by
    have hh : Measurable (fun w : Config N=>(w i,w j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hf.comp hh
  have hrow (i : Fin N) : Measurable (fun w : Config N=>∑ j∈S.erase i,W (w i) (w j)) :=
    Finset.measurable_sum _ fun j _=>hm W hW i j
  have hgram (i : Fin N) : Measurable (fun w : Config N=>∑ j∈S,visitGram μ N W (w i) (w j)) :=
    Finset.measurable_sum _ fun j _=>hm _ hV i j
  have hD (i : Fin N) : Measurable (fun w : Config N=>∑ k∈univ.erase i,d (w i) (w k)) :=
    Finset.measurable_sum _ fun k _=>hm d hd i k
  have hD2 : Measurable (fun w : Config N=>∑ i∈S,(∑ k∈univ.erase i,d (w i) (w k))^2) :=
    Finset.measurable_sum _ fun i _=>(hD i).pow_const 2
  have h₁ : MeasurableSet {w : Config N | ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J} := by
    rw [show {w : Config N | ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J}=
      ⋂ i∈S,{w : Config N | ∑ j∈S.erase i,W (w i) (w j)≤J} by ext w; simp]
    exact MeasurableSet.iInter fun i=>
      MeasurableSet.iInter fun hi=>measurableSet_le (hrow i) measurable_const
  have h₂ : MeasurableSet {w : Config N | ∀ i∈S,∑ j∈S,visitGram μ N W (w i) (w j)≤G} := by
    rw [show {w : Config N | ∀ i∈S,∑ j∈S,visitGram μ N W (w i) (w j)≤G}=
      ⋂ i∈S,{w : Config N | ∑ j∈S,visitGram μ N W (w i) (w j)≤G} by ext w; simp]
    exact MeasurableSet.iInter fun i=>
      MeasurableSet.iInter fun hi=>measurableSet_le (hgram i) measurable_const
  have h₃ : MeasurableSet {w : Config N | ∀ i∈S,∑ k∈univ.erase i,d (w i) (w k)≤Dmax} := by
    rw [show {w : Config N | ∀ i∈S,∑ k∈univ.erase i,d (w i) (w k)≤Dmax}=
      ⋂ i∈S,{w : Config N | ∑ k∈univ.erase i,d (w i) (w k)≤Dmax} by ext w; simp]
    exact MeasurableSet.iInter fun i=>
      MeasurableSet.iInter fun hi=>measurableSet_le (hD i) measurable_const
  have h₄ : MeasurableSet {w : Config N | ∑ i∈S,(∑ k∈univ.erase i,d (w i) (w k))^2≤D₂} := measurableSet_le hD2 measurable_const
  have he : {w | CentralDefectGeometry μ W d S J G Dmax D₂ w} =
      {w : Config N | ∀ i∈S,∑ j∈S.erase i,W (w i) (w j)≤J} ∩
      {w : Config N | ∀ i∈S,∑ j∈S,visitGram μ N W (w i) (w j)≤G} ∩
      {w : Config N | ∀ i∈S,∑ k∈univ.erase i,d (w i) (w k)≤Dmax} ∩
      {w : Config N | ∑ i∈S,(∑ k∈univ.erase i,d (w i) (w k))^2≤D₂} := by
    ext w
    change CentralDefectGeometry μ W d S J G Dmax D₂ w↔_
    simp only [Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h=>⟨⟨⟨h.row,h.gram⟩,h.max⟩,h.square⟩,fun h=>⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [he]; exact ((h₁.inter h₂).inter h₃).inter h₄

theorem central_geom_colour_gram {N : ℕ} {μ : Measure Phase} {W d : Phase→Phase→ℝ}
    {S : Finset (Fin N)} {J G Dmax D₂ : ℝ} {w : Config N}
    (h : CentralDefectGeometry μ W d S J G Dmax D₂ w) (hV : ∀ x y,0≤visitGram μ N W x y)
    (c : Fin N→Bool) (i : Fin N) (hi : i∈S.filter (fun i=>c i=true)) :
    ∑ j∈S.filter (fun j=>c j=true),visitGram μ N W (w i) (w j)≤G :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _=>hV _ _).trans (h.gram i (mem_filter.mp hi).1)

theorem central_geom_colour_square {N : ℕ} {μ : Measure Phase} {W d : Phase→Phase→ℝ}
    {S : Finset (Fin N)} {J G Dmax D₂ : ℝ} {w : Config N}
    (h : CentralDefectGeometry μ W d S J G Dmax D₂ w) (hd : ∀ x y,0≤d x y)
    (c : Fin N→Bool) :
    ∑ i∈S.filter (fun i=>c i=true),(centralColourRowD d c w i)^2≤D₂ :=
  (sum_le_sum (fun i _=>pow_le_pow_left₀ (central_colour_rowD_nonneg d hd c w i) (central_colour_rowD_le d hd c w i) 2)).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _=>sq_nonneg _).trans h.square)

theorem central_colour_column_cap {N : ℕ} {μ : Measure Phase} {W d : Phase→Phase→ℝ}
    {S : Finset (Fin N)} {J G Dmax D₂ : ℝ} {w : Config N} (h : CentralDefectGeometry μ W d S J G Dmax D₂ w)
    (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x) (hd : ∀ x y,0≤d x y)
    (U : ℝ) (hU : 0≤U) (K' : Phase→Phase→Phase→ℝ) (hK : ∀ x y z,|K' x y z|≤U*d x z*W x y)
    (c : Fin N→Bool) (j : Fin N) (hj : j∈S.filter (fun j=>c j=false)) :
    |centralColourColumn K' S c w (w j)|≤U*Dmax*J := by
  have hjs := (mem_filter.mp hj).1
  have hjc := (mem_filter.mp hj).2
  have hS : S.filter (fun i=>c i=true)⊆S.erase j := by
    intro i hi
    have hic := (mem_filter.mp hi).2
    exact mem_erase.mpr ⟨by intro he; subst i; simp [hjc] at hic,(mem_filter.mp hi).1⟩
  have hDmax : 0≤Dmax := (sum_nonneg fun k _=>hd _ _).trans (h.max j hjs)
  unfold centralColourColumn
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i∈S.filter (fun i=>c i=true),U*Dmax*W (w j) (w i) := by
      apply sum_le_sum
      intro i hi
      have hm := (central_colour_rowD_le d hd c w i).trans (h.max i (mem_filter.mp hi).1)
      have hb := central_colour_row_bound K' d W U hU hK c w i (w j)
      rw [hWs (w i) (w j)] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hU) (hW _ _))
    _ = U*Dmax*(∑ i∈S.filter (fun i=>c i=true),W (w j) (w i)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hS fun i _ _=>hW _ _).trans (h.row j hjs)) (mul_nonneg hU hDmax)

end ChaosF.Proofs
