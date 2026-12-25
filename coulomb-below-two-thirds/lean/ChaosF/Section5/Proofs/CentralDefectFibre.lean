module
public import ChaosF.Section5.Proofs.CentralDefectGeometry
public import ChaosF.Section5.Proofs.MidFibreFinite

@[expose] public section
namespace ChaosF.Proofs
open Finset MeasureTheory Set Classical Filter
open scoped ENNReal

/-- A coloured column depends only on the fixed true-colour marks. -/
theorem central_colour_column_congr {N : ℕ} (K : Phase→Phase→Phase→ℝ) (S : Finset (Fin N))
    (c : Fin N→Bool) (w w' : Config N) (h : ∀ i,c i=true→w i=w' i) (y : Phase) :
    centralColourColumn K S c w y=centralColourColumn K S c w' y := by
  unfold centralColourColumn centralColourRow
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro k hk
  rw [h i (mem_filter.mp hi).2,h k (mem_filter.mp hk).2]

set_option maxHeartbeats 750000 in
/-- One fixed-colour, fixed-list conditional signed bound, on the
geometric event. The reference fibre is selected only to bound
the true-colour Gram and square sums; no measurability of the
selection is needed. -/
theorem central_defect_fibre {N : ℕ} (hN : 0<N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (K : Phase→Phase→Phase→ℝ) (d W : Phase→Phase→ℝ) (U C J G Dmax D₂ ell L : ℝ)
    (hC : 0≤C) (hU : 0≤U) (hG : 0≤G) (hell : 0≤ell)
    (hd : ∀ x y,0≤d x y) (hdm : Measurable (Function.uncurry d))
    (hWm : Measurable (Function.uncurry W)) (hW : ∀ x y,0≤W x y ∧ W x y≤C)
    (hWs : ∀ x y,W x y=W y x) (hVm : Measurable (Function.uncurry (visitGram μ N W)))
    (hKm : Measurable (fun p : Phase×Phase×Phase=>K p.1 p.2.1 p.2.2))
    (hK : ∀ x y z,|K x y z|≤U*d x z*W x y)
    (hKc : ∀ x z,∫ y,K x y z ∂μ=0)
    (hcap : ell*(U*Dmax*J)≤1) (S : Finset (Fin N)) (c : Fin N→Bool) :
    (Measure.pi (fun _ : Fin N=>μ)) {w | CentralDefectGeometry μ W d S J G Dmax D₂ w ∧
      L≤|centralColourTotal K S c w|} ≤ 2*ENNReal.ofReal (Real.exp (2*ell^2*(U^2*G*D₂)-ell*L)) := by
  let I := univ.filter (fun i : Fin N=>c i=false)
  let E := {w | CentralDefectGeometry μ W d S J G Dmax D₂ w ∧ L≤|centralColourTotal K S c w|}
  have hE : MeasurableSet E :=
    (central_defect_geom_meas μ W d hWm hdm hVm S J G Dmax D₂).inter
      (measurableSet_le measurable_const (central_colour_total_meas K hKm S c).abs)
  apply mid_fibre_measure μ I E hE
  intro e y
  have hI (i : Fin N) : i∈I↔c i=false := by simp [I]
  have hfresh (x : {i // i∈I}→Phase) (j : {i // i∈I}) : e.symm (x,y) j.1=x j := by simp [e,j.2]
  have hfixed (x x₀ : {i // i∈I}→Phase) (i : Fin N) (hi : c i=true) :
      e.symm (x,y) i=e.symm (x₀,y) i := by
    have hi' : i∉I := by rw [hI]; simp [hi]
    simp [e,hi']
  by_cases hex : ∃ x₀ : {i // i∈I}→Phase,CentralDefectGeometry μ W d S J G Dmax D₂ (e.symm (x₀,y))
  · obtain ⟨x₀,hx₀⟩ := hex
    let w₀ := e.symm (x₀,y)
    let F := centralColourColumn K S c w₀
    let X := fun j : {i // i∈I}=>fun z : Phase=>if j.1∈S then F z else 0
    obtain ⟨hFI,hFI₂,hFcz⟩ := central_colour_column_centring μ K d W U C hC hU hd hW hKm hK hKc S c w₀
    have hX (j : {i // i∈I}) : Integrable (X j) μ ∧ Integrable (fun z=>(X j z)^2) μ ∧ (∫ z,X j z ∂μ)=0 := by
      unfold X
      by_cases hj : j.1∈S
      · simp only [hj,ite_true]; exact ⟨hFI,hFI₂,hFcz⟩
      · simp [hj]
    have hV (x y : Phase) : 0≤visitGram μ N W x y := mul_nonneg (by positivity) (integral_nonneg fun z=>mul_nonneg (hW _ _).1 (hW _ _).1)
    have hvar := central_colour_column_variance hN μ K d W U C G hC hU hd hWm hW hKm hK S c w₀
      (fun i hi=>central_geom_colour_gram hx₀ hV c i hi)
    have hvar' := hvar.trans (mul_le_mul_of_nonneg_left (central_geom_colour_square hx₀ hd c) (mul_nonneg (sq_nonneg U) hG))
    have hV0 : 0≤∫ z,(F z)^2 ∂μ := integral_nonneg fun z=>sq_nonneg _
    have hsumvar : (∑ j : {i // i∈I},∫ z,(X j z)^2 ∂μ)≤U^2*G*D₂ := by
      calc
        _ ≤ ∑ _j : {i // i∈I},∫ z,(F z)^2 ∂μ := sum_le_sum fun j _=>by
          unfold X
          by_cases hj : j.1∈S
          · simp [hj]
          · simpa [hj] using hV0
        _ = (I.card:ℝ)*(∫ z,(F z)^2 ∂μ) := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
        _ ≤ (N:ℝ)*(∫ z,(F z)^2 ∂μ) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (I.card_le_univ.trans_eq (Fintype.card_fin N))) hV0
        _ ≤ _ := hvar'
    have hs (x : {i // i∈I}→Phase) (j : {i // i∈I}) :
        X j (x j)=if j.1∈S then centralColourColumn K S c (e.symm (x,y)) (e.symm (x,y) j.1) else 0 := by
      unfold X F
      rw [hfresh]
      have hh (z : Phase) := central_colour_column_congr K S c (e.symm (x,y)) w₀ (fun i hi=>hfixed x x₀ i hi) z
      rw [hh]
    have hsub : ((fun x=>e.symm (x,y)) ⁻¹' E)⊆{x | (∀ j,|ell*X j (x j)|≤1) ∧ L≤|∑ j,X j (x j)|} := by
      intro x hx
      change CentralDefectGeometry μ W d S J G Dmax D₂ (e.symm (x,y)) ∧
        L≤|centralColourTotal K S c (e.symm (x,y))| at hx
      refine ⟨?_,?_⟩
      · intro j
        rw [hs]
        by_cases hj : j.1∈S
        · rw [if_pos hj,abs_mul,abs_of_nonneg hell]
          exact (mul_le_mul_of_nonneg_left (central_colour_column_cap hx.1 (fun x y=>(hW x y).1) hWs hd U hU K hK c j.1
            (mem_filter.mpr ⟨hj,(hI _).1 j.2⟩)) hell).trans hcap
        · simp [hj]
      · have heq : (∑ j : {i // i∈I},X j (x j))=centralColourTotal K S c (e.symm (x,y)) := by
          simp_rw [hs]
          let f : Fin N→ℝ := fun j=>if j∈S then centralColourColumn K S c (e.symm (x,y)) (e.symm (x,y) j) else 0
          change (∑ j : {i // i∈I},f j.1)=_
          rw [Finset.sum_coe_sort I]
          unfold f
          rw [←sum_filter]
          unfold centralColourTotal
          congr 1
          ext j
          simp [I,and_comm]
        rw [heq]; exact hx.2
    have htail := mid_signed_tail_fintype (fun _ : {i // i∈I}=>μ) X ell L hell hX
    apply (measure_mono hsub).trans (htail.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤(2:ℝ≥0∞))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hsumvar (by positivity)) _
  · have he : ((fun x=>e.symm (x,y)) ⁻¹' E)=∅ := by
      ext x; simp only [Set.mem_preimage,mem_empty_iff_false,iff_false]
      intro hx
      exact hex ⟨x,hx.1⟩
    rw [he,measure_empty]
    exact zero_le

end ChaosF.Proofs
