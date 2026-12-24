module
public import RepulsiveChaos.Step.Rest.InverseCubeProduct
public import RepulsiveChaos.Step.Rest.ColumnPacking

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- The part of small-step geometry that precedes inverse-cube row tests.
These are literally the first five clauses of SmallStepGeometry. -/
def SmallStepPreGeometry {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N)) (C : ℝ) (K : ℕ) : Prop :=
  WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S ∧
  Disjoint S (largeLabels s.tuning (physical s) s.a s.b) ∧
  (∀ i ∈ S, (componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ) ≤ C*logScale N) ∧
  (∀ i ∈ S, ∀ t ∈ Icc s.a s.b, ‖(physical s t i).2‖ ≤ C*logScale N) ∧
  (∀ back : Bool, ∀ i ∈ S, ∀ t ∈ Icc s.a s.b,
    ‖(physical s t i).1-(refStep s back t i).1‖ ≤ C*logScale N^K*spacingD N*scatterS s.δ N)

/-- The source omission list need not be fixed in time. The pointwise estimate
holds for every subset of packed centres, and is therefore suitable for
selecting centres whose INTEGRATED row exceeds the threshold. -/
theorem packed_inverseCube_rows {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (t : ℝ)
    (M : Finset (Fin N)) (C Kc : ℝ) (K : ℕ) (hC : 0≤C) (hKc : 0≤Kc)
    (hd : 0<stepSide s.tuning N)
    (hgood : InverseCubeGood s.δ (stepSide s.tuning N) C K (Y t))
    (hcol : ∀ j : Fin N, (∑ i∈M.filter (fun i => i≠j),charge N/
        (max (stepSide s.tuning N) (pairDist (Y t) i j))^3)≤Kc) :
    (∑ i∈M,inverseCubeRow s Y t i) ≤
      (M.card:ℝ)*(charge N/(stepSide s.tuning N)^3)*(C*logScale N^K) +
      (C*likelihoodScale s.δ N*logScale N^K)*Kc := by
  obtain ⟨R,hR,hRow⟩ := hgood
  let d := stepSide s.tuning N
  let w : Fin N → Fin N → ℝ := fun i j => if i=j then 0 else
    charge N/(max d (pairDist (Y t) i j))^3
  have hw (i j : Fin N) : 0≤w i j := by
    unfold w; split_ifs
    · exact le_rfl
    · unfold charge; positivity
  have hw' (i : Fin N) : inverseCubeRow s Y t i = ∑ j,w i j := by
    unfold inverseCubeRow
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i=j <;> simp [w,d,h,Ne.symm]
  have hgoodRow (i : Fin N) : (∑ j∈Finset.univ.filter (fun j => j∉R),w i j)≤
      (charge N/d^3)*(C*logScale N^K) := by
    have he : (∑ j∈Finset.univ.filter (fun j => j∉R),w i j) =
        (charge N/d^3)*∑ j∈Finset.univ.filter (fun j => j≠i ∧ j∉R),inverseCubeKernel d (Y t i) (Y t j) := by
      rw [Finset.mul_sum]
      rw [Finset.sum_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j∈R
      · simp [hj]
      · by_cases h : j=i
        · simp [hj,h,w]
        · simp [hj,h,Ne.symm,w,inverseCubeKernel,pairDist]
          have hgap : 0<max d ‖(Y t i).1-(Y t j).1‖ := hd.trans_le (le_max_left _ _)
          field_simp [hd.ne',hgap.ne']
          change charge N = charge N*d/d
          exact (mul_div_cancel_right₀ _ hd.ne').symm
    rw [he]
    exact mul_le_mul_of_nonneg_left (hRow i) (by unfold charge;positivity)
  have hcol' (j : Fin N) : (∑ i∈M,w i j)≤Kc := by
    refine Eq.trans_le ?_ (hcol j)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i=j <;> simp [h,w,d]
  have hsplit (i : Fin N) : (∑ j,w i j)=
      (∑ j∈Finset.univ.filter (fun j => j∉R),w i j)+∑ j∈R,w i j := by
    have he := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun j => j∈R) (f:=w i)
    rw [show (Finset.univ.filter (fun j => j∈R))=R by ext j; simp] at he
    linarith
  simp_rw [hw',hsplit,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=M) (t:=R)]
  calc
    _ ≤ (∑ i∈M,(charge N/d^3)*(C*logScale N^K)) + ∑ j∈R,Kc :=
      add_le_add (Finset.sum_le_sum fun i _ => hgoodRow i) (Finset.sum_le_sum fun j _ => hcol' j)
    _ = (M.card:ℝ)*(charge N/d^3)*(C*logScale N^K)+(R.card:ℝ)*Kc := by simp [nsmul_eq_mul];ring
    _ ≤ _ := by gcongr

end RepulsiveChaos.StepRest
