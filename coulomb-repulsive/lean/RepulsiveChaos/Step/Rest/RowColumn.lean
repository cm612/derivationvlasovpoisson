module
public import RepulsiveChaos.Step.Rest.RowL2
public import RepulsiveChaos.Step.Rest.ScaledError
public import RepulsiveChaos.Step.Rest.ExteriorSecant

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Weighted row/column algebra; the weights at omitted sources are kept
in the column sum, rather than discarded. -/
theorem row_column_weighted {ι : Type*} (S U : Finset ι) (d : ι → ℝ) (W : ι → ι → ℝ)
    (B : ℝ) (hd : ∀ i,0 ≤ d i)
    (hrow : ∀ i ∈ S, (∑ j ∈ U,W i j) ≤ B)
    (hcol : ∀ j ∈ U, (∑ i ∈ S,W i j) ≤ B) :
    (∑ i ∈ S,∑ j ∈ U,(d i+d j)*W i j) ≤ B*((∑ i ∈ S,d i)+(∑ j ∈ U,d j)) := by
  have he (i : ι) : (∑ j ∈ U,(d i+d j)*W i j) =
      d i*(∑ j ∈ U,W i j)+(∑ j ∈ U,d j*W i j) := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=S) (t:=U)]
  have hcol' (j : ι) : (∑ i ∈ S,d j*W i j)=d j*(∑ i ∈ S,W i j) := by rw [Finset.mul_sum]
  simp_rw [hcol']
  refine (add_le_add (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hd i))
    (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hcol j hj) (hd j))).trans_eq ?_
  rw [mul_add,Finset.mul_sum,Finset.mul_sum]
  simp_rw [mul_comm B]

/-- Diagonal-free clamped inverse-cube matrix. -/
noncomputable def invCubeEntry {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (v : ℝ) (i j : Fin N) : ℝ :=
  if i=j then 0 else charge N/(max (stepSide s.tuning N) (pairDist (Y v) i j))^3

theorem invCubeEntry_nonneg {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (v : ℝ) (i j : Fin N) :
    0 ≤ invCubeEntry s Y v i j := by
  unfold invCubeEntry
  split_ifs
  · exact le_rfl
  · apply div_nonneg (by unfold charge; positivity)
    exact pow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _

theorem invCubeEntry_continuousOn {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (hside : 0 < stepSide s.tuning N)
    (hY : ContinuousOn Y (Icc s.a s.b)) (i j : Fin N) :
    ContinuousOn (fun v => invCubeEntry s Y v i j) (Icc s.a s.b) := by
  by_cases h : i=j
  · simp [invCubeEntry,h,continuousOn_const]
  · simp only [invCubeEntry,h,if_false]
    have hp (k : Fin N) := continuous_fst.comp_continuousOn ((continuousOn_pi.mp hY) k)
    have hc : ContinuousOn (fun v => max (stepSide s.tuning N) (pairDist (Y v) i j)) (Icc s.a s.b) :=
      (continuousOn_const : ContinuousOn (fun _ : ℝ => stepSide s.tuning N) (Icc s.a s.b)).sup'
        ((hp i).sub (hp j)).norm
    exact continuousOn_const.div (hc.pow 3) (fun v _ => pow_ne_zero _ (hside.trans_le (le_max_left _ _)).ne')

theorem invCubeEntry_row {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (v : ℝ) (i : Fin N) :
    (∑ j,invCubeEntry s Y v i j) = inverseCubeRow s Y v i := by
  unfold inverseCubeRow invCubeEntry
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem invCubeEntry_column {N : ℕ} (s : PhysicalStep N) (Y : ℝ → Config N) (v : ℝ) (S : Finset (Fin N)) (j : Fin N) :
    (∑ i ∈ S,invCubeEntry s Y v i j) =
      ∑ i ∈ S.filter (fun i => i ≠ j),charge N/(max (stepSide s.tuning N) (pairDist (Y v) i j))^3 := by
  unfold invCubeEntry
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i=j <;> simp [h]

/-- Individual displacement from the attained scaled-error maximum. -/
theorem label_displacement_le {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (i : Fin N) (v : ℝ) (hv : v ∈ Icc s.a s.b) :
    ‖labelPosError s back i v‖ ≤ spacingD N*maxStepError s back i := by
  have hp : (0:ℝ)<N := by have := hs.1; exact_mod_cast (show 0<N by omega)
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  have h := (norm_fst_le (scaledError s back v i)).trans ((scaled_error_extrema T pad C c s hs back i).2 ⟨v,hv,rfl⟩)
  change ‖(spacingD N)⁻¹ • labelPosError s back i v‖ ≤ maxStepError s back i at h
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hD.le),← div_eq_inv_mul] at h
  exact ((div_le_iff₀ hD).mp h).trans_eq (by ring)

theorem maxStepError_nonneg {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) (hs : s.Valid T pad C c)
    (back : Bool) (i : Fin N) : 0 ≤ maxStepError s back i := by
  obtain ⟨t,ht,heq⟩ := (scaled_error_extrema T pad C c s hs back i).1
  rw [← heq]
  exact norm_nonneg _

end RepulsiveChaos.StepRest
