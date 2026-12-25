module
public import ChaosF.Section4.Proofs.ContactSpeedGrid
public import ChaosF.Section4.Proofs.ContactBalance

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory Classical
set_option backward.isDefEq.respectTransparency false

/-- Weighted speed of any omitted list: slow labels pay by cardinality,
the fast labels by the single global speed-tail test. -/
theorem contact_weighted_omission {N : ℕ} (Z : Config N) (A : Finset (Fin N)) (Cs : ℝ)
    (hFast : ∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z i).2‖),(1+‖(Z i).2‖)≤Cs*likelihoodScale N) :
    ∑ i∈A,(1+‖(Z i).2‖)≤(1+logScale N^2)*(A.card:ℝ)+Cs*likelihoodScale N := by
  let F := Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z i).2‖)
  have he : ∑ i∈A,(1+‖(Z i).2‖)=∑ i∈A\F,(1+‖(Z i).2‖)+∑ i∈A∩F,(1+‖(Z i).2‖) := by
    rw [←Finset.sum_union]
    · congr 1; ext i; simp
    · exact Finset.disjoint_left.mpr (fun i hi hi' => (mem_sdiff.mp hi).2 (mem_inter.mp hi').2)
  rw [he]
  apply add_le_add
  · calc
      _ ≤ ∑ _i∈A\F,(1+logScale N^2) := sum_le_sum fun i hi=>by
        have h : ‖(Z i).2‖<logScale N^2/2 := by simpa [F] using (mem_sdiff.mp hi).2
        nlinarith [sq_nonneg (logScale N)]
      _ = ((A\F).card:ℝ)*(1+logScale N^2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right ((by exact_mod_cast Finset.card_le_card (sdiff_subset : A\F⊆A) : ((A\F).card:ℝ)≤A.card)) (by positivity)).trans_eq (by ring)
  · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _=>by positivity)).trans hFast

theorem contact_omitted_speed_integral {N : ℕ} (Z : ℝ→ Config N) (A : Finset (Fin N))
    (a b h Cs : ℝ) (hab : a≤b) (hbh : b-a≤h) (hh : 0<h)
    (hCont : ∀ i,ContinuousOn (fun u=>(Z u i).2) (Icc a b))
    (hFast : ∀ u∈Icc a b,∑ i∈Finset.univ.filter (fun i=>logScale N^2/2≤‖(Z u i).2‖),(1+‖(Z u i).2‖)≤Cs*likelihoodScale N) :
    ∑ i∈A,(1+‖(Z a i).2‖+‖(Z b i).2‖+h⁻¹*(∫ u in a..b,‖(Z u i).2‖))≤
      3*((1+logScale N^2)*(A.card:ℝ)+Cs*likelihoodScale N) := by
  let P := (1+logScale N^2)*(A.card:ℝ)+Cs*likelihoodScale N
  have hW (u : ℝ) (hu : u∈Icc a b) : ∑ i∈A,(1+‖(Z u i).2‖)≤P := contact_weighted_omission (Z u) A Cs (hFast u hu)
  have hO (u : ℝ) (hu : u∈Icc a b) : ∑ i∈A,‖(Z u i).2‖≤P := by
    refine (show (∑ i∈A,‖(Z u i).2‖)≤∑ i∈A,(1+‖(Z u i).2‖) from sum_le_sum fun i hi=>le_add_of_nonneg_left (by norm_num)).trans (hW u hu)
  have hP : 0≤P := (sum_nonneg fun i _=>norm_nonneg (Z a i).2).trans (hO a ⟨le_rfl,hab⟩)
  have hi (i : Fin N) : IntervalIntegrable (fun u=>‖(Z u i).2‖) volume a b := by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact (hCont i).norm
  have hsumInt : IntervalIntegrable (fun u=>∑ i∈A,‖(Z u i).2‖) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hab]; exact continuousOn_finsetSum _ fun i _=>(hCont i).norm
  have hInt : (∫ u in a..b,∑ i∈A,‖(Z u i).2‖)≤h*P := by
    calc
      _ ≤ ∫ _u in a..b,P := intervalIntegral.integral_mono_on hab hsumInt intervalIntegrable_const hO
      _ ≤ _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; exact mul_le_mul_of_nonneg_right hbh hP
  have hWint : h⁻¹*(∑ i∈A,∫ u in a..b,‖(Z u i).2‖)≤P := by
    rw [←intervalIntegral.integral_finsetSum (fun i _=>hi i)]
    exact (mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hh.le)).trans_eq (by field_simp)
  calc
    _ = (∑ i∈A,(1+‖(Z a i).2‖))+(∑ i∈A,‖(Z b i).2‖)+h⁻¹*(∑ i∈A,∫ u in a..b,‖(Z u i).2‖) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ P+P+P := add_le_add (add_le_add (hW a ⟨le_rfl,hab⟩) (hO b ⟨hab,le_rfl⟩)) hWint
    _ = _ := by unfold P; ring
end ChaosF.Proofs
