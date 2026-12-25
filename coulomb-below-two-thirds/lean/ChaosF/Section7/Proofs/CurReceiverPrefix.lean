module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

/-- The far centred prefix, full absolute near remainder, and one
omitted partner control the actual frozen prefix. -/
theorem cur_receiver_prefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b h q A B C : ℝ) (hab : a≤b) (hh : 0≤h) (hlen : b-a≤h)
    (hq : 0≤q) (hC : 0≤C) (i j : ι)
    (K K₀ : ι→ℝ→E) (F : ℝ→E)
    (hK : ∀ k,ContinuousOn (K k) (Icc a b))
    (hK₀ : ∀ k,ContinuousOn (K₀ k) (Icc a b))
    (hF : ContinuousOn F (Icc a b))
    (hfar : ∀ t∈Icc a b,‖∫ u in a..t,q • ∑ k∈univ.erase i,K₀ k u-F u‖≤A)
    (hnear : (∑ k∈univ.erase i,∫ u in Icc a b,‖K k u-K₀ k u‖)≤B)
    (hpartner : ∀ u∈Icc a b,‖K j u‖≤C) :
    ∀ t∈Icc a b,‖∫ u in a..t,q • ∑ k∈(univ.erase i).erase j,K k u-F u‖≤A+q*B+q*h*C := by
  intro t ht
  let S := univ.erase i
  let I := Icc a t
  have hsub : I⊆Icc a b := Icc_subset_Icc le_rfl ht.2
  have hI (f : ℝ→E) (hf : ContinuousOn f (Icc a b)) : IntegrableOn f I :=
    (hf.mono hsub).integrableOn_Icc
  let P := fun u=>q • ∑ k∈S,K₀ k u-F u
  let D := fun u=>q • ∑ k∈S,(K k u-K₀ k u)
  let J := fun u=>if j∈S then q • K j u else 0
  have hp : ContinuousOn P (Icc a b) := (continuousOn_const.smul (continuousOn_finsetSum _ fun k _=>hK₀ k)).sub hF
  have hd : ContinuousOn D (Icc a b) := continuousOn_const.smul (continuousOn_finsetSum _ fun k _=>(hK k).sub (hK₀ k))
  have hj : ContinuousOn J (Icc a b) := by
    by_cases h : j∈S
    · have hc : ContinuousOn (fun u=>q • K j u) (Icc a b) := continuousOn_const.smul (hK j)
      simpa [J,h] using hc
    · simpa [J,h] using (continuousOn_const : ContinuousOn (fun _ : ℝ=>(0:E)) (Icc a b))
  have he (u : ℝ) : q • ∑ k∈S.erase j,K k u-F u=P u+D u-J u := by
    unfold P D J
    rw [sum_sub_distrib,smul_sub]
    by_cases hj : j∈S
    · rw [ite_eq_left hj, show (∑ k∈S,K k u)=(∑ k∈S.erase j,K k u)+K j u from (sum_erase_add S _ hj).symm,smul_add]
      abel
    · rw [ite_eq_right hj,erase_eq_of_notMem hj]
      abel
  have hfar' : ‖∫ u in I,P u‖≤A := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht.1]
    exact hfar t ht
  have hnear' : ‖∫ u in I,D u‖≤q*B := by
    have H (k : ι) : IntegrableOn (fun u=>‖K k u-K₀ k u‖) (Icc a b) :=
      ((hK k).sub (hK₀ k)).norm.integrableOn_Icc
    have H' (k : ι) : IntegrableOn (fun u=>‖K k u-K₀ k u‖) I := (H k).mono_set hsub
    have hmaj : IntegrableOn (fun u=>q*∑ k∈S,‖K k u-K₀ k u‖) I :=
      (integrable_finsetSum _ fun k _=>H' k).const_mul q
    refine (norm_integral_le_of_norm_le hmaj (ae_of_all _ fun u=>?_)).trans ?_
    · unfold D
      rw [norm_smul,Real.norm_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq
    · rw [integral_const_mul,integral_finsetSum _ fun k _=>H' k]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum fun k _=>setIntegral_mono_set (H k)
        (ae_of_all _ fun u=>norm_nonneg _) (ae_of_all _ hsub)).trans hnear) hq
  have hj' : ‖∫ u in I,J u‖≤q*h*C := by
    have hdom : ∀ᵐ u ∂volume.restrict I,‖J u‖≤q*C := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      unfold J
      split
      · rw [norm_smul,Real.norm_of_nonneg hq]
        exact mul_le_mul_of_nonneg_left (hpartner u (hsub hu)) hq
      · simpa using mul_nonneg hq hC
    refine (norm_integral_le_of_norm_le (integrable_const (q*C)) hdom).trans ?_
    rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1),smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (show t-a≤h by linarith [ht.2]) (mul_nonneg hq hC)).trans_eq (by ring)
  rw [intervalIntegral.integral_of_le ht.1,←integral_Icc_eq_integral_Ioc]
  change ‖∫ u in I,q • ∑ k∈S.erase j,K k u-F u‖≤_
  simp_rw [he]
  have hPD : IntegrableOn (fun u=>P u+D u) I := (hI P hp).add (hI D hd)
  have hEq : (∫ u in I,P u+D u-J u)=(∫ u in I,P u)+(∫ u in I,D u)-(∫ u in I,J u) := by
    calc
      _ = (∫ u in I,P u+D u)-(∫ u in I,J u) := by exact integral_sub hPD (hI J hj)
      _ = _ := by congr 1; exact integral_add (hI P hp) (hI D hd)
  rw [hEq]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hfar' hnear')) hj')

end ChaosF.Proofs
