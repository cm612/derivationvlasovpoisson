module
public import ChaosF.Section7.Proofs.CurShiftTripleIndex

@[expose] public section
namespace ChaosF.Proofs
open Set Classical

/-- Local graph degrees bound the number of two-leaf triples at any
of their three vertices. The third vertex need not be a retained receiver. -/
theorem cur_star_count_incidence {V : Type*} [Fintype V]
    (P Q : V→V→Prop) (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (hpRow : ∀ i,((Finset.univ.filter (P i)).card:ℝ)≤D)
    (hpCol : ∀ j,((Finset.univ.filter (fun i=>P i j)).card:ℝ)≤D)
    (hqRow : ∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤E)
    (hqCol : ∀ k,((Finset.univ.filter (fun i=>Q i k)).card:ℝ)≤E)
    (S : Finset (Fin 3→V)) (hS : ∀ t∈S,P (t 0) (t 1) ∧ Q (t 0) (t 2)) :
    ∀ l,((S.filter fun t=>∃ k,t k=l).card:ℝ)≤3*D*E := by
  classical
  let A : V→V→ℝ := fun i j=>if P i j then 1 else 0
  let B : V→V→ℝ := fun i k=>if Q i k then 1 else 0
  have hA (i j : V) : 0≤A i j := by unfold A; split_ifs <;> norm_num
  have hB (i k : V) : 0≤B i k := by unfold B; split_ifs <;> norm_num
  have hcnt (R : V→Prop) : (∑ i : V,if R i then (1:ℝ) else 0)=((Finset.univ.filter R).card:ℝ) := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hAr (i : V) : ∑ j,A i j≤D := by unfold A; rw [hcnt]; exact hpRow i
  have hAc (j : V) : ∑ i,A i j≤D := by unfold A; rw [hcnt]; exact hpCol j
  have hBr (i : V) : ∑ k,B i k≤E := by unfold B; rw [hcnt]; exact hqRow i
  have hBc (k : V) : ∑ i,B i k≤E := by unfold B; rw [hcnt]; exact hqCol k
  intro l
  let U := S.filter fun t=>∃ k,t k=l
  have hsub : U⊆Finset.univ.filter (fun t : Fin 3→V=>l∈Finset.univ.image t) := by
    intro t ht
    obtain ⟨_,k,hk⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩⟩
  calc
    _ = ∑ t∈U,A (t 0) (t 1)*B (t 0) (t 2) := by
      have H : ∀ t∈U,A (t 0) (t 1)*B (t 0) (t 2)=1 := by
        intro t ht
        obtain ⟨hp,hq⟩ := hS t (Finset.mem_filter.mp ht).1
        simp [A,B,hp,hq]
      rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ t∈Finset.univ.filter (fun t : Fin 3→V=>l∈Finset.univ.image t),A (t 0) (t 1)*B (t 0) (t 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _=>mul_nonneg (hA _ _) (hB _ _))
    _ ≤ _ := cur_star_tuple_incidence A B hA hB D E hD hE hAr hAc hBr hBc l

end ChaosF.Proofs
