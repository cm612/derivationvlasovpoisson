module

public import RieszChaos.ProofsB.Cut.ForestSection

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)

theorem cut_forest_resample (μ : Measure Phase) [IsProbabilityMeasure μ] :
    Measure.map (fun p : Config N × (ι → Phase) => cut_forest_replace T p.1 p.2)
      ((productMeasure μ N).prod (Measure.pi fun _ : ι => μ)) = productMeasure μ N := by
  classical
  unfold productMeasure
  symm
  apply Measure.pi_eq
  intro s hs
  let J := Finset.univ.image T.child
  let t := fun k => if k ∈ J then (univ : Set Phase) else s k
  let u := fun a => s (T.child a)
  have hmem (k) : k ∈ J ↔ 0 < T.depth k := by
    simp only [J,Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨by rintro ⟨a,rfl⟩; exact T.active a,T.cover k⟩
  have he :
      (fun p : Config N × (ι → Phase) => cut_forest_replace T p.1 p.2) ⁻¹' univ.pi s =
        (univ.pi t) ×ˢ (univ.pi u) := by
    ext ⟨Z,p⟩
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      constructor
      · intro k
        by_cases hk : k ∈ J
        · simp [t,hk]
        have hz : T.depth k = 0 := Nat.eq_zero_of_not_pos (mt (hmem k).mpr hk)
        simpa only [t,ite_eq_right hk,cut_forest_replace_root T Z p k hz] using h k
      · intro a
        simpa only [u,cut_forest_replace_child] using h (T.child a)
    · rintro ⟨ht,hu⟩ k
      rcases Nat.eq_zero_or_pos (T.depth k) with hk|hk
      · have hj : k ∉ J := by simp [hmem,hk]
        simpa only [t,ite_eq_right hj,cut_forest_replace_root T Z p k hk] using ht k
      obtain ⟨a,rfl⟩ := T.cover k hk
      rw [cut_forest_replace_child]
      exact hu a
  rw [Measure.map_apply (cut_forest_replace_meas T) (MeasurableSet.univ_pi hs),
    he, Measure.prod_prod,Measure.pi_pi,Measure.pi_pi]
  have hp : (∏ k, μ (t k)) = ∏ k ∈ Finset.univ \ J, μ (s k) := by
    rw [← Finset.prod_sdiff (f := fun k => μ (t k)) (Finset.subset_univ J)]
    have h1 : (∏ k ∈ J, μ (t k)) = 1 := Finset.prod_eq_one fun k hk => by simp [t,hk]
    rw [h1,mul_one]
    exact Finset.prod_congr rfl fun k hk => by simp [t,(Finset.mem_sdiff.mp hk).2]
  rw [hp]
  have hu : (∏ a, μ (u a)) = ∏ k ∈ J, μ (s k) := by
    unfold J
    rw [Finset.prod_image T.injective.injOn]
  rw [hu,Finset.prod_sdiff (Finset.subset_univ J)]

end RieszChaos.ProofsB
