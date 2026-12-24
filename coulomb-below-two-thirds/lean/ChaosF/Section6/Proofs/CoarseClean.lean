module
public import ChaosF.Section6.PredDefs

@[expose] public section
namespace ChaosF.Proofs
open Finset ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem coarse_comp_mem {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (A : ℝ) (i j : Fin N) :
    j ∈ F.ccomp s Z A i ↔ (F.cgraph s Z A).Reachable i j := by
  classical
  simp [Pred.ccomp]

theorem coarse_comp_eq {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (A : ℝ) (i j : Fin N)
    (h : (F.cgraph s Z A).Reachable i j) : F.ccomp s Z A i = F.ccomp s Z A j := by
  ext k
  rw [coarse_comp_mem,coarse_comp_mem]
  exact ⟨h.symm.trans,h.trans⟩

theorem coarse_canon_closed {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (A : ℝ) (m : ℕ)
    (i j : Fin N) (hi : i ∈ F.canon s Z A m) (h : (F.cgraph s Z A).Reachable i j) :
    j ∈ F.canon s Z A m := by
  classical
  have he := coarse_comp_eq s Z A i j h
  simp only [Pred.canon,mem_filter] at hi ⊢
  rw [←he]; exact ⟨mem_univ _,hi.2⟩

/-- Closing an omission set under components of bounded size costs at most the
component size times the original omissions. -/
theorem coarse_clean {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (A : ℝ) (m : ℕ)
    (D : Finset (Fin N)) :
    ∃ S : Finset (Fin N), S ⊆ F.canon s Z A m ∧ S ∩ D = ∅ ∧
      (∀ i ∈ S, ∀ j, (F.cgraph s Z A).Adj i j → j ∈ S) ∧
      (∀ i ∈ S, (F.ccomp s Z A i).card ≤ m ∧ ‖(Z i).2‖ ≤ logScale N^2) ∧
      Sᶜ.card ≤ (F.canon s Z A m)ᶜ.card + m*D.card := by
  classical
  let C := F.canon s Z A m
  let O := (D ∩ C).biUnion fun i => F.ccomp s Z A i
  let S := C \ O
  have hO : O.card ≤ m*D.card := by
    calc
      _ ≤ ∑ i ∈ D ∩ C, (F.ccomp s Z A i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ D ∩ C, m := sum_le_sum fun i hi => by
        have hh := (mem_inter.mp hi).2
        exact ((mem_filter.mp hh).2).1
      _ = (D ∩ C).card*m := by simp
      _ ≤ _ := by rw [mul_comm m]; exact Nat.mul_le_mul_right _ (card_le_card inter_subset_left)
  have hsub : S ⊆ C := sdiff_subset
  refine ⟨S,hsub,?_,?_,?_,?_⟩
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have ⟨hiS,hiD⟩ := mem_inter.mp hi
    exact (mem_sdiff.mp hiS).2 (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hiD,hsub hiS⟩,(coarse_comp_mem s Z A i i).mpr SimpleGraph.Reachable.rfl⟩)
  · intro i hi j hij
    refine mem_sdiff.mpr ⟨coarse_canon_closed s Z A m i j (hsub hi) hij.reachable,?_⟩
    intro hjO
    obtain ⟨k,hk,hj⟩ := mem_biUnion.mp hjO
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨k,hk,(coarse_comp_mem s Z A k i).mpr
      (((coarse_comp_mem s Z A k j).mp hj).trans hij.reachable.symm)⟩)
  · intro i hi
    have hh := (mem_filter.mp (hsub hi)).2
    exact ⟨hh.1,hh.2 i ((coarse_comp_mem s Z A i i).mpr SimpleGraph.Reachable.rfl)⟩
  · have hs : Sᶜ ⊆ Cᶜ ∪ O := by
      intro i hi
      by_cases hc : i ∈ C
      · exact mem_union.mpr (Or.inr (by
          by_contra ho
          exact (mem_compl.mp hi) (mem_sdiff.mpr ⟨hc,ho⟩)))
      · exact mem_union.mpr (Or.inl (mem_compl.mpr hc))
    exact (card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hO _))

/-- The symmetric full-row omission lemma. A small set of omitted sources
may have large incidence in a few targets, but their total incident weight
on the retained targets is bounded by the retained-source row bound. -/
theorem coarse_full_rows {N : ℕ} (U : Fin N → Fin N → ℝ)
    (hU : ∀ i j, 0 ≤ U i j) (hsym : ∀ i j, U i j = U j i)
    (D : Finset (Fin N)) (L : ℝ) (hL : 0 < L)
    (hrow : ∀ i, ∑ j ∈ Dᶜ.erase i, U i j ≤ L) :
    ∃ D' : Finset (Fin N), D ⊆ D' ∧ D'.card ≤ 2*D.card ∧
      ∀ i ∉ D', ∑ j ∈ univ.erase i, U i j ≤ 2*L := by
  classical
  let B := Dᶜ.filter fun i => L < ∑ j ∈ D, U i j
  have hsum : ∑ i ∈ Dᶜ, ∑ j ∈ D, U i j ≤ D.card*L := by
    rw [sum_comm]
    calc
      _ = ∑ j ∈ D, ∑ i ∈ Dᶜ, U j i := by simp_rw [hsym]
      _ ≤ ∑ _j ∈ D, L := sum_le_sum fun j hj => by
        rw [←erase_eq_of_notMem (show j ∉ Dᶜ by simpa using hj)]
        exact hrow j
      _ = _ := by simp
  have hB : B.card ≤ D.card := by
    have hb : (B.card:ℝ)*L ≤ ∑ i ∈ B, ∑ j ∈ D, U i j := by
      rw [←nsmul_eq_mul,←sum_const]
      exact sum_le_sum fun i hi => ((mem_filter.mp hi).2).le
    have hb' := hb.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sum_nonneg fun j _ => hU i j)).trans hsum)
    exact_mod_cast (le_of_mul_le_mul_right hb' hL)
  refine ⟨D∪B,subset_union_left,((Finset.card_union_le _ _).trans (by omega)),?_⟩
  intro i hi
  have hiD : i ∉ D := fun hd => hi (mem_union_left _ hd)
  have hiB : i ∉ B := fun hb => hi (mem_union_right _ hb)
  have hDi : ∑ j ∈ D, U i j ≤ L := by
    by_contra! h
    exact hiB (mem_filter.mpr ⟨mem_compl.mpr hiD,h⟩)
  have he : univ.erase i = Dᶜ.erase i ∪ D := by
    ext j
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_compl]
    constructor
    · intro h
      by_cases hj : j ∈ D
      · exact Or.inr hj
      · exact Or.inl ⟨h,hj⟩
    · rintro (⟨h,_⟩|hj)
      · exact h
      · rintro rfl
        exact hiD hj
  rw [he,sum_union (by
    rw [disjoint_left]
    intro j hj hjD
    exact (mem_compl.mp (mem_of_mem_erase hj)) hjD)]
  linarith [hrow i]
end ChaosF.Proofs
