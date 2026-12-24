module
public import ChaosF.Section6.Proofs.InitialMatchColour
public import ChaosF.Section6.Proofs.InitialEnumeration
public import ChaosF.Section6.Proofs.InitialSelected
public import ChaosF.Section6.Proofs.InitialWorkTail

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def initialEdges {F : Pred} {N : ℕ} (s A : ℝ) (Zh : Config N) (S : Finset (Fin N)) :
    Finset (Fin N × Fin N) :=
  (S ×ˢ S).filter fun e => e.1 < e.2 ∧ F.Cand s Zh A (Icc F.α F.θ) e.1 e.2

theorem initialEdges_mem {F : Pred} {N : ℕ} (s A : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (e : Fin N × Fin N) (he : e ∈ initialEdges (F:=F) s A Zh S) :
    e.1∈S ∧ e.2∈S ∧ e.1 < e.2 ∧ F.Cand s Zh A (Icc F.α F.θ) e.1 e.2 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp he
  exact ⟨(mem_product.mp h₁).1,(mem_product.mp h₁).2,h₂⟩

/-- Each class of retained candidates can use the same fixed number of
colours, irrespective of N. -/
theorem initial_partition {F : Pred} {N m : ℕ} (s A : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hS : S ⊆ F.canon s Zh A m) (U : Finset (Fin N × Fin N))
    (hU : U ⊆ initialEdges (F:=F) s A Zh S) :
    ∃ (n : Fin (m+1) × Fin (m+1) → ℕ) (M : ∀ c, Fin (n c) → Fin N × Fin N),
      (∀ c, IsMatching (M c)) ∧ (∀ c e, M c e ∈ U) ∧
      ∀ W : Fin N × Fin N → ℝ, ∑ e ∈ U, W e = ∑ c, ∑ e, W (M c e) := by
  classical
  have hc (i : Fin N) (hi : i∈S) : (F.ccomp s Zh A i).card ≤ m := ((mem_filter.mp (hS hi)).2).1
  obtain ⟨color,hcolor⟩ := initial_component_colours (F.cgraph s Zh A) S
    (F.ccomp s Zh A) (coarse_comp_mem s Zh A) hc
  let Uc := fun c => U.filter fun e => color e=c
  have hA (e : Fin N × Fin N) (he : e∈U) : (F.cgraph s Zh A).Adj e.1 e.2 := by
    have hh := (initialEdges_mem s A Zh S e (hU he)).2.2.2
    exact ⟨hh.1,Or.inl hh.2.2⟩
  have hE (c : Fin (m+1) × Fin (m+1)) : ∃ M : Fin (Uc c).card → Fin N × Fin N,
      IsMatching M ∧ (∀ e, M e∈Uc c) ∧ ∀ W : Fin N × Fin N → ℝ, ∑ e, W (M e) = ∑ e∈Uc c, W e := by
    apply initial_enumerate
    · intro e he
      exact (initialEdges_mem s A Zh S e (hU (mem_filter.mp he).1)).2.2.1.ne
    · intro e he f hf hef
      obtain ⟨heu,hec⟩ := mem_filter.mp he
      obtain ⟨hfu,hfc⟩ := mem_filter.mp hf
      exact hcolor e f (initialEdges_mem s A Zh S e (hU heu)).1 (initialEdges_mem s A Zh S f (hU hfu)).1
        (hA e heu) (hA f hfu) (hec.trans hfc.symm) hef
  choose M hM hmem hsum using hE
  refine ⟨fun c => (Uc c).card,M,hM,fun c e => (mem_filter.mp (hmem c e)).1,?_⟩
  intro W
  simp_rw [hsum]
  exact (sum_fiberwise_of_maps_to (fun e _ => mem_univ (color e)) W).symm

end ChaosF.Proofs
