module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def regGraphGroup {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (i : ι) : Finset ι :=
  univ.filter fun j=>G.Reachable i j

theorem regGraph_mem {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (i j : ι) :
    j∈regGraphGroup G i ↔ G.Reachable i j := by simp [regGraphGroup]

theorem regGraph_eq {ι : Type*} [Fintype ι] (G : SimpleGraph ι) (i j : ι) (h : G.Reachable i j) :
    regGraphGroup G i=regGraphGroup G j := by
  ext k
  simp only [regGraph_mem]
  exact ⟨fun h' => h.symm.trans h',fun h' => h.trans h'⟩

/-- Remove all fast labels and all ordinary bounded free groups that
contain a slow neighbour of a fast label. Outside these and the large
free groups, every regular path stays within a single small free group. -/
theorem reg_graph_exceptions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G W : SimpleGraph ι) (Fast Seeds : Finset ι) (m : ℕ)
    (hslow : ∀ i j,G.Adj i j → i∉Fast → j∉Fast → W.Adj i j)
    (hSeeds : ∀ i j,G.Adj i j → i∉Fast → j∈Fast → i∈Seeds) :
    ∃ Ex : Finset ι,
      Ex.card≤Fast.card+(univ.filter (fun i=>m<(regGraphGroup W i).card)).card+m*Seeds.card ∧
      ∀ i∉Ex,(regGraphGroup G i).card≤m ∧ ∀ j∈regGraphGroup G i,j∉Fast := by
  classical
  let Big := (univ : Finset ι).filter fun i=>m<(regGraphGroup W i).card
  let SmallSeeds := Seeds.filter fun i=> (regGraphGroup W i).card≤m
  let Loss := SmallSeeds.biUnion (regGraphGroup W)
  let Ex := Fast∪Big∪Loss
  have hLoss : Loss.card≤m*Seeds.card := by
    calc
      _ ≤ ∑ i∈SmallSeeds,(regGraphGroup W i).card := card_biUnion_le
      _ ≤ ∑ _i∈SmallSeeds,m := sum_le_sum fun i hi=>(mem_filter.mp hi).2
      _ = m*SmallSeeds.card := by simp [mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
  have hEx : Ex.card≤Fast.card+Big.card+Loss.card := (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  refine ⟨Ex,hEx.trans (Nat.add_le_add_left hLoss _),?_⟩
  intro i hi
  have hiF : i∉Fast := fun h=>hi (mem_union_left _ (mem_union_left _ h))
  have hiB : i∉Big := fun h=>hi (mem_union_left _ (mem_union_right _ h))
  have hiL : i∉Loss := fun h=>hi (mem_union_right _ h)
  have hiSmall : (regGraphGroup W i).card≤m := by
    by_contra! h
    exact hiB (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hsafe (j : ι) (hij : W.Reachable i j) : j∉Seeds := by
    intro hj
    have he := regGraph_eq W i j hij
    have hjSmall : (regGraphGroup W j).card≤m := by rwa [←he]
    exact hiL (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hjSmall⟩,(regGraph_mem W j i).mpr hij.symm⟩)
  have hwalk (u v : ι) (w : G.Walk u v) (hu : W.Reachable i u) (huF : u∉Fast) : W.Reachable i v ∧ v∉Fast := by
    induction w with
    | nil => exact ⟨hu,huF⟩
    | @cons u v w huv p ih =>
      have hvF : v∉Fast := fun hv=>hsafe u hu (hSeeds u v huv huF hv)
      have hv : W.Reachable i v := hu.trans (hslow u v huv huF hvF).reachable
      exact ih hv hvF
  have hreach (j : ι) (hj : j∈regGraphGroup G i) : j∈regGraphGroup W i ∧ j∉Fast := by
    obtain ⟨w⟩ := (regGraph_mem G i j).mp hj
    obtain ⟨h1,h2⟩ := hwalk i j w (SimpleGraph.Reachable.refl i) hiF
    exact ⟨(regGraph_mem W i j).mpr h1,h2⟩
  exact ⟨(Finset.card_le_card fun j hj=>(hreach j hj).1).trans hiSmall,fun j hj=>(hreach j hj).2⟩
end ChaosF.Proofs
