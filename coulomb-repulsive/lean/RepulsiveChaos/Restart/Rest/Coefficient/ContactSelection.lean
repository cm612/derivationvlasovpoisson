module
public import RepulsiveChaos.Restart.Rest.Coefficient.ContactMass
public import RepulsiveChaos.Step.Rest.SpeedTailProduct

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Count of centres outside R that touch at least one omitted source.
It is charged to the total speed of R by symmetry of the weighted graph. -/
theorem contact_omitted_neighbours_card {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (Z : Config N)
    (R₀ R : Finset (Fin N)) (hR : R₀⊆R) (W M : ℝ) (hW : 0≤W) (hM : 0≤M)
    (hspeed : ∀ i∉R,1+‖(Z i).2‖≤W)
    (hrow : ∀ i, (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R₀),
      contactWeight φ a b d (Z i) (Z j))≤M) :
    ((R.biUnion (fun i => (Finset.univ\R).filter (fun j=>contactPair φ a b d (Z i) (Z j)))).card:ℝ)≤
      W*M*(∑ i∈R,(1+‖(Z i).2‖)) := by
  let Wt := fun i : Fin N => 1+‖(Z i).2‖
  let U := fun i j : Fin N => contactWeight φ a b d (Z i) (Z j)
  let neigh := fun i => (Finset.univ\R).filter (fun j=>contactPair φ a b d (Z i) (Z j))
  let bad := R.biUnion neigh
  have hw0 (i : Fin N) : 0<Wt i := by unfold Wt;positivity
  have hcount (i : Fin N) (hi : i∈R) : ((neigh i).card:ℝ)≤W*M*Wt i := by
    have hsub : neigh i⊆Finset.univ.filter (fun j=>j≠i ∧ j∉R₀) := by
      intro j hj
      have hjR : j∉R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hjR (h.symm ▸ hi),fun h=>hjR (hR h)⟩
    have hpt (j : Fin N) (hj : j∈neigh i) : 1≤W*Wt i*U i j := by
      have hloc := (Finset.mem_filter.mp hj).2
      have hjR : j∉R := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
      have he : U i j=(Wt i*Wt j)⁻¹ := by unfold U contactWeight Wt;rw [if_pos hloc]
      rw [he]
      have hpos : 0<Wt i*Wt j := mul_pos (hw0 _) (hw0 _)
      rw [← div_eq_mul_inv,le_div_iff₀ hpos,one_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (hspeed j hjR) (hw0 i).le]
    calc
      _ = ∑ _j∈neigh i,(1:ℝ) := by simp
      _ ≤ ∑ j∈neigh i,W*Wt i*U i j := Finset.sum_le_sum hpt
      _ = W*Wt i*(∑ j∈neigh i,U i j) := by rw [Finset.mul_sum]
      _ ≤ W*Wt i*M := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (contactWeight_range φ a b d (Z i) (Z j)).1)).trans (hrow i))
        (mul_nonneg hW (hw0 i).le)
      _ = _ := by ring
  have hbad : (bad.card:ℝ)≤W*M*(∑ i∈R,Wt i) := by
    calc
      _ ≤ ∑ i∈R,((neigh i).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ i∈R,W*M*Wt i := Finset.sum_le_sum hcount
      _ = _ := by rw [Finset.mul_sum]
  exact hbad

/-- Deterministic clean retained list: delete the fast and row-omitted
sources, and all remaining centres which touch one of them. The symmetric
weighted row bound pays for these further deletions via total omitted speed. -/
theorem contact_selection_base {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (Z : Config N)
    (R₀ R : Finset (Fin N)) (hR : R₀⊆R) (W M : ℝ) (hW : 0≤W) (hM : 0≤M)
    (hspeed : ∀ i∉R,1+‖(Z i).2‖≤W)
    (hrow : ∀ i, (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R₀),
      contactWeight φ a b d (Z i) (Z j))≤M) :
    ∃ S : Finset (Fin N),
      ((N-S.card:ℕ):ℝ)≤(R.card:ℝ)+W*M*(∑ i∈R,(1+‖(Z i).2‖)) ∧
      (∀ i∈S, i∉R ∧ ∀ j∈localSet d φ a b Z i, j∉R) ∧
      ∀ i∉R, (((localSet d φ a b Z i)\R).card:ℝ)≤W^2*M := by
  let Wt := fun i : Fin N => 1+‖(Z i).2‖
  let U := fun i j : Fin N => contactWeight φ a b d (Z i) (Z j)
  let neigh := fun i => (Finset.univ\R).filter (fun j=>contactPair φ a b d (Z i) (Z j))
  let bad := R.biUnion neigh
  let S := Finset.univ\(R∪bad)
  have hw0 (i : Fin N) : 0<Wt i := by unfold Wt;positivity
  have hbad : (bad.card:ℝ)≤W*M*(∑ i∈R,Wt i) :=
    contact_omitted_neighbours_card φ a b d Z R₀ R hR W M hW hM hspeed hrow
  refine ⟨S,?_,?_,?_⟩
  · have he : ((N-S.card:ℕ):ℝ)=((R∪bad).card:ℝ) := by
      unfold S
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
        Nat.sub_sub_self (by simpa using Finset.card_le_card (Finset.subset_univ (R∪bad)))]
    rw [he]
    exact (by exact_mod_cast Finset.card_union_le R bad : ((R∪bad).card:ℝ)≤(R.card:ℝ)+(bad.card:ℝ)).trans (add_le_add le_rfl hbad)
  · intro i hi
    have hiR : i∉R := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
    have hiBad : i∉bad := fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
    have hjR (j : Fin N) (hj : j∈localSet d φ a b Z i) : j∉R := by
      intro hj'
      have hc : contactPair φ a b d (Z i) (Z j) := (Finset.mem_filter.mp hj).2.2
      have hci := (contactPair_symm φ a b d (Z i) (Z j)).1 hc
      have hneigh : i∈neigh j := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiR⟩,hci⟩
      exact hiBad (Finset.mem_biUnion.mpr ⟨j,hj',hneigh⟩)
    exact ⟨hiR,hjR⟩
  intro i hiR
  let L := (localSet d φ a b Z i)\R
  have hjR (j : Fin N) (hj : j∈L) : j∉R := (Finset.mem_sdiff.mp hj).2
  have hsub : L⊆Finset.univ.filter (fun j=>j≠i ∧ j∉R₀) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.1,fun h=>hjR j hj (hR h)⟩
  have hpt (j : Fin N) (hj : j∈L) : 1≤W^2*U i j := by
    have hc : contactPair φ a b d (Z i) (Z j) := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2.2
    have he : U i j=(Wt i*Wt j)⁻¹ := by unfold U contactWeight Wt;rw [if_pos hc]
    rw [he,← div_eq_mul_inv,le_div_iff₀ (mul_pos (hw0 _) (hw0 _)),one_mul,pow_two]
    exact mul_le_mul (hspeed i hiR) (hspeed j (hjR j hj)) (hw0 j).le hW
  change (L.card:ℝ)≤W^2*M
  calc
    _ = ∑ _j∈L,(1:ℝ) := by simp
    _ ≤ ∑ j∈L,W^2*U i j := Finset.sum_le_sum hpt
    _ = W^2*(∑ j∈L,U i j) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>(contactWeight_range φ a b d (Z i) (Z j)).1)).trans (hrow i)) (sq_nonneg W)

theorem contact_selection {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (Z : Config N)
    (R₀ R : Finset (Fin N)) (hR : R₀⊆R) (W M : ℝ) (hW : 0≤W) (hM : 0≤M)
    (hspeed : ∀ i∉R,1+‖(Z i).2‖≤W)
    (hrow : ∀ i, (∑ j∈Finset.univ.filter (fun j=>j≠i ∧ j∉R₀),
      contactWeight φ a b d (Z i) (Z j))≤M) :
    ∃ S : Finset (Fin N),
      ((N-S.card:ℕ):ℝ)≤(R.card:ℝ)+W*M*(∑ i∈R,(1+‖(Z i).2‖)) ∧
      ∀ i∈S, ((localSet d φ a b Z i).card:ℝ)≤W^2*M := by
  obtain ⟨S,hS,hclean,hdegree⟩ := contact_selection_base φ a b d Z R₀ R hR W M hW hM hspeed hrow
  refine ⟨S,hS,fun i hi => ?_⟩
  have he : localSet d φ a b Z i\R=localSet d φ a b Z i := by
    ext j; simp only [Finset.mem_sdiff]; exact ⟨fun h=>h.1,fun h=>⟨h,(hclean i hi).2 j h⟩⟩
  simpa only [he] using hdegree i (hclean i hi).1

/-- Tail-weighted speed of a list, including arbitrary labels selected after
the sample is seen. -/
theorem list_speed_tail {N : ℕ} (R : Finset (Fin N)) (Z : Config N) (V : ℝ) (hV : 0≤V) :
    (∑ i∈R,(1+‖(Z i).2‖))≤(1+V)*(R.card:ℝ)+StepRest.speedTail V Z := by
  have hpt (i : Fin N) : 1+‖(Z i).2‖≤(1+V)+(if V<‖(Z i).2‖ then ‖(Z i).2‖ else 0) := by
    split_ifs with h <;> linarith
  refine (Finset.sum_le_sum fun i _ => hpt i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  unfold StepRest.speedTail
  exact add_le_add ((by ring): (R.card:ℝ)*(1+V)=(1+V)*(R.card:ℝ)).le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) (fun i _ _ => by split_ifs <;> positivity))

end RepulsiveChaos.RestartRest
