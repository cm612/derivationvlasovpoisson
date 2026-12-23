module
public import RepulsiveChaos.Step.Shapes.Adjacency

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical

/-- The 27 unit offsets (steps to a neighbour, the origin included). -/
noncomputable def offs : Finset (Fin 3 → ℤ) := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-1:ℤ) 1)

lemma offs_card : offs.card = 27 := by
  unfold offs
  rw [Fintype.card_piFinset]
  simp

/-- Translate a cell by an offset. -/
def addC (c : GridCell) (o : Fin 3 → ℤ) : GridCell := fun k => c k + o k

/-- Positions of the walk from `c` with the given steps (including `c`). -/
def walkPos (c : GridCell) : List (Fin 3 → ℤ) → List GridCell
  | [] => [c]
  | o :: os => c :: walkPos (addC c o) os

/-- Cells visited by the walk from `c` with steps `os`. -/
noncomputable def visited (c : GridCell) (os : List (Fin 3 → ℤ)) : Finset GridCell :=
  (walkPos c os).toFinset

lemma mem_visited_cons {c : GridCell} {o : Fin 3 → ℤ} {os : List (Fin 3 → ℤ)} {x : GridCell} :
    x ∈ visited c (o :: os) ↔ x = c ∨ x ∈ visited (addC c o) os := by
  simp [visited, walkPos]

lemma mem_visited_nil (c x : GridCell) : x ∈ visited c [] ↔ x = c := by
  simp [visited, walkPos]

lemma c_mem_visited (c : GridCell) (os : List (Fin 3 → ℤ)) : c ∈ visited c os := by
  cases os with
  | nil => simp [mem_visited_nil]
  | cons o os => simp [mem_visited_cons]

lemma addC_sub (c y : GridCell) : addC c (fun k => y k - c k) = y := by
  funext k
  simp only [addC]
  ring

lemma sub_mem_offs {a b : GridCell} (h : near a b) : (fun k => b k - a k) ∈ offs := by
  unfold offs
  rw [Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have hk := abs_le.1 (h k)
  constructor <;> omega

/-- Insert the detour `c → y → c` at the start of a walk. -/
lemma detour_head (os : List (Fin 3 → ℤ)) (c y : GridCell) (hos : ∀ o ∈ os, o ∈ offs)
    (hcy : near c y) :
    ∃ os' : List (Fin 3 → ℤ), os'.length = os.length + 2 ∧ (∀ o ∈ os', o ∈ offs) ∧
      visited c os' = insert y (visited c os) := by
  refine ⟨(fun k => y k - c k) :: (fun k => c k - y k) :: os, by simp, ?_, ?_⟩
  · intro o ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact sub_mem_offs hcy
    rcases List.mem_cons.1 ho with rfl | ho
    · exact sub_mem_offs (near_symm hcy)
    · exact hos o ho
  · have e1 : addC c (fun k => y k - c k) = y := addC_sub c y
    have e2 : addC y (fun k => c k - y k) = c := addC_sub y c
    have hc := c_mem_visited c os
    ext z
    simp only [Finset.mem_insert, mem_visited_cons, e1, e2]
    have hcV : z = c → z ∈ visited c os := by
      rintro rfl; exact hc
    tauto

/-- Detour insertion: a walk visiting `x` can be extended to visit a new neighbour `y`
of `x`, at the cost of two steps. -/
lemma detour (c x y : GridCell) : ∀ (os : List (Fin 3 → ℤ)), (∀ o ∈ os, o ∈ offs) →
    x ∈ visited c os → near x y →
    ∃ os' : List (Fin 3 → ℤ), os'.length = os.length + 2 ∧ (∀ o ∈ os', o ∈ offs) ∧
      visited c os' = insert y (visited c os) := by
  intro os
  induction os generalizing c with
  | nil =>
    intro hos hx hxy
    rw [mem_visited_nil] at hx
    rw [hx] at hxy
    exact detour_head [] c y hos hxy
  | cons o os ih =>
    intro hos hx hxy
    by_cases hxc : x = c
    · rw [hxc] at hxy
      exact detour_head (o :: os) c y hos hxy
    · rw [mem_visited_cons] at hx
      rcases hx with h | h
      · exact absurd h hxc
      · obtain ⟨os', h1, h2, h3⟩ :=
          ih (addC c o) (fun o' ho' => hos o' (List.mem_cons_of_mem _ ho')) h hxy
        refine ⟨o :: os', by simp [h1], ?_, ?_⟩
        · intro o' ho'
          rcases List.mem_cons.1 ho' with rfl | ho'
          · exact hos _ (List.mem_cons_self)
          · exact h2 o' ho'
        · ext z
          simp only [Finset.mem_insert, mem_visited_cons, h3]
          tauto

/-- A walk-set: `T` is visited by a walk from `c` with at most `2|T|` steps (padded). -/
def Good (c : GridCell) (T : Finset GridCell) : Prop :=
  ∃ os : List (Fin 3 → ℤ), (∀ o ∈ os, o ∈ offs) ∧ visited c os = T ∧
    os.length + 2 ≤ 2 * T.card

lemma good_base (c : GridCell) : Good c {c} := by
  refine ⟨[], by simp, ?_, by simp⟩
  ext z
  rw [mem_visited_nil, Finset.mem_singleton]

/-- Connectivity gives a neighbouring pair across the boundary of `T`. -/
lemma boundary_step {d : ℝ} (hd : 0 < d) {S T : Finset GridCell} {c : GridCell}
    (hS : CubeConnected d S) (hcS : c ∈ S) (hTS : T ⊆ S) (hcT : c ∈ T) (hne : T ≠ S) :
    ∃ x ∈ T, ∃ z ∈ S, z ∉ T ∧ near x z := by
  obtain ⟨z0, hz0S, hz0T⟩ : ∃ z0 ∈ S, z0 ∉ T := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm hTS h)
  have hrtg := hS c hcS z0 hz0S
  have key : ∀ y, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧
      ((closedCube d x) ∩ (closedCube d y)).Nonempty) c y →
      y ∈ S → y ∉ T → ∃ x ∈ T, ∃ z ∈ S, z ∉ T ∧ near x z := by
    intro y h
    induction h with
    | refl => intro _ hy; exact absurd hcT hy
    | @tail b y hb hby ih =>
      intro hyS hyT
      obtain ⟨hbS, _, hadj⟩ := hby
      by_cases hbT : b ∈ T
      · exact ⟨b, hbT, y, hyS, hyT, (cube_meet_iff hd b y).1 hadj⟩
      · exact ih hbS hbT
  exact key z0 hrtg hz0S hz0T

lemma good_grow {c : GridCell} {T : Finset GridCell} (hT : Good c T) {x z : GridCell}
    (hx : x ∈ T) (hz : z ∉ T) (hxz : near x z) : Good c (insert z T) := by
  obtain ⟨os, hos, hvis, hlen⟩ := hT
  obtain ⟨os', h1, h2, h3⟩ := detour c x z os hos (by rw [hvis]; exact hx) hxz
  refine ⟨os', h2, by rw [h3, hvis], ?_⟩
  rw [Finset.card_insert_of_notMem hz, h1]
  omega

lemma good_of_connected {d : ℝ} (hd : 0 < d) {S : Finset GridCell} {c : GridCell}
    (hS : CubeConnected d S) (hcS : c ∈ S) :
    ∀ k : ℕ, ∀ T : Finset GridCell, T ⊆ S → Good c T → S.card ≤ T.card + k → Good c S := by
  intro k
  induction k with
  | zero =>
    intro T hTS hT hcard
    have : T = S := Finset.eq_of_subset_of_card_le hTS (by omega)
    rw [← this]
    exact hT
  | succ k ih =>
    intro T hTS hT hcard
    by_cases hne : T = S
    · rw [← hne]; exact hT
    · have hcT : c ∈ T := by
        obtain ⟨os, _, hvis, _⟩ := hT
        rw [← hvis]
        exact c_mem_visited c os
      obtain ⟨x, hxT, z, hzS, hzT, hxz⟩ := boundary_step hd hS hcS hTS hcT hne
      have hsub : insert z T ⊆ S := Finset.insert_subset hzS hTS
      have hcard' : (insert z T).card = T.card + 1 := Finset.card_insert_of_notMem hzT
      exact ih (insert z T) hsub (good_grow hT hxT hzT hxz) (by omega)

lemma good_connected {d : ℝ} (hd : 0 < d) {S : Finset GridCell} {c : GridCell}
    (hS : CubeConnected d S) (hcS : c ∈ S) : Good c S :=
  good_of_connected hd hS hcS S.card {c} (Finset.singleton_subset_iff.2 hcS)
    (good_base c) (by simp)

lemma geom_le (M : ℕ) : ∑ ℓ ∈ Finset.range M, 27 ^ ℓ ≤ 27 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [ih, Nat.zero_le (27 ^ M)]

/-- S2: the connected sets of size `n` containing `c` form a family of at most `27^(2n+1)`
sets (of the form `27^(2n+1) = 27 · (27²)^n`). -/
theorem cube_shapes_count {d : ℝ} (hd : 0 < d) (c : GridCell) (n : ℕ) :
    ∃ F : Finset (Finset GridCell), F.card ≤ 27 ^ (2 * n + 1) ∧
      ∀ S : Finset GridCell, CubeConnected d S → c ∈ S → S.card = n → S ∈ F := by
  refine ⟨(Finset.range (2 * n + 1)).biUnion (fun ℓ =>
    (Fintype.piFinset (fun _ : Fin ℓ => offs)).image (fun o => visited c (List.ofFn o))), ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_sum fun ℓ _ => ?_).trans (geom_le (2 * n + 1))
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    simp [offs_card]
  · intro S hS hcS hcard
    obtain ⟨os, hos, hvis, hlen⟩ := good_connected hd hS hcS
    rw [Finset.mem_biUnion]
    refine ⟨os.length, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_image]
    refine ⟨fun i : Fin os.length => os[i], Fintype.mem_piFinset.2 (fun i => hos _ ?_), ?_⟩
    · exact List.getElem_mem _
    · rw [show (List.ofFn fun i : Fin os.length => os[i]) = os by simp, hvis]

end RepulsiveChaos
