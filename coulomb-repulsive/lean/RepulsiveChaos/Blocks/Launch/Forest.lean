module
public import RepulsiveChaos.Blocks.Launch.Connect

/-! Spanning forests of launch groups (upstream of `Launch/Large.lean`, LG3).
Each launch group is a class of `sameLaunchGroup`; its root is its least label; the BFS depth
from the root gives a parent map with strictly decreasing depth. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

variable {N : ℕ} (δ : ℝ) (Z : Config N)

lemma rtg_symm_of_symm {R : Fin N → Fin N → Prop} (hR : ∀ a b, R a b → R b a) {a b : Fin N}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

lemma sameLaunchGroup_symm {i j : Fin N} (h : sameLaunchGroup δ Z i j) : sameLaunchGroup δ Z j i :=
  rtg_symm_of_symm (fun _ _ h' => launchGroupEdge_symm δ Z h') h

lemma sameLaunchGroup_trans {i j k : Fin N} (h1 : sameLaunchGroup δ Z i j)
    (h2 : sameLaunchGroup δ Z j k) : sameLaunchGroup δ Z i k :=
  Relation.ReflTransGen.trans h1 h2

lemma mem_launchGroup_iff (i j : Fin N) : j ∈ launchGroup δ Z i ↔ sameLaunchGroup δ Z i j := by
  simp [launchGroup]

lemma self_mem_launchGroup (i : Fin N) : i ∈ launchGroup δ Z i :=
  (mem_launchGroup_iff δ Z i i).2 Relation.ReflTransGen.refl

/-- Root of the launch group of `i`: its least label. -/
noncomputable def root (i : Fin N) : Fin N := (launchGroup δ Z i).min' ⟨i, self_mem_launchGroup δ Z i⟩

lemma root_mem (i : Fin N) : root δ Z i ∈ launchGroup δ Z i :=
  Finset.min'_mem _ _

lemma root_spec (i : Fin N) : sameLaunchGroup δ Z i (root δ Z i) :=
  (mem_launchGroup_iff δ Z i _).1 (root_mem δ Z i)

lemma forest_launchGroup_eq_of_same {i j : Fin N} (h : sameLaunchGroup δ Z i j) :
    launchGroup δ Z i = launchGroup δ Z j := by
  ext x
  rw [mem_launchGroup_iff, mem_launchGroup_iff]
  exact ⟨fun hx => sameLaunchGroup_trans δ Z (sameLaunchGroup_symm δ Z h) hx,
    fun hx => sameLaunchGroup_trans δ Z h hx⟩

lemma root_eq_of_same {i j : Fin N} (h : sameLaunchGroup δ Z i j) :
    root δ Z i = root δ Z j := by
  have hEq := forest_launchGroup_eq_of_same δ Z h
  have hm : root δ Z i ∈ launchGroup δ Z j := by rw [← hEq]; exact root_mem δ Z i
  have hm' : root δ Z j ∈ launchGroup δ Z i := by rw [hEq]; exact root_mem δ Z j
  exact le_antisymm (Finset.min'_le _ _ hm') (Finset.min'_le _ _ hm)

/-- Depth of a label in the BFS tree of its launch group (from the root). -/
lemma exists_depth (i : Fin N) :
    ∃ k, stepsTo (launchGroupEdge δ Z) (root δ Z i) k i :=
  stepsTo_of_rtg (sameLaunchGroup_symm δ Z (root_spec δ Z i))

noncomputable def depth (i : Fin N) : ℕ := Nat.find (exists_depth δ Z i)

lemma depth_spec (i : Fin N) : stepsTo (launchGroupEdge δ Z) (root δ Z i) (depth δ Z i) i :=
  Nat.find_spec (exists_depth δ Z i)

lemma depth_min {i : Fin N} {k : ℕ} (hk : stepsTo (launchGroupEdge δ Z) (root δ Z i) k i) :
    depth δ Z i ≤ k :=
  Nat.find_min' (exists_depth δ Z i) hk

lemma depth_zero_iff (i : Fin N) : depth δ Z i = 0 ↔ i = root δ Z i := by
  constructor
  · intro h
    have hs := depth_spec δ Z i
    rw [h] at hs
    exact hs
  · intro h
    apply Nat.le_zero.1
    apply depth_min
    show i = root δ Z i
    exact h

lemma parent_exists (i : Fin N) (hi : i ≠ root δ Z i) :
    ∃ y, stepsTo (launchGroupEdge δ Z) (root δ Z i) (depth δ Z i - 1) y ∧
      launchGroupEdge δ Z y i := by
  have hpos : depth δ Z i ≠ 0 := fun h => hi ((depth_zero_iff δ Z i).1 h)
  obtain ⟨k, hk⟩ : ∃ k, depth δ Z i = k + 1 := ⟨depth δ Z i - 1, by omega⟩
  have hs := depth_spec δ Z i
  rw [hk] at hs
  obtain ⟨y, hy1, hy2⟩ := hs
  refine ⟨y, ?_, hy2⟩
  rw [hk, Nat.add_sub_cancel]
  exact hy1

/-- Parent map: the predecessor one step closer to the root (identity on roots). -/
noncomputable def parent (i : Fin N) : Fin N :=
  if hi : i = root δ Z i then i else Classical.choose (parent_exists δ Z i hi)

lemma parent_spec (i : Fin N) (hi : i ≠ root δ Z i) :
    stepsTo (launchGroupEdge δ Z) (root δ Z i) (depth δ Z i - 1) (parent δ Z i) ∧
      launchGroupEdge δ Z (parent δ Z i) i := by
  unfold parent
  rw [dif_neg hi]
  exact Classical.choose_spec (parent_exists δ Z i hi)

lemma parent_edge {i : Fin N} (hi : i ≠ root δ Z i) :
    launchGroupEdge δ Z (parent δ Z i) i := (parent_spec δ Z i hi).2

lemma parent_same (i : Fin N) : sameLaunchGroup δ Z (parent δ Z i) i := by
  by_cases hi : i = root δ Z i
  · have : parent δ Z i = i := by unfold parent; rw [dif_pos hi]
    rw [this]; exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (parent_edge δ Z hi)

lemma parent_depth_lt {i : Fin N} (hi : i ≠ root δ Z i) :
    depth δ Z (parent δ Z i) < depth δ Z i := by
  obtain ⟨hs, _⟩ := parent_spec δ Z i hi
  have hroot : root δ Z (parent δ Z i) = root δ Z i := root_eq_of_same δ Z (parent_same δ Z i)
  have hle : depth δ Z (parent δ Z i) ≤ depth δ Z i - 1 := by
    apply depth_min
    rw [hroot]
    exact hs
  have hpos : depth δ Z i ≠ 0 := fun h => hi ((depth_zero_iff δ Z i).1 h)
  omega

lemma parent_ne {i : Fin N} (hi : i ≠ root δ Z i) : parent δ Z i ≠ i := by
  intro h
  have := parent_depth_lt δ Z hi
  rw [h] at this
  exact lt_irrefl _ this

lemma parent_eq_self_iff (i : Fin N) : parent δ Z i = i ↔ i = root δ Z i := by
  by_cases hi : i = root δ Z i
  · exact ⟨fun _ => hi, fun _ => by unfold parent; rw [dif_pos hi]⟩
  · exact ⟨fun h => absurd h (parent_ne δ Z hi), fun h => absurd h hi⟩

/-- Roots of large launch groups: each root's group has more than `m₀` labels, the groups are
disjoint, and they lie in the set of large labels. -/
lemma card_roots_le (m₀ : ℕ) :
    (m₀ + 1) * ((Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card)).filter
      (fun i => i = root δ Z i)).card ≤ (Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card)).card := by
  set B := Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card) with hB
  set F := B.filter (fun i => i = root δ Z i) with hF
  have hBmem : ∀ x, x ∈ B ↔ m₀ < (launchGroup δ Z x).card := by
    intro x; rw [hB, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hsub : F.biUnion (launchGroup δ Z) ⊆ B := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨r, hr, hxr⟩ := hx
    rw [hF, Finset.mem_filter, hBmem] at hr
    rw [hBmem]
    have hsame : sameLaunchGroup δ Z r x := (mem_launchGroup_iff δ Z r x).1 hxr
    rw [← forest_launchGroup_eq_of_same δ Z hsame]
    exact hr.1
  have hdisj : (↑F : Set (Fin N)).PairwiseDisjoint (launchGroup δ Z) := by
    intro r hr r' hr' hne
    show Disjoint (launchGroup δ Z r) (launchGroup δ Z r')
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hr1 : r = root δ Z r := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).2
    have hr2 : r' = root δ Z r' := (Finset.mem_filter.1 (Finset.mem_coe.1 hr')).2
    have h1 := (mem_launchGroup_iff δ Z r x).1 hx
    have h2 := (mem_launchGroup_iff δ Z r' x).1 hx'
    have e1 := root_eq_of_same δ Z h1
    have e2 := root_eq_of_same δ Z h2
    exact hne (hr1.trans (e1.trans (e2.symm.trans hr2.symm)))
  have hcard : F.card * (m₀ + 1) ≤ ∑ r ∈ F, (launchGroup δ Z r).card := by
    calc F.card * (m₀ + 1) = ∑ _r ∈ F, (m₀ + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ F, (launchGroup δ Z r).card := by
        apply Finset.sum_le_sum
        intro r hr
        have hr' := (Finset.mem_filter.1 hr).1
        rw [hBmem] at hr'
        exact hr'
  rw [← Finset.card_biUnion hdisj] at hcard
  rw [mul_comm]
  exact hcard.trans (Finset.card_le_card hsub)

end RepulsiveChaos
