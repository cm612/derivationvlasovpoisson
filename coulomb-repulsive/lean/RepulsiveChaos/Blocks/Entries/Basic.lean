module
public import RepulsiveChaos.Blocks.Defs

/-! Deterministic facts for `construct_entries` (blueprint BLOCKS-PROOFS, Part EN1-EN5):
launch groups are equivalence classes, groups are unions of initial sets, the physical paths
are regular, trigger sets are closed, first hits exist. Upstream of `Blocks/Selection.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter Topology

/-- Symmetry of the reflexive-transitive closure of a symmetric relation. -/
theorem reflTransGen_symm_of_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a)
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

/-- (EN1) The launch graph is symmetric, so `sameLaunchGroup` is an equivalence relation. -/
theorem sameLaunchGroup_equivalence (δ : ℝ) {N : ℕ} (Z : Config N) : Equivalence (sameLaunchGroup δ Z) := by
  refine ⟨fun i => Relation.ReflTransGen.refl, fun h => ?_, fun h h' => h.trans h'⟩
  refine reflTransGen_symm_of_symm (fun a b hab => ?_) h
  unfold launchGroupEdge pairDist pairSpeed at *
  obtain ⟨h1, h2⟩ := hab
  exact ⟨by rw [norm_sub_rev]; exact h1, by rw [norm_sub_rev]; exact h2⟩

/-- Launch groups of labels in one group coincide. -/
theorem launchGroup_eq_of_same {N : ℕ} (δ : ℝ) (Z : Config N) {i j : Fin N}
    (hij : sameLaunchGroup δ Z i j) : launchGroup δ Z j = launchGroup δ Z i := by
  ext k
  simp only [launchGroup, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (sameLaunchGroup_equivalence δ Z).trans hij h,
    fun h => (sameLaunchGroup_equivalence δ Z).trans ((sameLaunchGroup_equivalence δ Z).symm hij) h⟩

/-- (EN2) Launch groups are equivalence classes; `initialBlockSet` is a union of whole groups. -/
theorem initialBlockSet_union_of_groups {N : ℕ} (b : PhysicalBlock N) (i j : Fin N)
    (hi : i ∈ initialBlockSet b) (hij : sameLaunchGroup b.δ (blockInitial b) i j) : j ∈ initialBlockSet b := by
  unfold initialBlockSet initialExceptional at *
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
  rw [launchGroup_eq_of_same b.δ (blockInitial b) hij]
  exact hi

/-- (EN3) On a good initial configuration the physical path is continuous and satisfies the ODE. -/
theorem blockPath_regular {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ) :
    Continuous (blockPath b) ∧ (∀ u, DistinctPositions (blockPath b u)) ∧
      ∀ u, HasDerivAt (blockPath b) (field b.δ b.σ (blockPath b u)) u := by
  have hex : ∃ γ : ℝ → Config N, IsEntireTrajectory b.δ b.σ b.initial γ := hg
  have hfl : ∀ t, particleFlow b.δ b.σ t b.initial = Classical.choose hex t := by
    intro t
    simp only [particleFlow, dif_pos hg]
  have hspec := Classical.choose_spec hex
  have hbp : blockPath b = fun u => Classical.choose hex (b.t₀ + u) := by
    funext u
    exact hfl _
  rw [hbp]
  obtain ⟨-, hd, hder⟩ := hspec
  have hcont : Continuous (Classical.choose hex) :=
    continuous_iff_continuousAt.2 fun t => (hder t).continuousAt
  refine ⟨hcont.comp (continuous_const.add continuous_id), fun u => hd _, fun u => ?_⟩
  exact HasDerivAt.comp_const_add b.t₀ u (hder (b.t₀ + u))

/-- (EN4) Trigger sets are closed in time (finite union of closed conditions on continuous functions). -/
theorem trigger_set_closed {N : ℕ} (b : PhysicalBlock N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (B : Finset (Fin N)) (cause : EntryCause N) : IsClosed {u | entryTriggered b B u cause} := by
  have hcont := (blockPath_regular b hg).1
  have hc : ∀ x y : Fin N, Continuous fun u => pairDist (blockPath b u) x y := by
    intro x y
    unfold pairDist
    exact ((continuous_fst.comp ((continuous_apply x).comp hcont)).sub
      (continuous_fst.comp ((continuous_apply y).comp hcont))).norm
  have hs : ∀ x y : Fin N, Continuous fun u => pairSpeed (blockPath b u) x y := by
    intro x y
    unfold pairSpeed
    exact ((continuous_snd.comp ((continuous_apply x).comp hcont)).sub
      (continuous_snd.comp ((continuous_apply y).comp hcont))).norm
  cases cause with
  | velocity j =>
    by_cases hj : j ∈ B
    · have : {u | entryTriggered b B u (.velocity j)} = ∅ := by
        ext u
        simp [entryTriggered, hj]
      rw [this]
      exact isClosed_empty
    · have : {u | entryTriggered b B u (.velocity j)} =
          {u | b.C₀*blockH N ≤ ‖(blockPath b u j).2-(blockInitial b j).2‖} := by
        ext u
        simp [entryTriggered, hj]
      rw [this]
      exact isClosed_le continuous_const
        ((continuous_snd.comp ((continuous_apply j).comp hcont)).sub continuous_const).norm
  | encounter i j =>
    by_cases h : i ∈ B ∧ j ∉ B
    · have : {u | entryTriggered b B u (.encounter i j)} =
          {u | pairDist (blockPath b u) i j ≤ groupRadius N} ∩
            {u | pairSpeed (blockPath b u) i j ≤ bumpW b.δ N} := by
        ext u
        simp [entryTriggered, h.1, h.2]
      rw [this]
      exact (isClosed_le (hc i j) continuous_const).inter (isClosed_le (hs i j) continuous_const)
    · have : {u | entryTriggered b B u (.encounter i j)} = ∅ := by
        ext u
        simp only [entryTriggered, mem_setOf_eq, mem_empty_iff_false, iff_false]
        exact fun hh => h ⟨hh.1, hh.2.1⟩
      rw [this]
      exact isClosed_empty

/-- (EN5) First hit of a closed set. -/
theorem exists_first_hit {S : Set ℝ} (hS : IsClosed S) {a c : ℝ} (h : (S ∩ Icc a c).Nonempty) :
    ∃ u ∈ S ∩ Icc a c, ∀ v ∈ Ico a u, v ∉ S := by
  have hC : IsClosed (S ∩ Icc a c) := hS.inter isClosed_Icc
  have hbdd : BddBelow (S ∩ Icc a c) := ⟨a, fun x hx => hx.2.1⟩
  have hmem := hC.csInf_mem h hbdd
  refine ⟨sInf (S ∩ Icc a c), hmem, fun v hv hvS => ?_⟩
  have hvc : v ∈ Icc a c := ⟨hv.1, hv.2.le.trans hmem.2.2⟩
  exact absurd (csInf_le hbdd ⟨hvS, hvc⟩) (not_le.2 hv.2)

end RepulsiveChaos
