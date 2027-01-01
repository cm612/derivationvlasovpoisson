module

public import VPFPChaos.Tracking.A2.DyadicDifferentiation

/-!
# A2: dyadic Calderón–Zygmund decomposition lemmas

Relative to the finite dyadic grid of the box `[-M, M)^3`, we define the good cubes at a
level `lam` and the maximal good cubes.  We prove that every good cube is contained in a
maximal good cube, that maximal good cubes are pairwise disjoint, and that their parent
is not good (hence their average is at most `8 lam`).
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- A level-`n` dyadic cube is good at level `lam` if its `‖Q‖`-average exceeds `lam`. -/
def trkA2_Good (M : ℕ) (lam : ℝ) (Q : Pos → Pos) (n : ℕ) (k : Fin 3 → Fin (2 ^ n)) : Prop :=
  lam * (trkA2_cubeSide M n) ^ 3 < ∫ y in trkA2_dyadicCube M n k, ‖Q y‖

/-- A cube of the finite grid is good. -/
def trkA2_CubeGood {N : ℕ} (M : ℕ) (lam : ℝ) (Q : Pos → Pos) (c : trkA2_Cube N) : Prop :=
  trkA2_Good M lam Q (c.level) c.2

/-- A good cube is maximal if no coarser good cube contains it. -/
def trkA2_IsMaxGood {N : ℕ} (M : ℕ) (lam : ℝ) (Q : Pos → Pos) (c : trkA2_Cube N) : Prop :=
  trkA2_CubeGood M lam Q c ∧
    ∀ d : trkA2_Cube N, trkA2_CubeGood M lam Q d → d.level < c.level →
      ¬ (c.set M ⊆ d.set M)

/-- The finite set of maximal good cubes. -/
noncomputable def trkA2_maxGoodFinset (M : ℕ) {N : ℕ} (lam : ℝ) (Q : Pos → Pos) :
    Finset (trkA2_Cube N) := by
  classical
  exact Finset.univ.filter fun c => trkA2_IsMaxGood M lam Q c

/-- Membership in the maximal good finset. -/
lemma trkA2_mem_maxGoodFinset {M : ℕ} {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {c : trkA2_Cube N} :
    c ∈ trkA2_maxGoodFinset M lam Q ↔ trkA2_IsMaxGood M lam Q c := by
  classical
  simp [trkA2_maxGoodFinset]

/-- Measurability of the set of a cube of type `trkA2_Cube N`. -/
lemma trkA2_Cube_measurable {N : ℕ} (M : ℕ) (c : trkA2_Cube N) :
    MeasurableSet (c.set M) :=
  trkA2_dyadicCube_measurable M (c.level) c.2

/-- Real volume of the set of a cube of type `trkA2_Cube N`. -/
lemma trkA2_Cube_volume_toReal {M : ℕ} (hM : 0 < M) {N : ℕ} (c : trkA2_Cube N) :
    (volume (c.set M)).toReal = (trkA2_cubeSide M c.level) ^ 3 :=
  trkA2_dyadicCube_volume_toReal hM (c.level) c.2

/-- The parent of a cube of positive level. -/
noncomputable def trkA2_Cube.parent {N : ℕ} (c : trkA2_Cube N) (h : 0 < c.level) :
    trkA2_Cube N := by
  rcases c with ⟨⟨n, hnN⟩, k⟩
  cases n with
  | zero => exact absurd h (by simp [trkA2_Cube.level])
  | succ m => exact ⟨⟨m, by omega⟩, trkA2_cubeParent m k⟩

/-- The level of the parent is one less. -/
lemma trkA2_Cube.parent_level {N : ℕ} (c : trkA2_Cube N) (h : 0 < c.level) :
    (c.parent h).level = c.level - 1 := by
  rcases c with ⟨⟨n, hnN⟩, k⟩
  cases n with
  | zero => simp [trkA2_Cube.level] at h
  | succ m => simp [trkA2_Cube.parent, trkA2_Cube.level]

/-- The parent has strictly smaller level. -/
lemma trkA2_Cube.parent_level_lt {N : ℕ} (c : trkA2_Cube N) (h : 0 < c.level) :
    (c.parent h).level < c.level := by
  rw [trkA2_Cube.parent_level]
  omega

/-- A cube is contained in its parent. -/
lemma trkA2_Cube.set_subset_parent {M : ℕ} (hM : 0 < M) {N : ℕ}
    (c : trkA2_Cube N) (h : 0 < c.level) :
    c.set M ⊆ (c.parent h).set M := by
  rcases c with ⟨⟨n, hnN⟩, k⟩
  cases n with
  | zero => simp [trkA2_Cube.level] at h
  | succ m =>
    simpa [trkA2_Cube.parent, trkA2_Cube.set, trkA2_Cube.level] using
      trkA2_dyadicCube_subset_parent (M := M) hM m k

/-- The parent of a maximal good cube is not good. -/
lemma trkA2_maxGood_parent_not_good {M : ℕ} (hM : 0 < M) {N : ℕ} {lam : ℝ}
    {Q : Pos → Pos} {c : trkA2_Cube N} (hc : trkA2_IsMaxGood M lam Q c)
    (hpos : 0 < c.level) :
    ¬ trkA2_CubeGood M lam Q (c.parent hpos) := by
  intro hpg
  exact hc.2 (c.parent hpos) hpg (c.parent_level_lt hpos) (c.set_subset_parent (M := M) hM hpos)

/-- Every good cube is contained in a maximal good cube. -/
lemma trkA2_good_subset_maxGood {M : ℕ} {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {c : trkA2_Cube N} (hc : trkA2_CubeGood M lam Q c) :
    ∃ d : trkA2_Cube N, trkA2_IsMaxGood M lam Q d ∧
      c.set M ⊆ d.set M ∧ d.level ≤ c.level := by
  classical
  let s : Finset (trkA2_Cube N) :=
    Finset.univ.filter fun d => trkA2_CubeGood M lam Q d ∧ c.set M ⊆ d.set M
  have hs : s.Nonempty := ⟨c, by simp [s, hc]⟩
  obtain ⟨d, hds, hdmin⟩ := Finset.exists_min_image s (fun d => d.level) hs
  have hd_good : trkA2_CubeGood M lam Q d := (Finset.mem_filter.mp hds).2.1
  have hd_sub : c.set M ⊆ d.set M := (Finset.mem_filter.mp hds).2.2
  have hdmax : trkA2_IsMaxGood M lam Q d := by
    refine ⟨hd_good, fun e he helt hsub => ?_⟩
    have he_mem : e ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, ?_⟩
      exact hd_sub.trans hsub
    have := hdmin e he_mem
    omega
  refine ⟨d, hdmax, hd_sub, ?_⟩
  have hc_mem : c ∈ s := by simp [s, hc]
  exact hdmin c hc_mem

/-- Two cubes of the same level which share a point are equal. -/
lemma trkA2_Cube_eq_of_same_level_inter {M : ℕ} (hM : 0 < M) {N : ℕ}
    {c d : trkA2_Cube N} (heq : c.level = d.level) {x : Pos}
    (hx : x ∈ c.set M) (hx' : x ∈ d.set M) : c = d := by
  have h1 : c.1 = d.1 := Fin.ext heq
  rcases c with ⟨nc, kc⟩
  rcases d with ⟨nd, kd⟩
  dsimp only [trkA2_Cube.set, trkA2_Cube.level] at heq hx hx' ⊢
  simp only at h1
  subst h1
  have hk : kc = kd := trkA2_dyadicCube_index_unique hM hx hx'
  subst hk
  rfl

/-- Maximal good cubes are pairwise disjoint. -/
lemma trkA2_maxGood_disjoint {M : ℕ} (hM : 0 < M) {N : ℕ} {lam : ℝ} {Q : Pos → Pos}
    {c d : trkA2_Cube N} (hc : trkA2_IsMaxGood M lam Q c)
    (hd : trkA2_IsMaxGood M lam Q d) (hne : c ≠ d) :
    Disjoint (c.set M) (d.set M) := by
  rw [Set.disjoint_left]
  intro x hxc hxd
  rcases le_total c.level d.level with hle | hle
  · have hsub : d.set M ⊆ c.set M := by
      have h := trkA2_dyadicCube_subset_of_inter hM hle ⟨x, hxd, hxc⟩
      simpa [trkA2_Cube.set, trkA2_Cube.level] using h
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hd.2 c hc.1 hlt hsub
    · exact hne (trkA2_Cube_eq_of_same_level_inter hM heq hxc hxd)
  · have hsub : c.set M ⊆ d.set M := by
      have h := trkA2_dyadicCube_subset_of_inter hM hle ⟨x, hxc, hxd⟩
      simpa [trkA2_Cube.set, trkA2_Cube.level] using h
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hc.2 d hd.1 hlt hsub
    · exact hne (trkA2_Cube_eq_of_same_level_inter hM heq.symm hxc hxd)

end VPFPChaos.Tracking.A2
