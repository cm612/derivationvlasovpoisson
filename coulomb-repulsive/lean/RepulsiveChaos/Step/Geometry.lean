module
public import RepulsiveChaos.Likelihood.Outer
public import RepulsiveChaos.Infra.Coarea

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Nominal short-step parameters; d=c₀D, h=c₁d, last step may be shorter. -/
structure StepTuning where
  c₀ : ℝ
  c₁ : ℝ
  sizeC : ℝ

def StepTuning.Valid (s : StepTuning) : Prop :=
  0 < s.c₀ ∧ s.c₀ ≤ 1 ∧ 0 < s.c₁ ∧ s.c₁ ≤ 1 ∧ 0 < s.sizeC

noncomputable def stepSide (s : StepTuning) (N : ℕ) : ℝ := s.c₀*spacingD N
noncomputable def stepLength (s : StepTuning) (N : ℕ) : ℝ := s.c₁*stepSide s N

/-- Time grid formed deterministically, clipping its last point at t. -/
noncomputable def shortTimes (s : StepTuning) (N : ℕ) (t : ℝ) : List ℝ :=
  (List.range (⌈t / stepLength s N⌉₊ + 1)).map
    (fun j => min t ((j:ℝ)*stepLength s N))

def GridCell := Fin 3 → ℤ

/-- Closed cubes; common boundary is an intersection (not a half-open partition). -/
def closedCube (d : ℝ) (c : GridCell) : Set Pos :=
  {x | ∀ k : Fin 3, d*(c k:ℝ) ≤ x k ∧ x k ≤ d*((c k:ℝ)+1)}

def touchesCube {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) (c : GridCell) : Prop :=
  ∃ t ∈ Icc a b, (γ t i).1 ∈ closedCube d c

def usedCube {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (c : GridCell) : Prop := ∃ i, touchesCube γ a b d i c

/-- Graph vertices distinguish labels from touched cubes. A label touches a cube
at any time on the step; touched closed cubes that intersect are joined. -/
def stepEdge {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) :
    (Fin N ⊕ GridCell) → (Fin N ⊕ GridCell) → Prop
  | Sum.inl i, Sum.inr c => touchesCube γ a b d i c
  | Sum.inr c, Sum.inl i => touchesCube γ a b d i c
  | Sum.inr c, Sum.inr c' => usedCube γ a b d c ∧ usedCube γ a b d c' ∧
      ((closedCube d c) ∩ (closedCube d c')).Nonempty
  | Sum.inl _, Sum.inl _ => False

def sameComponent {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N) : Prop :=
  Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) (Sum.inl j)

noncomputable def componentLabels {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (sameComponent γ a b d i)

def componentCubes {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) : Set GridCell :=
  {c | Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) (Sum.inr c)}

noncomputable def componentSize {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) : ℕ :=
  (componentLabels γ a b d i).card + (componentCubes γ a b d i).ncard

noncomputable def largeLabels {N : ℕ} (s : StepTuning)
    (γ : ℝ → Config N) (a b : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter
    (fun i => s.sizeC*logScale N < (componentSize γ a b (stepSide s N) i:ℝ))

def WholeComponents {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j, sameComponent γ a b d i j → j ∈ S

/-! ### C1 helpers: graph symmetry, floor cells, finiteness and separation -/

lemma stepEdge_symm {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) :
    Symmetric (stepEdge γ a b d) := by
  intro x y h
  rcases x with i | c <;> rcases y with j | c'
  · exact h.elim
  · exact h
  · exact h
  · obtain ⟨h1, h2, p, hp1, hp2⟩ := h
    exact ⟨h2, h1, p, hp2, hp1⟩

lemma rtg_symm {α : Type*} {r : α → α → Prop} (hr : Symmetric r) {x y : α}
    (h : Relation.ReflTransGen r x y) : Relation.ReflTransGen r y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr hbc) ih

lemma sameComponent_equiv {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) :
    Equivalence (sameComponent γ a b d) :=
  ⟨fun _ => Relation.ReflTransGen.refl,
    fun h => rtg_symm (stepEdge_symm γ a b d) h,
    fun h1 h2 => h1.trans h2⟩

/-- Floor cell of a point: the grid cell `⌊x/d⌋` containing it. -/
noncomputable def floorCell (d : ℝ) (x : Pos) : GridCell := fun k => ⌊x k / d⌋

lemma mem_closedCube_floorCell {d : ℝ} (hd : 0 < d) (x : Pos) :
    x ∈ closedCube d (floorCell d x) := by
  intro k
  have h1 := Int.floor_le (x k / d)
  have h2 := Int.lt_floor_add_one (x k / d)
  have e : d * (x k / d) = x k := mul_div_cancel₀ _ hd.ne'
  have h1' := mul_le_mul_of_nonneg_left h1 hd.le
  have h2' := mul_le_mul_of_nonneg_left h2.le hd.le
  simp only [floorCell]
  constructor <;> linarith

lemma floorCell_diff_le {d : ℝ} (hd : 0 < d) {x y : Pos} (hxy : ‖x - y‖ < d) (k : Fin 3) :
    |floorCell d x k - floorCell d y k| ≤ 1 := by
  have hk : |x k - y k| < d := by
    have h := PiLp.norm_apply_le (x - y) k
    rw [Real.norm_eq_abs] at h
    simp only [PiLp.sub_apply] at h
    linarith
  rw [abs_lt] at hk
  have hA := Int.floor_le (x k / d)
  have hA' := Int.lt_floor_add_one (x k / d)
  have hB := Int.floor_le (y k / d)
  have hB' := Int.lt_floor_add_one (y k / d)
  have eA : d * (x k / d) = x k := mul_div_cancel₀ _ hd.ne'
  have eB : d * (y k / d) = y k := mul_div_cancel₀ _ hd.ne'
  have mA := mul_le_mul_of_nonneg_left hA hd.le
  have mA' := mul_lt_mul_of_pos_left hA' hd
  have mB := mul_le_mul_of_nonneg_left hB hd.le
  have mB' := mul_lt_mul_of_pos_left hB' hd
  simp only [floorCell]
  rw [abs_le]
  constructor
  · by_contra hc
    push_neg at hc
    have hz : ((⌊x k / d⌋ : ℤ) : ℝ) + 2 ≤ ((⌊y k / d⌋ : ℤ) : ℝ) := by
      exact_mod_cast (show ⌊x k / d⌋ + 2 ≤ ⌊y k / d⌋ by omega)
    have := mul_le_mul_of_nonneg_left hz hd.le
    nlinarith
  · by_contra hc
    push_neg at hc
    have hz : ((⌊y k / d⌋ : ℤ) : ℝ) + 2 ≤ ((⌊x k / d⌋ : ℤ) : ℝ) := by
      exact_mod_cast (show ⌊y k / d⌋ + 2 ≤ ⌊x k / d⌋ by omega)
    have := mul_le_mul_of_nonneg_left hz hd.le
    nlinarith

lemma cubes_inter_of_close {d : ℝ} (hd : 0 < d) {x y : Pos} (hxy : ‖x - y‖ < d) :
    (closedCube d (floorCell d x) ∩ closedCube d (floorCell d y)).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun k => d * ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ)), ?_, ?_⟩
  · intro k
    have hk := floorCell_diff_le hd hxy k
    rw [abs_le] at hk
    simp only [PiLp.toLp_apply]
    have h1 : floorCell d x k ≤ max (floorCell d x k) (floorCell d y k) := le_max_left _ _
    have h2 : max (floorCell d x k) (floorCell d y k) ≤ floorCell d x k + 1 := by
      rcases le_total (floorCell d x k) (floorCell d y k) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have h1' : ((floorCell d x k : ℤ) : ℝ) ≤ ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) ≤ ((floorCell d x k : ℤ) : ℝ) + 1 := by
      exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h1' hd.le
    have := mul_le_mul_of_nonneg_left h2' hd.le
    constructor <;> nlinarith
  · intro k
    have hk := floorCell_diff_le hd hxy k
    rw [abs_le] at hk
    simp only [PiLp.toLp_apply]
    have h1 : floorCell d y k ≤ max (floorCell d x k) (floorCell d y k) := le_max_right _ _
    have h2 : max (floorCell d x k) (floorCell d y k) ≤ floorCell d y k + 1 := by
      rcases le_total (floorCell d x k) (floorCell d y k) with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have h1' : ((floorCell d y k : ℤ) : ℝ) ≤ ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((max (floorCell d x k) (floorCell d y k) : ℤ) : ℝ) ≤ ((floorCell d y k : ℤ) : ℝ) + 1 := by
      exact_mod_cast h2
    have := mul_le_mul_of_nonneg_left h1' hd.le
    have := mul_le_mul_of_nonneg_left h2' hd.le
    constructor <;> nlinarith

lemma config_coord_bound {N : ℕ} (γ : ℝ → Config N) {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) :
    ∃ M : ℝ, ∀ i : Fin N, ∀ t ∈ Icc a b, ‖(γ t i).1‖ ≤ M := by
  have h : ∀ i : Fin N, ∃ M : ℝ, ∀ t ∈ Icc a b, ‖(γ t i).1‖ ≤ M := by
    intro i
    have hc : ContinuousOn (fun t => (γ t i).1) (Icc a b) :=
      continuous_fst.comp_continuousOn ((continuous_apply i).comp_continuousOn hγ)
    exact (isCompact_Icc.exists_bound_of_continuousOn hc).imp fun M hM t ht => hM t ht
  choose Mf hMf using h
  refine ⟨∑ i, |Mf i|, fun i t ht => (hMf i t ht).trans ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (Mf j)) (Finset.mem_univ i))

lemma usedCube_finite {N : ℕ} (γ : ℝ → Config N) {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    {d : ℝ} (hd : 0 < d) :
    ({c | usedCube γ a b d c} : Set GridCell).Finite := by
  obtain ⟨M, hM⟩ := config_coord_bound γ hγ
  refine (Set.Finite.pi (t := fun _ : Fin 3 => Set.Icc (⌊-M / d⌋ - 1) ⌈M / d⌉)
    (fun _ => Set.finite_Icc _ _)).subset ?_
  rintro c ⟨i, t, ht, hx⟩
  intro k _
  have hbd : ∀ k : Fin 3, |(γ t i).1 k| ≤ M := fun k => by
    have h := PiLp.norm_apply_le (γ t i).1 k
    rw [Real.norm_eq_abs] at h
    exact h.trans (hM i t ht)
  have hcell : ∀ k : Fin 3, (c k : ℝ) * d ≤ (γ t i).1 k ∧ (γ t i).1 k ≤ ((c k : ℝ) + 1) * d := by
    intro k
    have := hx k
    simp only [closedCube, Set.mem_setOf_eq] at this
    exact ⟨by linarith [this.1], by nlinarith [this.2]⟩
  refine ⟨?_, ?_⟩
  · show ⌊-M / d⌋ - 1 ≤ c k
    have h1 := (hcell k).2
    have h2 := abs_le.1 (hbd k)
    have h3 : -M / d - 1 ≤ (c k : ℝ) := by
      rw [div_sub_one hd.ne', div_le_iff₀ hd]
      nlinarith [h2.1, h1]
    have h4 := Int.floor_le (-M / d)
    have h5 : ((⌊-M / d⌋ - 1 : ℤ) : ℝ) ≤ (c k : ℝ) := by
      push_cast; linarith
    exact_mod_cast h5
  · show c k ≤ ⌈M / d⌉
    have h1 := (hcell k).1
    have h2 := abs_le.1 (hbd k)
    have h3 : (c k : ℝ) ≤ M / d := by
      rw [le_div_iff₀ hd]; nlinarith [h2.2, h1]
    have h4 := Int.le_ceil (M / d)
    have h5 : (c k : ℝ) ≤ ((⌈M / d⌉ : ℤ) : ℝ) := le_trans h3 h4
    exact_mod_cast h5

lemma reach_used {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i : Fin N) :
    ∀ y, Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) y →
      ∀ c, y = Sum.inr c → usedCube γ a b d c := by
  intro y h
  induction h with
  | refl => intro c hc; cases hc
  | @tail y' z _ hbc _ =>
    intro c hc
    subst hc
    rcases y' with j | c'
    · exact ⟨j, hbc⟩
    · exact hbc.2.1

lemma componentCubes_finite {N : ℕ} (γ : ℝ → Config N) {a b : ℝ} (hγ : ContinuousOn γ (Icc a b))
    {d : ℝ} (hd : 0 < d) (i : Fin N) : (componentCubes γ a b d i).Finite := by
  refine (usedCube_finite γ hγ hd).subset ?_
  intro c hc
  exact reach_used γ a b d i (Sum.inr c) hc c rfl

lemma componentSize_pos {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i : Fin N) :
    1 ≤ componentSize γ a b d i := by
  unfold componentSize
  have hi : i ∈ componentLabels γ a b d i := by
    unfold componentLabels
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hpos : 0 < (componentLabels γ a b d i).card := Finset.card_pos.2 ⟨i, hi⟩
  omega

lemma separation_of_not_same {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (hd : 0 < d)
    (i j : Fin N) (hij : ¬ sameComponent γ a b d i j) (t : ℝ) (ht : t ∈ Icc a b) :
    d ≤ ‖(γ t i).1 - (γ t j).1‖ := by
  by_contra hlt
  push_neg at hlt
  apply hij
  have hi : touchesCube γ a b d i (floorCell d (γ t i).1) := ⟨t, ht, mem_closedCube_floorCell hd _⟩
  have hj : touchesCube γ a b d j (floorCell d (γ t j).1) := ⟨t, ht, mem_closedCube_floorCell hd _⟩
  have hdiff : ‖(γ t i).1 - (γ t j).1‖ < d := hlt
  have hne := cubes_inter_of_close hd hdiff
  have hu : usedCube γ a b d (floorCell d (γ t i).1) := ⟨i, hi⟩
  have hv : usedCube γ a b d (floorCell d (γ t j).1) := ⟨j, hj⟩
  unfold sameComponent
  refine Relation.ReflTransGen.head (b := Sum.inr (floorCell d (γ t i).1)) hi ?_
  refine Relation.ReflTransGen.head (b := Sum.inr (floorCell d (γ t j).1)) ⟨hu, hv, hne⟩ ?_
  exact Relation.ReflTransGen.single hj

/-! ### C1 distance helpers: king adjacency of cells, ℓ∞ cell distance, counting -/

/-- Adjacency of grid cells inside a set `S`: both in `S` and their closed cubes meet. -/
abbrev cellAdj (d : ℝ) (S : Set GridCell) (x y : GridCell) : Prop :=
  x ∈ S ∧ y ∈ S ∧ (closedCube d x ∩ closedCube d y).Nonempty

lemma cellAdj_symm (d : ℝ) (S : Set GridCell) : Symmetric (cellAdj d S) := by
  rintro x y ⟨hx, hy, p, hp1, hp2⟩
  exact ⟨hy, hx, p, hp2, hp1⟩

lemma adj_coord {d : ℝ} (hd : 0 < d) {x y : GridCell}
    (hne : (closedCube d x ∩ closedCube d y).Nonempty) (k : Fin 3) :
    |x k - y k| ≤ 1 := by
  obtain ⟨p, hp1, hp2⟩ := hne
  have h1 : d * (x k : ℝ) ≤ p k ∧ p k ≤ d * ((x k : ℝ) + 1) := hp1 k
  have h2 : d * (y k : ℝ) ≤ p k ∧ p k ≤ d * ((y k : ℝ) + 1) := hp2 k
  have e1 : (x k : ℝ) ≤ y k + 1 := le_of_mul_le_mul_left (h1.1.trans h2.2) hd
  have e2 : (y k : ℝ) ≤ x k + 1 := le_of_mul_le_mul_left (h2.1.trans h1.2) hd
  have f1 : x k ≤ y k + 1 := by exact_mod_cast e1
  have f2 : y k ≤ x k + 1 := by exact_mod_cast e2
  rw [abs_le]
  constructor <;> omega

/-- ℓ∞ distance between grid cells. -/
def distInf (c c' : GridCell) : ℤ := max |c 0 - c' 0| (max |c 1 - c' 1| |c 2 - c' 2|)

lemma distInf_ge (c c' : GridCell) (k : Fin 3) : |c k - c' k| ≤ distInf c c' := by
  fin_cases k
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma distInf_nonneg (c c' : GridCell) : 0 ≤ distInf c c' :=
  (abs_nonneg _).trans (distInf_ge c c' 0)

lemma distInf_self (c : GridCell) : distInf c c = 0 := by
  simp [distInf]

lemma distInf_step (c x y : GridCell) (h : ∀ k, |x k - y k| ≤ 1) :
    distInf c y ≤ distInf c x + 1 := by
  have hk : ∀ k : Fin 3, |c k - y k| ≤ distInf c x + 1 := fun k => by
    have h1 := abs_sub_le (c k) (x k) (y k)
    have h2 := distInf_ge c x k
    have h3 := h k
    linarith
  exact max_le (hk 0) (max_le (hk 1) (hk 2))

/-- Discrete intermediate values: a chain of adjacent cells from `c0` attains every
ℓ∞ distance from `c0` up to the distance of its endpoint. -/
lemma reach_values {S : Set GridCell} {d : ℝ} (hd : 0 < d) {c0 : GridCell} (hc0 : c0 ∈ S)
    {x : GridCell} (h : Relation.ReflTransGen (cellAdj d S) c0 x) :
    ∀ m : ℕ, (m : ℤ) ≤ distInf c0 x → ∃ e ∈ S, distInf c0 e = m := by
  induction h with
  | refl =>
    intro m hm
    refine ⟨c0, hc0, ?_⟩
    rw [distInf_self] at hm
    have hm0 : m = 0 := by omega
    rw [distInf_self, hm0]
    simp
  | @tail y z _ hyz ih =>
    intro m hm
    have hstep := distInf_step c0 y z (fun k => adj_coord hd hyz.2.2 k)
    by_cases hmy : (m : ℤ) ≤ distInf c0 y
    · exact ih m hmy
    · refine ⟨z, hyz.2.1, ?_⟩
      have : (m : ℤ) = distInf c0 z := by omega
      exact this.symm

lemma card_ge_of_reach {S : Set GridCell} (hS : S.Finite) {d : ℝ} (hd : 0 < d)
    {c0 x : GridCell} (hc0 : c0 ∈ S) (h : Relation.ReflTransGen (cellAdj d S) c0 x) :
    distInf c0 x + 1 ≤ (S.ncard : ℤ) := by
  have hv := reach_values hd hc0 h
  have hF : ∀ m : ℕ, ∃ e : GridCell, (m : ℤ) ≤ distInf c0 x → e ∈ S ∧ distInf c0 e = m := by
    intro m
    by_cases hm : (m : ℤ) ≤ distInf c0 x
    · obtain ⟨e, he, hde⟩ := hv m hm
      exact ⟨e, fun _ => ⟨he, hde⟩⟩
    · exact ⟨c0, fun h' => absurd h' hm⟩
  choose F hFs using hF
  have hD0 := distInf_nonneg c0 x
  have hcard : (Finset.range ((distInf c0 x).toNat + 1)).card ≤ hS.toFinset.card := by
    refine Finset.card_le_card_of_injOn F ?_ ?_
    · intro m hm
      have hm0 := Finset.mem_range.1 (Finset.mem_coe.1 hm)
      have hm' : (m : ℤ) ≤ distInf c0 x := by omega
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact (hFs m hm').1
    · intro m hm m' hm' heq
      have hm0 := Finset.mem_range.1 (Finset.mem_coe.1 hm)
      have hm0' := Finset.mem_range.1 (Finset.mem_coe.1 hm')
      have hm1 : (m : ℤ) ≤ distInf c0 x := by omega
      have hm2 : (m' : ℤ) ≤ distInf c0 x := by omega
      have e1 := (hFs m hm1).2
      have e2 := (hFs m' hm2).2
      rw [heq] at e1
      have : (m : ℤ) = m' := by rw [← e1, e2]
      exact_mod_cast this
  rw [Finset.card_range] at hcard
  rw [Set.ncard_eq_toFinset_card S hS]
  have hc : (((distInf c0 x).toNat : ℕ) : ℤ) = distInf c0 x := Int.toNat_of_nonneg hD0
  omega

lemma norm_le_of_coords (v : Pos) {B : ℝ} (hB : 0 ≤ B) (h : ∀ k : Fin 3, |v k| ≤ B) :
    ‖v‖ ≤ 2 * B := by
  have hsq : ‖v‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2 := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_three] at hsq
  have hk : ∀ k : Fin 3, ‖v k‖ ^ 2 ≤ B ^ 2 := fun k => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  nlinarith [norm_nonneg v]

lemma touch_mem {N : ℕ} {γ : ℝ → Config N} {a b d : ℝ} {i k : Fin N}
    (hik : sameComponent γ a b d i k) {r : ℝ} (hr : r ∈ Icc a b) (c : GridCell)
    (hc : (γ r k).1 ∈ closedCube d c) : c ∈ componentCubes γ a b d i :=
  Relation.ReflTransGen.tail hik (show stepEdge γ a b d (Sum.inl k) (Sum.inr c) from ⟨r, hr, hc⟩)

/-- Chains along one label's trajectory: the floor cells at two times are adjacent-connected. -/
lemma traj_reach_le_S {N : ℕ} {γ : ℝ → Config N} {a b d : ℝ} (S : Set GridCell) (hd : 0 < d)
    (hγ : ContinuousOn γ (Icc a b)) {k : Fin N} (hS : ∀ r ∈ Icc a b, floorCell d (γ r k).1 ∈ S)
    {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) (hss : s ≤ s') :
    Relation.ReflTransGen (cellAdj d S)
      (floorCell d (γ s k).1) (floorCell d (γ s' k).1) := by
  have hcont : ContinuousOn (fun r => (γ r k).1) (Icc a b) :=
    continuous_fst.comp_continuousOn ((continuous_apply k).comp_continuousOn hγ)
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) d hd
  set L := s' - s with hL
  have hL0 : 0 ≤ L := by rw [hL]; linarith
  set M : ℕ := ⌈L / δ⌉₊ + 1 with hM
  have hMpos : (0 : ℝ) < M := by
    have : (0 : ℝ) < ((⌈L / δ⌉₊ : ℕ) : ℝ) + 1 := by positivity
    rw [hM]; push_cast; exact this
  have hMcast : (M : ℝ) = ((⌈L / δ⌉₊ : ℕ) : ℝ) + 1 := by rw [hM]; push_cast; ring
  have hstep : L / M < δ := by
    rw [div_lt_iff₀ hMpos]
    have h1 : L / δ ≤ ((⌈L / δ⌉₊ : ℕ) : ℝ) := Nat.le_ceil (L / δ)
    have h2 : L / δ < (M : ℝ) := by linarith
    have := (div_lt_iff₀ hδ).1 h2
    linarith
  set r : ℕ → ℝ := fun m => s + L * m / M with hr
  have hr_mem : ∀ m : ℕ, m ≤ M → r m ∈ Icc a b := by
    intro m hm
    have hm' : (m : ℝ) ≤ M := by exact_mod_cast hm
    have h0 : 0 ≤ L * m / M := by positivity
    have h1 : L * m / M ≤ L := by
      rw [div_le_iff₀ hMpos]; nlinarith
    constructor
    · simp only [hr]; linarith [hs.1]
    · simp only [hr]; linarith [hs'.2]
  have hdist : ∀ m : ℕ, m + 1 ≤ M → ‖(γ (r m) k).1 - (γ (r (m + 1)) k).1‖ < d := by
    intro m hm
    have hdiff : |r m - r (m + 1)| < δ := by
      have e : r (m + 1) - r m = L / M := by
        simp only [hr]; push_cast; field_simp; ring
      rw [abs_sub_comm, abs_of_nonneg (by linarith [e, show (0:ℝ) ≤ L / M by positivity])]
      rw [← e] at hstep
      linarith [e, hstep]
    have hp := hδP (r m) (hr_mem m (by omega)) (r (m + 1)) (hr_mem (m + 1) hm)
      (by rw [Real.dist_eq]; exact hdiff)
    rw [dist_eq_norm] at hp
    exact hp
  have key : ∀ m : ℕ, m ≤ M → Relation.ReflTransGen (cellAdj d S)
      (floorCell d (γ s k).1) (floorCell d (γ (r m) k).1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have e0 : r 0 = s := by simp [hr]
      rw [e0]
    | succ m ih =>
      intro hm
      exact Relation.ReflTransGen.tail (ih (by omega))
        ⟨hS _ (hr_mem m (by omega)), hS _ (hr_mem (m + 1) hm),
          cubes_inter_of_close hd (hdist m hm)⟩
  have hrM : r M = s' := by
    simp only [hr]
    have : (M : ℝ) ≠ 0 := hMpos.ne'
    field_simp
    rw [hL]; ring
  have := key M le_rfl
  rwa [hrM] at this

lemma traj_reach_S {N : ℕ} {γ : ℝ → Config N} {a b d : ℝ} (S : Set GridCell) (hd : 0 < d)
    (hγ : ContinuousOn γ (Icc a b)) {k : Fin N} (hS : ∀ r ∈ Icc a b, floorCell d (γ r k).1 ∈ S)
    {s s' : ℝ} (hs : s ∈ Icc a b) (hs' : s' ∈ Icc a b) :
    Relation.ReflTransGen (cellAdj d S) (floorCell d (γ s k).1) (floorCell d (γ s' k).1) := by
  rcases le_total s s' with h | h
  · exact traj_reach_le_S S hd hγ hS hs hs' h
  · exact rtg_symm (cellAdj_symm d S) (traj_reach_le_S S hd hγ hS hs' hs h)

lemma coord_diff_le {d : ℝ} (hd : 0 < d) {p q : Pos} {c c' : GridCell}
    (hp : p ∈ closedCube d c) (hq : q ∈ closedCube d c') (k : Fin 3) :
    |p k - q k| ≤ (((distInf c c' : ℤ) : ℝ) + 1) * d := by
  have hD := distInf_ge c c' k
  have h1 : c k - c' k ≤ distInf c c' := le_trans (le_abs_self _) hD
  have h2 : -(c k - c' k) ≤ distInf c c' := le_trans (neg_le_abs _) hD
  have h1' : ((c k : ℤ) : ℝ) - ((c' k : ℤ) : ℝ) ≤ ((distInf c c' : ℤ) : ℝ) := by
    exact_mod_cast h1
  have h2' : -(((c k : ℤ) : ℝ) - ((c' k : ℤ) : ℝ)) ≤ ((distInf c c' : ℤ) : ℝ) := by
    exact_mod_cast h2
  obtain ⟨hp1, hp2⟩ := hp k
  obtain ⟨hq1, hq2⟩ := hq k
  have e1 := mul_le_mul_of_nonneg_left h1' hd.le
  have e2 := mul_le_mul_of_nonneg_left h2' hd.le
  rw [abs_le]
  constructor <;> nlinarith

lemma component_reach {N : ℕ} {γ : ℝ → Config N} {a b d : ℝ} (hd : 0 < d)
    (hγ : ContinuousOn γ (Icc a b)) {i : Fin N} {t : ℝ} (ht : t ∈ Icc a b)
    (y : Fin N ⊕ GridCell) (h : Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) y) :
    (∀ k : Fin N, y = Sum.inl k → ∀ u ∈ Icc a b,
      Relation.ReflTransGen (cellAdj d (componentCubes γ a b d i))
        (floorCell d (γ t i).1) (floorCell d (γ u k).1)) ∧
    (∀ c : GridCell, y = Sum.inr c →
      Relation.ReflTransGen (cellAdj d (componentCubes γ a b d i)) (floorCell d (γ t i).1) c) := by
  induction h with
  | refl =>
    have hii : sameComponent γ a b d i i := Relation.ReflTransGen.refl
    refine ⟨fun k hk u hu => ?_, fun c hc => (by cases hc)⟩
    have hkk : i = k := Sum.inl.inj hk
    rw [← hkk]
    exact traj_reach_S (componentCubes γ a b d i) hd hγ
      (fun r hr => touch_mem hii hr _ (mem_closedCube_floorCell hd _)) ht hu
  | @tail y z hy hyz ih =>
    have hz : Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) z :=
      Relation.ReflTransGen.tail hy hyz
    rcases y with j | c' <;> rcases z with k | c''
    · exact hyz.elim
    · have hj : sameComponent γ a b d i j := hy
      obtain ⟨r, hr, hcr⟩ := hyz
      have hfS : floorCell d (γ r j).1 ∈ componentCubes γ a b d i :=
        touch_mem hj hr _ (mem_closedCube_floorCell hd _)
      have hcS : c'' ∈ componentCubes γ a b d i := hz
      refine ⟨fun k hk => (by cases hk), fun c hc => ?_⟩
      have hcc : c'' = c := Sum.inr.inj hc
      rw [← hcc]
      exact (ih.1 j rfl r hr).tail ⟨hfS, hcS, (γ r j).1, mem_closedCube_floorCell hd _, hcr⟩
    · obtain ⟨r, hr, hcr⟩ := hyz
      have hk : sameComponent γ a b d i k := hz
      have hfS : floorCell d (γ r k).1 ∈ componentCubes γ a b d i :=
        touch_mem hk hr _ (mem_closedCube_floorCell hd _)
      have hc'S : c' ∈ componentCubes γ a b d i := hy
      have hstep := (ih.2 c' rfl).tail ⟨hc'S, hfS, (γ r k).1, hcr, mem_closedCube_floorCell hd _⟩
      refine ⟨fun k' hk' u hu => ?_, fun c hc => (by cases hc)⟩
      have hkk : k = k' := Sum.inl.inj hk'
      rw [← hkk]
      exact hstep.trans (traj_reach_S (componentCubes γ a b d i) hd hγ
        (fun r' hr' => touch_mem hk hr' _ (mem_closedCube_floorCell hd _)) hr hu)
    · obtain ⟨-, -, p, hp1, hp2⟩ := hyz
      have hc'S : c' ∈ componentCubes γ a b d i := hy
      have hcS : c'' ∈ componentCubes γ a b d i := hz
      refine ⟨fun k hk => (by cases hk), fun c hc => ?_⟩
      have hcc : c'' = c := Sum.inr.inj hc
      rw [← hcc]
      exact (ih.2 c' rfl).tail ⟨hc'S, hcS, p, hp1, hp2⟩

lemma component_dist_bound {N : ℕ} {γ : ℝ → Config N} {a b d : ℝ} (hd : 0 < d)
    (hγ : ContinuousOn γ (Icc a b)) {i j : Fin N} (hij : sameComponent γ a b d i j)
    {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖(γ t i).1 - (γ u j).1‖ ≤ 4 * d * (componentSize γ a b d i : ℝ) := by
  have hii : sameComponent γ a b d i i := Relation.ReflTransGen.refl
  have hc0 : floorCell d (γ t i).1 ∈ componentCubes γ a b d i :=
    touch_mem hii ht _ (mem_closedCube_floorCell hd _)
  have hreach := (component_reach hd hγ ht (Sum.inl j) hij).1 j rfl u hu
  have hcard := card_ge_of_reach (componentCubes_finite γ hγ hd i) hd hc0 hreach
  have hsz : (componentCubes γ a b d i).ncard ≤ componentSize γ a b d i := by
    unfold componentSize; omega
  have hcardZ : distInf (floorCell d (γ t i).1) (floorCell d (γ u j).1) + 1
      ≤ ((componentSize γ a b d i : ℕ) : ℤ) := by omega
  have hcardR : ((distInf (floorCell d (γ t i).1) (floorCell d (γ u j).1) : ℤ) : ℝ) + 1
      ≤ (componentSize γ a b d i : ℝ) := by
    exact_mod_cast hcardZ
  have hcoord : ∀ k : Fin 3, |(γ t i).1 k - (γ u j).1 k| ≤ (componentSize γ a b d i : ℝ) * d :=
    fun k => (coord_diff_le hd (mem_closedCube_floorCell hd (γ t i).1)
      (mem_closedCube_floorCell hd (γ u j).1) k).trans (mul_le_mul_of_nonneg_right hcardR hd.le)
  have hnorm := norm_le_of_coords ((γ t i).1 - (γ u j).1) (B := (componentSize γ a b d i : ℝ) * d)
    (mul_nonneg (Nat.cast_nonneg _) hd.le) (fun k => by rw [PiLp.sub_apply]; exact hcoord k)
  have hpos : (0 : ℝ) ≤ (componentSize γ a b d i : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd.le
  linarith

/-- C1: graph is finite on the touched vertices for each continuous path on
a compact step, connected components partition labels; distinct components
remain separated. ncard is not used before finiteness has been shown. -/
theorem component_geometry {N : ℕ} (γ : ℝ → Config N)
    (a b d : ℝ) (ha : a ≤ b) (hd : 0 < d) (hγ : ContinuousOn γ (Icc a b)) :
    ({c | usedCube γ a b d c} : Set GridCell).Finite ∧
    (∀ i, (componentCubes γ a b d i).Finite ∧ 1 ≤ componentSize γ a b d i) ∧
    Equivalence (sameComponent γ a b d) ∧
    (∀ i j, ¬ sameComponent γ a b d i j → ∀ t ∈ Icc a b,
      d ≤ ‖(γ t i).1-(γ t j).1‖) ∧
    (∀ i j, sameComponent γ a b d i j → ∀ t u, t ∈ Icc a b → u ∈ Icc a b →
      ‖(γ t i).1-(γ u j).1‖ ≤
        4*d*(componentSize γ a b d i:ℝ)) := by
  exact ⟨usedCube_finite γ hγ hd, fun i => ⟨componentCubes_finite γ hγ hd i, componentSize_pos γ a b d i⟩,
    sameComponent_equiv γ a b d, fun i j hij t ht => separation_of_not_same γ a b d hd i j hij t ht,
    fun i j hij t u ht hu => component_dist_bound hd hγ hij ht hu⟩

/-- C1/F5: label component relation and size are measurable as the physical
paths vary with the initial marks, at each deterministic pair of step endpoints. -/
theorem physical_component_measurable {N : ℕ} (hN : 1 ≤ N) (δ σ a b d : ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1) (ha : a ≤ b) (hd : 0 < d) :
    (∀ i j : Fin N, MeasurableSet
      {Z : Config N | sameComponent (fun t => particleFlow δ σ t Z) a b d i j}) ∧
    (∀ i : Fin N, Measurable (fun Z : Config N =>
      componentSize (fun t => particleFlow δ σ t Z) a b d i)) := by
  sorry

noncomputable def exteriorStepRow {N : ℕ} (χ : ℝ → ℝ) (δ σ d : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (J : Finset (Fin N))
    (i : Fin N) : Pos :=
  ∑ j ∈ J.filter (fun j => j ≠ i),
    (forceRow δ σ f t Z i j -
      charge N • radialForce χ (coreForce (coreRadius δ N) σ) (d/4)
        ((Z i).1-(Z j).1))

/-- C4: exterior instantaneous partial rows on fixed source list.
The proof constructs the O(p) separated bad target balls, then square bound.
P1/P5, F4 and S3. -/
theorem exterior_step_test (δ σ T pad Cdata cdata a c₀ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        (∀ i, ‖exteriorStepRow χ δ σ (c₀*spacingD N) f t Z J i‖ ≤
          C*logScale N^K*likelihoodScale δ N*spacingD N) ∧
        (∑ i, ‖exteriorStepRow χ δ σ (c₀*spacingD N) f t Z J i‖^2) ≤
          C*logScale N^K*N*(spacingD N)^2 ∧
        ∀ i, (∑ j ∈ J.filter (fun j => j ≠ i),
          charge N*‖coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1) -
            radialForce χ (coreForce (coreRadius δ N) σ) (c₀*spacingD N/4)
              ((Z i).1-(Z j).1)‖) ≤ C := by
  sorry

/-- C5: cube-shape product estimate for all disjoint connected occupied sets.
This is the deterministic combinatorial family of shapes, not actual selected
particle paths. Cardinality count and speed sum are separate inequalities. -/
def CubeConnected (d : ℝ) (S : Finset GridCell) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, Relation.ReflTransGen
    (fun x y => x ∈ S ∧ y ∈ S ∧ ((closedCube d x) ∩ (closedCube d y)).Nonempty) c c'

def inCubes (d : ℝ) (S : Finset GridCell) (x : Pos) : Prop :=
  ∃ c ∈ S, x ∈ closedCube d c

noncomputable def occupiedLabels {N : ℕ} (d : ℝ) (S : Finset GridCell)
    (Z : Config N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => inCubes d S (Z i).1)

/-- C5: choose c₀ after η, before the confidence, f and N. Cube families
are finite and disjoint and each set contains an anchor mark. -/
theorem cube_shape_test (δ T pad Cdata cdata η : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hη : 0 < η) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧
    ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G, ∀ m : ℕ, ∀ cells : Fin m → Finset GridCell,
        (∀ l, CubeConnected (c₀*spacingD N) (cells l) ∧
          (occupiedLabels (c₀*spacingD N) (cells l) Z).Nonempty) →
        (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) →
        let n := ∑ l, (cells l).card
        let S := Finset.univ.filter (fun i : Fin N =>
          ∃ l : Fin m, inCubes (c₀*spacingD N) (cells l) (Z i).1)
        (S.card:ℝ) ≤ η*n + C*(m*logScale N+a*likelihoodScale δ N) ∧
        (∑ i ∈ S, ‖(Z i).2‖) ≤ C*(n+m*logScale N+a*likelihoodScale δ N) := by
  sorry

end RepulsiveChaos
