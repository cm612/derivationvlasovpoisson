module

public import CoulombCutoff.Long.S6Visits.Parameters
public import CoulombCutoff.Long.S1Intro.FluctDefs
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S6Visits.KinematicsAux

/-!
# Cylinder tests and absence of repetition (rev3 §6.1)

Realises the geometric comparison of the proof of Theorem 3 (rev3 L2046-2087; node B.6.3,
R3.6.3): the number `C_I` of encounters in a closed interval `I = [a, b]` of length at most `2 h₀`
is squeezed between two sums of cylinder indicators evaluated on the actual configuration at the
starts of the subintervals of length `H`.

Definitions (all on actual phase-space points; `y = x - x'`, `u = v - v'`):
* `cylS z z' = s_* = -y·u/|u|²`, `cylB C₂ H η ε u = b(u) = C₂ (H η + ε η/|u|)/|u|`;
* `cylinderTest σ C₁ C₂ H η ε l z z'`: `|u| ≥ C₁ η`, `|y + s_* u| ≤ ε + σ C₂ H η` and
  `-σ b(u) ≤ s_* ≤ l + σ b(u)`. `σ = 1` is the upper test ("enlarged", "`ε + C₂Hη`"), `σ = -1` the
  lower test ("shortened", "`ε - C₂Hη`", an empty set when `l < 2 b(u)`: "allowing an empty
  interval");
* `endpointTest ε`: `|y| ≤ ε` ("the two tests of distance `≤ ε` at the endpoints of `I`");
* `slowTest C₁ C₃ η ε`: `|y| ≤ C₃ ε`, `|u| < C₁ η` ("the test `|y| ≤ Cε`, `|u| < C₁η` at each
  start");
* `pairTestCount P Z`: the number of pairs `i < j` with `P (Z i) (Z j)`;
* `partitionStart a H k = a + kH`, `partitionLen a b H k = min(H, b - a - kH)`, `K = ⌈(b-a)/H⌉₊`:
  `I` is divided into intervals of length `H`, "shortening the last".

`cylinder_tests`: on the event of `eq:max` (with any constant `C_*`), for `N` large, all closed `I`
of length at most `2 h₀` and the partition of `I`:
`∑_k #(lower tests at t_k) ≤ C_I ≤ ∑_k #(upper tests) + #(endpoint tests at a and b) +
∑_k #(slow tests)`; the left inequality is "each lower test gives an actual visit at its predicted
time ... no repetition" (a pair is counted by at most one lower test, so the sum is at most `C_I`).

Reading of the printed constants: `h₀` depends only on a bound `G` for `‖∇E‖_∞` (chosen before
everything else, as in `VisitsStatement`); `C₁, C₂, C₃` ("`C₁` large", "`C₂` large", "`C`" of the
slow test) and the threshold `N₀` depend on the data and on the constant `C_*` of `eq:max`
(the paper's `O_D`), and are chosen before the solution, `N`, `K_ε`, `Φ` ("all constants in this
argument can be chosen before testing the product measures"). The statement is deterministic on
the event `eq:max`; the probability enters only through `eq:max`.

Differs from the paper: "`N` large" is an explicit threshold `N₀`; the paper's "velocity varies by
`O_D(η)` on this interval" and similar are not separate claims but consequences used inside the
proof of this comparison.

Proof status: `cylinder_tests` is proved from the per-pair statement `cylinder_pair_kinematics`
by counting (`cylComb_sum_ncard_le`, `cylComb_ncard_union_le`); `cylinder_pair_kinematics` is
proved in `KinematicsAux.lean` (abstract kinematics of a pair, `cylKin_lower_visit`,
`cylKin_no_repeat`, `cylKin_encounter`, and their hypotheses `cylKin_instance` on `eq:max`), with
`h₀ = 1/(8(|G| + 1))`, `A = 6|C_*| + 2|C_E| + 1` (`C_E` the field bound of `vp_bounds_long`),
`C₁ = 12A + 7`, `C₂ = 12A + 1`, `C₃ = 1 + C₁ + 2A`, `N₀ = 0`.

Main declarations: `cylS`, `cylB`, `cylinderTest`, `endpointTest`, `slowTest`, `pairTestCount`,
`partitionStart`, `partitionLen`, `cylinder_pair_kinematics`, `cylinder_tests`.
-/

@[expose] public section

namespace CoulombCutoff

/-- `s_* = -y·u/|u|²`, `y = x - x'`, `u = v - v'` (rev3 L2056; B.6.3). -/
noncomputable def cylS (z z' : Phase) : ℝ :=
  -inner ℝ (z.1 - z'.1) (z.2 - z'.2) / ‖z.2 - z'.2‖ ^ 2

/-- `b(u) = C₂ (H η + ε η/|u|)/|u|` (rev3 L2057; B.6.3). -/
noncomputable def cylB (C₂ H η ε : ℝ) (u : Pos) : ℝ :=
  C₂ * (H * η + ε * η / ‖u‖) / ‖u‖

/-- The cylinder test of rev3 L2058-2062 (B.6.3); `σ = 1` upper, `σ = -1` lower; `l` is the length
of the subinterval. -/
def cylinderTest (σ C₁ C₂ H η ε l : ℝ) (z z' : Phase) : Prop :=
  C₁ * η ≤ ‖z.2 - z'.2‖ ∧
  ‖(z.1 - z'.1) + cylS z z' • (z.2 - z'.2)‖ ≤ ε + σ * (C₂ * H * η) ∧
  -(σ * cylB C₂ H η ε (z.2 - z'.2)) ≤ cylS z z' ∧
  cylS z z' ≤ l + σ * cylB C₂ H η ε (z.2 - z'.2)

/-- The endpoint test `|y| ≤ ε` (rev3 L2064-2065; B.6.3). -/
def endpointTest (ε : ℝ) (z z' : Phase) : Prop := ‖z.1 - z'.1‖ ≤ ε

/-- The slow test `|y| ≤ C₃ ε`, `|u| < C₁ η` (rev3 L2065-2066; B.6.3). -/
def slowTest (C₁ C₃ η ε : ℝ) (z z' : Phase) : Prop :=
  ‖z.1 - z'.1‖ ≤ C₃ * ε ∧ ‖z.2 - z'.2‖ < C₁ * η

/-- The number of pairs `i < j` of a configuration satisfying a two-point test (B.6.3). -/
noncomputable def pairTestCount {N : ℕ} (P : Phase → Phase → Prop) (Z : Config N) : ℕ :=
  Set.ncard {p : Fin N × Fin N | p.1 < p.2 ∧ P (Z p.1) (Z p.2)}

/-- The start `a + kH` of the `k`-th subinterval (rev3 L2047-2049; B.6.3). -/
def partitionStart (a H : ℝ) (k : ℕ) : ℝ := a + k * H

/-- The length `min(H, b - a - kH)` of the `k`-th subinterval, "shortening the last" (B.6.3). -/
def partitionLen (a b H : ℝ) (k : ℕ) : ℝ := min H (b - (a + k * H))

/-- Union of the first `K` sets is at most the sum of the cardinalities (auxiliary). -/
theorem cylComb_ncard_union_le {X : Type*} [Finite X] (U : ℕ → Set X) (K : ℕ) :
    {x | ∃ k < K, x ∈ U k}.ncard ≤ ∑ k ∈ Finset.range K, (U k).ncard := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsub : {x | ∃ k < K + 1, x ∈ U k} ⊆ {x | ∃ k < K, x ∈ U k} ∪ U K := by
      rintro x ⟨k, hk, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
      · exact Or.inl ⟨k, h, hx⟩
      · subst h; exact Or.inr hx
    calc _ ≤ ({x | ∃ k < K, x ∈ U k} ∪ U K).ncard := Set.ncard_le_ncard hsub
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ _ := by rw [Finset.sum_range_succ]; omega

/-- Pairwise disjoint subsets of `E` have total cardinality at most that of `E` (auxiliary). -/
theorem cylComb_sum_ncard_le {X : Type*} [Finite X] (A : ℕ → Set X) (E : Set X) (K : ℕ)
    (hsub : ∀ k < K, A k ⊆ E) (hdis : ∀ k < K, ∀ k' < K, k ≠ k' → Disjoint (A k) (A k')) :
    ∑ k ∈ Finset.range K, (A k).ncard ≤ E.ncard := by
  have key : ∀ K', K' ≤ K → ∑ k ∈ Finset.range K', (A k).ncard =
      {x | ∃ k < K', x ∈ A k}.ncard := by
    intro K'
    induction K' with
    | zero => intro _; simp
    | succ K' ih =>
      intro hK
      have h1 : {x | ∃ k < K' + 1, x ∈ A k} = {x | ∃ k < K', x ∈ A k} ∪ A K' := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨k, hk, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
          · exact Or.inl ⟨k, h, hx⟩
          · subst h; exact Or.inr hx
        · rintro (⟨k, hk, hx⟩ | hx)
          · exact ⟨k, by omega, hx⟩
          · exact ⟨K', by omega, hx⟩
      have hd : Disjoint {x | ∃ k < K', x ∈ A k} (A K') := by
        rw [Set.disjoint_left]
        rintro x ⟨k, hk, hx⟩ hx'
        exact Set.disjoint_left.mp (hdis k (by omega) K' (by omega) (by omega)) hx hx'
      rw [h1, Set.ncard_union_eq hd, Finset.sum_range_succ, ih (by omega)]
  rw [key K le_rfl]
  apply Set.ncard_le_ncard _ (Set.toFinite E)
  rintro x ⟨k, hk, hx⟩
  exact hsub k hk hx

/-- The lower cylinder test in the relative variables (auxiliary; B.6.3). -/
theorem cylKin_lower_iff (C₁ C₂ H η ε l : ℝ) (z z' : Phase) :
    cylinderTest (-1) C₁ C₂ H η ε l z z' ↔ kinLower C₁ C₂ H η ε l (z.1 - z'.1) (z.2 - z'.2) := by
  have e1 : cylS z z' = kinS (z.1 - z'.1) (z.2 - z'.2) := rfl
  have e2 : cylB C₂ H η ε (z.2 - z'.2) = kinB C₂ H η ε (z.2 - z'.2) := rfl
  unfold cylinderTest kinLower
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩

/-- The upper cylinder test in the relative variables (auxiliary; B.6.3). -/
theorem cylKin_upper_iff (C₁ C₂ H η ε l : ℝ) (z z' : Phase) :
    cylinderTest 1 C₁ C₂ H η ε l z z' ↔ kinUpper C₁ C₂ H η ε l (z.1 - z'.1) (z.2 - z'.2) := by
  have e1 : cylS z z' = kinS (z.1 - z'.1) (z.2 - z'.2) := rfl
  have e2 : cylB C₂ H η ε (z.2 - z'.2) = kinB C₂ H η ε (z.2 - z'.2) := rfl
  unfold cylinderTest kinUpper
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩

/-- The subintervals of the partition (auxiliary; B.6.3): for `k < ⌈(b - a)/H⌉`,
`a ≤ a + kH`, `0 ≤ l_k ≤ H` and `a + kH + l_k ≤ b`. -/
theorem cylKin_part {a b H : ℝ} (hH : 0 < H) {k : ℕ} (hk : k < ⌈(b - a) / H⌉₊) :
    a ≤ a + k * H ∧ 0 ≤ min H (b - (a + k * H)) ∧ min H (b - (a + k * H)) ≤ H ∧
      a + k * H + min H (b - (a + k * H)) ≤ b := by
  have h1 : (k : ℝ) < (b - a) / H := Nat.lt_ceil.mp hk
  rw [lt_div_iff₀ hH] at h1
  have h0 : (0 : ℝ) ≤ k * H := by positivity
  refine ⟨by linarith, le_min hH.le (by linarith), min_le_left _ _, ?_⟩
  linarith [min_le_right H (b - (a + k * H))]

/-- **Per-pair kinematics of the cylinder tests** (rev3 L2046-2087, R3.6.3; B.6.3; the leaf of
`cylinder_tests`; proved from `KinematicsAux.lean`): same quantifiers and constants as
`cylinder_tests`; for each pair `i < j`,
(a) a lower test at some start gives an actual encounter in `I`, (b) a pair satisfies the lower test
at most at one start (no repetition), (c) an encounter in `I` forces an upper test at some start,
or an endpoint test at `a` or `b`, or a slow test at some start.

Informal proof (the paper's): by `eq:max` and the bounded field, on an interval `[t, t+l]` of the
partition the velocities move by `O(η)` and the relative position differs from `y + s u` by
`O(Hη)` (Gronwall with `‖∇E‖ ≤ G`). (c) If `|u| ≥ C₁η` take a time of minimum separation in `I`;
if interior, the actual relative position is orthogonal to the actual velocity, so the projection of
`y + s u` on `u/|u|` is `O(Hη + εη/|u|)`, giving the enlarged cylinder; if at an endpoint of `I`
the endpoint test holds; for `|u| < C₁η` the pair is within `Cε` at the start of the subinterval
of the minimum (slow test, using `|u|` small so the displacement over `H` is `≤ Hη ≲ ε`... with
`H ≤ η`, `ε ≤ η²`). (a) the shortened cylinder gives a predicted time `s_*` in `[b(u), l - b(u)]`
at which, by the intermediate value theorem applied to the continuous relative position, the
distance is `≤ ε`. (b) two predicted visits at starts `k ≠ k'` are `≤ 4ε/|u|` apart in time (the
projection of the actual velocity on `u/|u|` stays `≥ |u|/2` for `h₀` small in terms of `G`, `C₁`
large), and over that time the velocity varies by `O(η)`; orthogonality at both visits gives a
time gap `< b(u)` for `C₂` large, contradicting the shortening. Risk: H (long Gronwall /
bookkeeping argument with constants chosen in the paper's order). -/
theorem cylinder_pair_kinematics :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000),
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ Cstar : ℝ,
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
    ∀ N : ℕ, 2 ≤ N → N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ Z₀ : Config N,
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cstar * etaScale β N) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ → ∀ i j : Fin N, i < j →
      ((∃ k < ⌈(b - a) / visitStep β κ N⌉₊,
          cylinderTest (-1) C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
            (partitionLen a b (visitStep β κ N) k)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ i)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ j)) →
        ∃ t ∈ Set.Icc a b, ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ cutoffScale β N) ∧
      (∀ k < ⌈(b - a) / visitStep β κ N⌉₊, ∀ k' < ⌈(b - a) / visitStep β κ N⌉₊,
        cylinderTest (-1) C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
            (partitionLen a b (visitStep β κ N) k)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ i)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ j) →
        cylinderTest (-1) C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
            (partitionLen a b (visitStep β κ N) k')
            (Φ (partitionStart a (visitStep β κ N) k') Z₀ i)
            (Φ (partitionStart a (visitStep β κ N) k') Z₀ j) → k = k') ∧
      ((∃ t ∈ Set.Icc a b, ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ cutoffScale β N) →
        (∃ k < ⌈(b - a) / visitStep β κ N⌉₊,
          cylinderTest 1 C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
            (partitionLen a b (visitStep β κ N) k)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ i)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ j)) ∨
        endpointTest (cutoffScale β N) (Φ a Z₀ i) (Φ a Z₀ j) ∨
        endpointTest (cutoffScale β N) (Φ b Z₀ i) (Φ b Z₀ j) ∨
        (∃ k < ⌈(b - a) / visitStep β κ N⌉₊,
          slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ i)
            (Φ (partitionStart a (visitStep β κ N) k) Z₀ j)))
  := by
  intro G
  refine ⟨1 / (8 * (|G| + 1)), by positivity, ?_⟩
  intro ω hω T hT β hβ c hc C₀ κ hκ W n fin hD Cstar
  obtain ⟨CV, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hD
  set A : ℝ := 6 * |Cstar| + 2 * |CV| + 1 with hAdef
  have hA0 : 0 ≤ A := by positivity
  refine ⟨12 * A + 7, 12 * A + 1, 1 + (12 * A + 7) + 2 * A, by positivity, by positivity,
    by positivity, 0, ?_⟩
  intro f φ hsol hG N hN _ Kε _ Φ hΦ Z₀ hmax a b ha hab hb hlen i j _
  have hVB := hV f hsol.solution hsol.initial φ hsol.characteristic
  obtain ⟨hε, hη, hd, hH, hεη, hη1, hHη, hηd, hd1, hHηd⟩ :=
    cylKin_scales hβ hκ (by omega : 1 ≤ N)
  have hS : KinScales (cutoffScale β N) (etaScale β N) (visitStep β κ N) (dStar β κ N) :=
    ⟨hε, hη, hH, hεη, hη1, hHη, hd1, hHηd⟩
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 ⟨le_rfl, hT.le⟩ 0)
  have hGa : |G| = G := abs_of_nonneg hG0
  set h₀ : ℝ := 1 / (8 * (|G| + 1)) with hh₀
  have hh₀0 : 0 ≤ h₀ := by positivity
  have hh₀e : h₀ * (8 * (G + 1)) = 1 := by rw [hh₀, hGa]; field_simp
  have hGh1 : 4 * h₀ * G ≤ 1 / 2 := by
    have : 0 ≤ h₀ := hh₀0
    linarith
  have hGh2 : 8 * G * h₀ ^ 2 ≤ 1 / 8 := by
    have e2 : (h₀ * (8 * (G + 1))) ^ 2 = 1 := by rw [hh₀e]; norm_num
    have n1 : 0 ≤ h₀ ^ 2 * G ^ 2 := by positivity
    have n2 : 0 ≤ h₀ ^ 2 * G := by positivity
    have n3 : 0 ≤ h₀ ^ 2 := by positivity
    nlinarith
  have hmax' : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ |Cstar| * etaScale β N := fun i t ht =>
    (hmax i t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hη.le)
  have hP := cylKin_instance hsol hVB.field_le hG hG0 hh₀0 hGh1 hGh2 hΦ hη.le (abs_nonneg Cstar)
    hmax' ha hb hlen i j
  have hpart := fun k (hk : k < ⌈(b - a) / visitStep β κ N⌉₊) => cylKin_part hH hk
  refine ⟨?_, ?_, ?_⟩
  · -- (a) a lower test gives a visit
    rintro ⟨k, hk, hlow⟩
    rw [cylKin_lower_iff] at hlow
    obtain ⟨hk1, -, hk3, hk4⟩ := hpart k hk
    obtain ⟨hτ, -, hY⟩ := cylKin_lower_visit hP hS hA0 (by linarith) hk1 hk3 hk4 hlow
    exact ⟨_, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hY⟩
  · -- (b) no repetition
    intro k hk k' hk' hlow hlow'
    rw [cylKin_lower_iff] at hlow hlow'
    by_contra hne
    have hH0 := hH
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨hk1, -, hk3, -⟩ := hpart k hk
      obtain ⟨-, -, hk3', hk4'⟩ := hpart k' hk'
      have hkk : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      have h01 : a + k * visitStep β κ N + min (visitStep β κ N)
          (b - (a + k * visitStep β κ N)) ≤ a + k' * visitStep β κ N := by
        have := mul_le_mul_of_nonneg_right hkk hH0.le
        linarith
      exact cylKin_no_repeat hP hS hA0 le_rfl le_rfl hk1 hk3 h01 hk3' hk4' hlow hlow'
    · obtain ⟨hk1, -, hk3, -⟩ := hpart k' hk'
      obtain ⟨-, -, hk3', hk4'⟩ := hpart k hk
      have hkk : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      have h01 : a + k' * visitStep β κ N + min (visitStep β κ N)
          (b - (a + k' * visitStep β κ N)) ≤ a + k * visitStep β κ N := by
        have := mul_le_mul_of_nonneg_right hkk hH0.le
        linarith
      exact cylKin_no_repeat hP hS hA0 le_rfl le_rfl hk1 hk3 h01 hk3' hk4' hlow' hlow
  · -- (c) an encounter forces a test
    intro henc
    rcases cylKin_encounter (C₁ := 12 * A + 7) (C₂ := 12 * A + 1) (C₃ := 1 + (12 * A + 7) + 2 * A)
      hP hS hA0 (by positivity) (by linarith) le_rfl henc with
      ⟨k, hk, hup⟩ | ha' | hb' | ⟨k, hk, hsl⟩
    · exact Or.inl ⟨k, hk, (cylKin_upper_iff _ _ _ _ _ _ _ _).2 hup⟩
    · exact Or.inr (Or.inl ha')
    · exact Or.inr (Or.inr (Or.inl hb'))
    · exact Or.inr (Or.inr (Or.inr ⟨k, hk, hsl⟩))

/-- **Cylinder tests and no repetition** (rev3 L2046-2087, R3.6.3; B.6.3); see the module
docstring for the reading of the quantifiers. Reduced to the per-pair leaf
`cylinder_pair_kinematics` by counting. -/
theorem cylinder_tests :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000),
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ Cstar : ℝ,
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
    ∀ N : ℕ, 2 ≤ N → N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ Z₀ : Config N,
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T, phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cstar * etaScale β N) →
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
      (∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairTestCount (cylinderTest (-1) C₁ C₂ (visitStep β κ N) (etaScale β N)
            (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀) ≤
        pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀) ∧
      (pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ ≤
        (∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairTestCount (cylinderTest 1 C₁ C₂ (visitStep β κ N) (etaScale β N)
            (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀)) +
        pairTestCount (endpointTest (cutoffScale β N)) (Φ a Z₀) +
        pairTestCount (endpointTest (cutoffScale β N)) (Φ b Z₀) +
        ∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
          pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀)) := by
  intro G
  obtain ⟨h₀, hh₀, H⟩ := cylinder_pair_kinematics G
  refine ⟨h₀, hh₀, fun ω hω T hT β hβ c hc C₀ κ hκ W n fin hD Cstar => ?_⟩
  obtain ⟨C₁, C₂, C₃, h1, h2, h3, N₀, HH⟩ := H ω hω T hT β hβ c hc C₀ κ hκ W n fin hD Cstar
  refine ⟨C₁, C₂, C₃, h1, h2, h3, N₀, fun f φ hsol hG N hN hN0 Kε hK Φ hΦ Z₀ hZ a b ha hab hb hlen => ?_⟩
  have P := HH f φ hsol hG N hN hN0 Kε hK Φ hΦ Z₀ hZ a b ha hab hb hlen
  set K := ⌈(b - a) / visitStep β κ N⌉₊ with hK'
  set Zk : ℕ → Config N := fun k => Φ (partitionStart a (visitStep β κ N) k) Z₀ with hZk
  set E : Set (Fin N × Fin N) := {p | p.1 < p.2 ∧
    ∃ t ∈ Set.Icc a b, ‖(Φ t Z₀ p.1).1 - (Φ t Z₀ p.2).1‖ ≤ cutoffScale β N} with hE
  set Lw : ℕ → Set (Fin N × Fin N) := fun k => {p | p.1 < p.2 ∧
    cylinderTest (-1) C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
      (partitionLen a b (visitStep β κ N) k) (Zk k p.1) (Zk k p.2)} with hLw
  set Up : ℕ → Set (Fin N × Fin N) := fun k => {p | p.1 < p.2 ∧
    cylinderTest 1 C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
      (partitionLen a b (visitStep β κ N) k) (Zk k p.1) (Zk k p.2)} with hUp
  set Sl : ℕ → Set (Fin N × Fin N) := fun k => {p | p.1 < p.2 ∧
    slowTest C₁ C₃ (etaScale β N) (cutoffScale β N) (Zk k p.1) (Zk k p.2)} with hSl
  set Ea : Set (Fin N × Fin N) := {p | p.1 < p.2 ∧
    endpointTest (cutoffScale β N) (Φ a Z₀ p.1) (Φ a Z₀ p.2)} with hEa
  set Eb : Set (Fin N × Fin N) := {p | p.1 < p.2 ∧
    endpointTest (cutoffScale β N) (Φ b Z₀ p.1) (Φ b Z₀ p.2)} with hEb
  have hcount : ∀ (P' : Phase → Phase → Prop) (Z : Config N),
      pairTestCount P' Z = {p : Fin N × Fin N | p.1 < p.2 ∧ P' (Z p.1) (Z p.2)}.ncard :=
    fun _ _ => rfl
  constructor
  · calc _ = ∑ k ∈ Finset.range K, (Lw k).ncard := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hcount]
      _ ≤ E.ncard := by
          apply cylComb_sum_ncard_le
          · intro k hk p hp
            exact ⟨hp.1, (P p.1 p.2 hp.1).1 ⟨k, hk, hp.2⟩⟩
          · intro k hk k' hk' hne
            rw [Set.disjoint_left]
            intro p hp hp'
            exact hne ((P p.1 p.2 hp.1).2.1 k hk k' hk' hp.2 hp'.2)
      _ = _ := rfl
  · have hsub : E ⊆ ({x | ∃ k < K, x ∈ Up k} ∪ Ea ∪ Eb) ∪ {x | ∃ k < K, x ∈ Sl k} := by
      rintro p ⟨hp, hex⟩
      rcases (P p.1 p.2 hp).2.2 hex with ⟨k, hk, h⟩ | h | h | ⟨k, hk, h⟩
      · exact Or.inl (Or.inl (Or.inl ⟨k, hk, hp, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h⟩))
      · exact Or.inl (Or.inr ⟨hp, h⟩)
      · exact Or.inr ⟨k, hk, hp, h⟩
    have h1 := Set.ncard_le_ncard hsub
    have h2 := Set.ncard_union_le ({x | ∃ k < K, x ∈ Up k} ∪ Ea ∪ Eb) {x | ∃ k < K, x ∈ Sl k}
    have h3 := Set.ncard_union_le ({x | ∃ k < K, x ∈ Up k} ∪ Ea) Eb
    have h4 := Set.ncard_union_le {x | ∃ k < K, x ∈ Up k} Ea
    have h5 := cylComb_ncard_union_le Up K
    have h6 := cylComb_ncard_union_le Sl K
    have e1 : ∀ k, pairTestCount (cylinderTest 1 C₁ C₂ (visitStep β κ N) (etaScale β N)
        (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
        (Φ (partitionStart a (visitStep β κ N) k) Z₀) = (Up k).ncard := fun _ => rfl
    have e2 : ∀ k, pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
        (Φ (partitionStart a (visitStep β κ N) k) Z₀) = (Sl k).ncard := fun _ => rfl
    have e3 : pairTestCount (endpointTest (cutoffScale β N)) (Φ a Z₀) = Ea.ncard := rfl
    have e4 : pairTestCount (endpointTest (cutoffScale β N)) (Φ b Z₀) = Eb.ncard := rfl
    simp only [e1, e2, e3, e4]
    show E.ncard ≤ _
    omega

end CoulombCutoff
