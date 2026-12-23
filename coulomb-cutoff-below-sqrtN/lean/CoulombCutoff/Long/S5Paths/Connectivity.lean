module

public import CoulombCutoff.Long.S5Paths.FarField
public import CoulombCutoff.Long.S5Paths.ConnectivityAux
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# rev3 §5.2: connectivity at time zero (node B.5.3)

Realises L1605-1609: connect marks at phase distance at most `N^{-1/5}`; outside probability
`O_D(N^{-D})` each component has size bounded by `m_D`.  Indeed the probability of a prescribed
tree on `m` labels is bounded by `(C N^{-6/5})^{m-1}` by integration from the leaves, and there are
at most `N^m m^{m-2}` choices (Cayley).

Lean form: `initialGraph Z ρ` is the graph on `Fin N` with `i ~ j` iff `d(z_i, z_j) ≤ ρ`;
`initial_components_small`: for every `D` there are `m_D, C` with `initialLaw {max component size >
m_D} ≤ C N^{-D}` for all `N ≥ 2`; `tree_prob_le`: for a tree `T` on a finset `s` of labels the
`initialLaw`-measure of "all edges of `T` are short" is `≤ (C N^{-6/5})^{|s|-1}`.
Differs from the paper: the datum enters through `IsLongDatum` (the bounded phase density used in
the proof follows from `W ≲ ⟨v⟩^{-n}` and the Hölder clause); outer measure (D3).

Main declarations: `initialGraph`, `tree_prob_le`, `initial_components_small`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The graph on labels joining marks at phase distance at most `ρ` (rev3 L1605). -/
def initialGraph {N : ℕ} (Z : Config N) (ρ : ℝ) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun i j => phaseDist (Z i) (Z j) ≤ ρ)

/-- A prescribed tree on `m` labels has probability `≤ (C N^{-6/5})^{m-1}` (rev3 L1607-1609;
B.5.3). -/
def TreeProbStatement : Prop :=
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ s : Finset (Fin N), ∀ T : SimpleGraph s, T.IsTree →
      initialLaw fin N {Z | ∀ a b, T.Adj a b → phaseDist (Z a) (Z b) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ))} ≤
        ENNReal.ofReal ((C * (N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (s.card - 1))

/-- rev3 L1607-1609 (B.5.3). Route: integration from the leaves. -/
theorem tree_prob_le : TreeProbStatement := by
  intro W n fin hD
  obtain ⟨C, hC0, hC⟩ := initialMeasure_ball_le hD
  refine ⟨C, fun N hN s T hT => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hD.integrable
        (Filter.Eventually.of_forall fun z => hD.nonneg z), hD.integral_eq_one]
    simp
  set ρ : ℝ := (N : ℝ) ^ (-(1 / 5 : ℝ)) with hρ
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hNpos.le _
  have hρ6 : ρ ^ 6 = (N : ℝ) ^ (-(6 / 5 : ℝ)) := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1; norm_num
  have hmain := connected_event_le (initialMeasure fin) ρ (C * ρ ^ 6)
    (fun z' => hC ρ hρ0 z') s T hT.connected
  unfold initialLaw
  refine hmain.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_pow (by positivity), hρ6]

/-- **Time-zero components** (rev3 L1605-1609; B.5.3): outside probability `O_D(N^{-D})` every
component of `initialGraph Z₀ N^{-1/5}` has at most `m_D` members. -/
def InitialComponentsStatement : Prop :=
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ D : ℝ, 0 < D →
    ∃ mD : ℕ, ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      initialLaw fin N {Z₀ | ∃ i, mD <
          Set.ncard (SimpleGraph.ConnectedComponent.supp
            ((initialGraph Z₀ ((N : ℝ) ^ (-(1 / 5 : ℝ)))).connectedComponentMk i))} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1605-1609 (B.5.3). Route: `tree_prob_le` and a count of parent maps (`ConnectivityAux`), instead of Cayley's formula. -/
theorem initial_components_small : InitialComponentsStatement := by
  classical
  intro W n fin hD D hDpos
  obtain ⟨C, hC⟩ := tree_prob_le W n fin hD
  set m : ℕ := ⌈5 * (D + 1)⌉₊ + 1 with hm
  have hm1 : 1 ≤ m := by omega
  refine ⟨m, 2 ^ (m * m) * |C| ^ (m - 1), fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  set ρ : ℝ := (N : ℝ) ^ (-(1 / 5 : ℝ)) with hρ
  set B : ENNReal := ENNReal.ofReal ((|C| * (N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (m - 1)) with hB
  -- the event for a pair (s, T)
  let E : (s : Finset (Fin N)) → SimpleGraph s → Set (Config N) := fun s T =>
    {Z | ∀ a b, T.Adj a b → phaseDist (Z a) (Z b) ≤ ρ}
  have hsub : {Z₀ : Config N | ∃ i, m <
      Set.ncard (SimpleGraph.ConnectedComponent.supp
        ((initialGraph Z₀ ρ).connectedComponentMk i))} ⊆
      ⋃ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        ⋃ T ∈ (Finset.univ.filter (fun T : SimpleGraph s => T.IsTree)), E s T := by
    rintro Z₀ ⟨i, hi⟩
    obtain ⟨s, hs, T, hT, hadj⟩ := exists_tree_card (initialGraph Z₀ ρ)
      ((initialGraph Z₀ ρ).connectedComponentMk i) m hm1 hi.le
    simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨s, ⟨Finset.subset_univ _, hs⟩, T, hT, fun a b hab => ?_⟩
    have h := hadj a b hab
    simp only [initialGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact h
    · unfold phaseDist at h ⊢
      rw [norm_sub_rev (Z₀ a).1, norm_sub_rev (Z₀ a).2]; exact h
  have hE : ∀ s : Finset (Fin N), s.card = m → ∀ T : SimpleGraph s, T.IsTree →
      initialLaw fin N (E s T) ≤ B := by
    intro s hs T hT
    refine (hC N hN s T hT).trans ?_
    rw [hs, hB]
    apply ENNReal.ofReal_le_ofReal
    calc (C * (N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (m - 1) ≤ |(C * (N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (m - 1)| :=
          le_abs_self _
      _ = (|C| * (N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (m - 1) := by
          rw [abs_pow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
  have hcount : ∀ s : Finset (Fin N), s.card = m →
      (Finset.univ.filter (fun T : SimpleGraph s => T.IsTree)).card ≤ 2 ^ (m * m) := by
    intro s hs
    have h1 : Fintype.card (SimpleGraph s) ≤ Fintype.card (s → s → Prop) :=
      Fintype.card_le_of_injective (fun T => T.Adj) (fun T T' h => SimpleGraph.ext h)
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prop, Fintype.card_coe, hs,
      ← pow_mul] at h1
    exact (Finset.card_filter_le _ _).trans (by simpa using h1)
  have hmeas : initialLaw fin N {Z₀ : Config N | ∃ i, m <
      Set.ncard (SimpleGraph.ConnectedComponent.supp
        ((initialGraph Z₀ ρ).connectedComponentMk i))} ≤
      ((N ^ m * 2 ^ (m * m) : ℕ) : ENNReal) * B := by
    refine (measure_mono hsub).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    have h2 : ∀ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        initialLaw fin N (⋃ T ∈ (Finset.univ.filter (fun T : SimpleGraph s => T.IsTree)), E s T) ≤
          ((2 ^ (m * m) : ℕ) : ENNReal) * B := by
      intro s hs
      have hsc : s.card = m := (Finset.mem_powersetCard.1 hs).2
      refine (measure_biUnion_finset_le _ _).trans ?_
      calc ∑ T ∈ Finset.univ.filter (fun T : SimpleGraph s => T.IsTree), initialLaw fin N (E s T)
          ≤ ∑ T ∈ Finset.univ.filter (fun T : SimpleGraph s => T.IsTree), B := by
            apply Finset.sum_le_sum
            intro T hT
            exact hE s hsc T (Finset.mem_filter.1 hT).2
        _ = (Finset.univ.filter (fun T : SimpleGraph s => T.IsTree)).card • B := by simp
        _ ≤ (2 ^ (m * m)) • B := by gcongr; exact hcount s hsc
        _ = ((2 ^ (m * m) : ℕ) : ENNReal) * B := by rw [nsmul_eq_mul]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    gcongr
    exact Nat.choose_le_pow N m
  refine hmeas.trans ?_
  rw [hB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hk : 5 * (D + 1) ≤ (⌈5 * (D + 1)⌉₊ : ℝ) := Nat.le_ceil _
  have hmk : m - 1 = ⌈5 * (D + 1)⌉₊ := by omega
  have hmr : (m : ℝ) = (⌈5 * (D + 1)⌉₊ : ℝ) + 1 := by rw [hm]; push_cast; ring
  have e : (N : ℝ) ^ m * ((N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (m - 1) ≤ (N : ℝ) ^ (-D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((N : ℝ) ^ (-(6 / 5 : ℝ))), ← Real.rpow_mul hNpos.le,
      ← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [hmk, hmr]
    nlinarith
  push_cast
  calc (N : ℝ) ^ m * 2 ^ (m * m) * (|C| * (N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (m - 1)
      = 2 ^ (m * m) * |C| ^ (m - 1) * ((N : ℝ) ^ m * ((N : ℝ) ^ (-(6 / 5 : ℝ))) ^ (m - 1)) := by
        rw [mul_pow]; ring
    _ ≤ 2 ^ (m * m) * |C| ^ (m - 1) * (N : ℝ) ^ (-D) := by gcongr
