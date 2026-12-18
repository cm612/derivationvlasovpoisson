module

public import CoulombCutoff.Infra.Fluct.ArzelaAscoliAux
public import CoulombCutoff.Infra.Fluct.ChainingAux
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Auxiliary lemmas for Kolmogorov's tightness criterion in `C([0,T], H)` (infrastructure I7)

Sub-lemmas of node B.I7.3 (`CoulombCutoff.Infra.Fluct.Tightness`); `kolmogorov_tightness` is the
composition of the two:

* `isTightMeasureSet_of_modulus`: tightness in `C([0,T], H)` from tight one-time marginals and a
  uniform-in-`n` control of the modulus of continuity in probability (Arzelà–Ascoli; Billingsley,
  Convergence of Probability Measures, Thm 7.3, in the Banach-valued form of Kallenberg, Foundations
  of Modern Probability, Thm 16.5 / Cor. 16.9);
* `modulus_of_kolmogorov`: the Kolmogorov moment bound `E ‖X(t) - X(s)‖^a ≤ C |t - s|^{1+b}`
  controls the modulus of continuity in probability, uniformly in `n` (dyadic chaining with
  Markov's inequality; Kallenberg, Thm 4.23 / Billingsley, Thm 12.3 proof; Revuz–Yor, Thm I.2.1).

The modulus event `{∃ s t, |t - s| ≤ δ ∧ ε < ‖X t - X s‖}` is measured by the (outer) measure
`P n`; it is measurable since by continuity the quantifiers can be restricted to rationals.

The compact set of the first proof is `isCompact_of_modulus_marginal`
(`CoulombCutoff.Infra.Fluct.ArzelaAscoliAux`); the chaining and the Markov/union bounds of the
second are `chaining_bound` and `meas_dyadic_tail_le` (`CoulombCutoff.Infra.Fluct.ChainingAux`),
with `γ = b / (2a)`, i.e. dyadic increments of level `m` compared with `ρ^m`, `ρ = 2^{-b/(2a)}`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- **Tightness in `C([0,T], H)` from marginals and the modulus of continuity** (B.I7.3; risk H).
Informal proof (Billingsley Thm 7.3, Kallenberg Thm 16.5): fix `η > 0`. Let `(q_i)` enumerate a
countable dense subset of `[0,T]`; by marginal tightness choose compact `K_i ⊆ H` with
`P_n(X_n(q_i) ∉ K_i) ≤ η 2^{-i-2}` for all `n`, and by the modulus hypothesis `δ_k > 0` with
`P_n(∃ s t, |t-s| ≤ δ_k, ‖X_n t - X_n s‖ > 1/(k+1)) ≤ η 2^{-k-2}` for all `n`. The set
`K = {x | ∀ i, x(q_i) ∈ K_i} ∩ {x | ∀ k, ∀ s t, |t-s| ≤ δ_k → ‖x t - x s‖ ≤ 1/(k+1)}` is closed,
equicontinuous and pointwise relatively compact (`x(t)` lies within `1/(k+1)` of `K_i` for `q_i`
`δ_k`-close to `t`, and a set that is `ε`-close to a compact set for every `ε` is totally bounded,
`H` complete), so `K` is compact by Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`,
transported along `ContinuousMap.equivBoundedOfCompact`); the union bound gives
`P_n(X_n ∉ K) ≤ η` for all `n`. -/
theorem isTightMeasureSet_of_modulus {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {T : ℝ}
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → C(Set.Icc (0 : ℝ) T, H)}
    (hmeas : ∀ n, Measurable (X n))
    (hmarg : ∀ t : Set.Icc (0 : ℝ) T,
      IsTightMeasureSet (Set.range fun n => (P n).map (fun ω => X n ω t)))
    (hmod : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      P n {ω | ∃ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ ∧ ε < ‖X n ω t - X n ω s‖} ≤
        ENNReal.ofReal η) :
    IsTightMeasureSet (Set.range fun n => (P n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases isEmpty_or_nonempty (Set.Icc (0 : ℝ) T) with hE | hne
  · -- `C(∅, H)` is a singleton
    refine ⟨Set.univ, Set.Subsingleton.isCompact fun f _ g _ =>
      ContinuousMap.ext fun x => isEmptyElim x, fun μ _ => by simp⟩
  obtain ⟨w, hw0, hwsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' (ℕ ⊕ ℕ)
  set q := TopologicalSpace.denseSeq (Set.Icc (0 : ℝ) T)
  have hq : DenseRange q := TopologicalSpace.denseRange_denseSeq _
  -- marginal compact sets along the dense sequence
  have hK : ∀ i, ∃ Ki : Set H, IsCompact Ki ∧
      ∀ n, P n {ω | X n ω (q i) ∉ Ki} ≤ w (Sum.inl i) := by
    intro i
    obtain ⟨Ki, hKi, hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (hmarg (q i)) (w (Sum.inl i)) (by exact_mod_cast hw0 _)
    refine ⟨Ki, hKi, fun n => ?_⟩
    calc P n {ω | X n ω (q i) ∉ Ki} = P n ((fun ω => X n ω (q i)) ⁻¹' Kiᶜ) := rfl
      _ ≤ (P n).map (fun ω => X n ω (q i)) Kiᶜ :=
          Measure.le_map_apply
            ((continuous_eval_const (q i)).measurable.comp (hmeas n)).aemeasurable _
      _ ≤ _ := hμ _ ⟨n, rfl⟩
  choose Kq hKq hKqP using hK
  -- moduli of continuity
  have hδ : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n, P n {ω | ∃ s t : Set.Icc (0 : ℝ) T,
      |(t : ℝ) - s| ≤ δ ∧ 1 / ((k : ℝ) + 1) < ‖X n ω t - X n ω s‖} ≤ w (Sum.inr k) := by
    intro k
    obtain ⟨δ, hδ0, h⟩ := hmod (1 / ((k : ℝ) + 1)) (by positivity) (w (Sum.inr k) : ℝ)
      (by exact_mod_cast hw0 _)
    exact ⟨δ, hδ0, fun n => (h n).trans (by rw [ENNReal.ofReal_coe_nnreal])⟩
  choose δ hδ0 hδP using hδ
  have hcomp := isCompact_of_modulus_marginal q hq Kq hKq δ hδ0
  refine ⟨_, hcomp, ?_⟩
  rintro μ ⟨n, rfl⟩
  rw [Measure.map_apply (hmeas n) hcomp.isClosed.measurableSet.compl]
  let B : ℕ ⊕ ℕ → Set (Ω n) := Sum.elim (fun i => {ω | X n ω (q i) ∉ Kq i})
    (fun k => {ω | ∃ s t : Set.Icc (0 : ℝ) T,
      |(t : ℝ) - s| ≤ δ k ∧ 1 / ((k : ℝ) + 1) < ‖X n ω t - X n ω s‖})
  have hsub : X n ⁻¹' {f : C(Set.Icc (0 : ℝ) T, H) | (∀ i, f (q i) ∈ Kq i) ∧
      ∀ k : ℕ, ∀ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ k → ‖f t - f s‖ ≤ 1 / (k + 1)}ᶜ ⊆
      ⋃ j, B j := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or,
      not_forall] at hω
    rcases hω with ⟨i, hi⟩ | ⟨k, s, t, hst, hlt⟩
    · exact Set.mem_iUnion.2 ⟨Sum.inl i, hi⟩
    · exact Set.mem_iUnion.2 ⟨Sum.inr k, s, t, hst, lt_of_not_ge hlt⟩
  calc _ ≤ P n (⋃ j, B j) := measure_mono hsub
    _ ≤ ∑' j, P n (B j) := measure_iUnion_le _
    _ ≤ ∑' j, (w j : ENNReal) := by
        refine tsum_le_tsum fun j => ?_
        rcases j with i | k
        · exact hKqP i n
        · exact hδP k n
    _ ≤ ε := hwsum.le

/-- **Kolmogorov's moment bound controls the modulus of continuity** (B.I7.3; risk H), uniformly
in `n`. Informal proof (dyadic chaining; Kallenberg Thm 4.23, Revuz–Yor Thm I.2.1): rescale to
`[0,1]`, let `D_m = {k T 2^{-m}}` and `M_m = max_k ‖X(t_{k+1}) - X(t_k)‖` over consecutive points of
`D_m`. Markov's inequality and the moment bound give, with `γ ∈ (0, b/a)`,
`P(M_m > 2^{-γ m}) ≤ 2^m C (T 2^{-m})^{1+b} 2^{γ a m} = C T^{1+b} 2^{-m(b - γ a)}`, summable in `m`.
On `⋂_{m ≥ m₀} {M_m ≤ 2^{-γ m}}`, the chaining argument gives `‖X t - X s‖ ≤ 2 ∑_{m ≥ j} 2^{-γ m}`
for dyadic `s, t` with `|t - s| ≤ T 2^{-j}`, `j ≥ m₀`, and by continuity of the paths for all
`s, t`. Choose `m₀` with the tail of the series `≤ η` and then `δ = T 2^{-m₀}` with
`4 ∑_{m ≥ m₀} 2^{-γ m} < ε`; all constants depend only on `a, b, C, T, ε, η`, not on `n`. -/
theorem modulus_of_kolmogorov {H : Type*} [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → C(Set.Icc (0 : ℝ) T, H)}
    (hmeas : ∀ n, Measurable (X n))
    (a b C : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hkol : ∀ n, ∀ s t : Set.Icc (0 : ℝ) T,
      ∫⁻ ω, ENNReal.ofReal (‖X n ω t - X n ω s‖ ^ a) ∂(P n) ≤
        ENNReal.ofReal (C * |(t : ℝ) - s| ^ (1 + b))) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      P n {ω | ∃ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ ∧ ε < ‖X n ω t - X n ω s‖} ≤
        ENNReal.ofReal η := by
  intro ε hε η hη
  set ρ : ℝ := (2 : ℝ) ^ (-(b / (2 * a))) with hρ
  set θ : ℝ := (2 : ℝ) ^ (-(b / 2)) with hθ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (by positivity))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos two_pos _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (by positivity))
  have h1 : Tendsto (fun m : ℕ => 2 * ρ ^ m / (1 - ρ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul 2).div_const
      (1 - ρ)
  have h2 : Tendsto (fun m : ℕ => C * T ^ (1 + b) * θ ^ m / (1 - θ)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul
      (C * T ^ (1 + b))).div_const (1 - θ)
  obtain ⟨m₀, hm₁, hm₂⟩ :=
    ((h1.eventually (gt_mem_nhds hε)).and (h2.eventually (gt_mem_nhds hη))).exists
  refine ⟨T / 2 ^ m₀, by positivity, fun n => ?_⟩
  refine le_trans (measure_mono ?_) ((meas_dyadic_tail_le hT (hmeas n) ha hb hC.le (hkol n)
    m₀).trans (ENNReal.ofReal_le_ofReal hm₂.le))
  rintro ω ⟨s, t, hst, hlt⟩
  by_contra hω
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hω
  have := chaining_bound hT (X n ω) hρ0.le hρ1 m₀ hω s t hst
  linarith

end CoulombCutoff
