module

public import CoulombCutoff.Main
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Short.S2Log.TVDeduction
public import CoulombCutoff.Short.S2Log.Exponents

/-!
# Theorem 1 from the fixed-time estimate

Realises the proof of rev4 Theorem 1 assuming Proposition 3 (nodes A.S2.16 and A.S1.1):
`eq:log` from `FixedTimeEstimate` (steps 1-6), `eq:tv` from `eq:log` (steps 7-8), and the
headline `main_of_fixedTime : FixedTimeEstimate → ShortMainStatement`, with the density clause
(a) from Liouville (A.I2.5).

Differs from the paper: the dependency direction.  The paper (and the plan's node table) has
the `Prop`s `LogBoundStatement`, `TVBoundStatement` of §1 *proved* in §1 from §2; here the
statements live in `S1Intro` (upstream of §2, so the statement layer `Main.lean` does not import
the proofs) and the deductions are here, taking `FixedTimeEstimate` as an argument.  The
unconditional `log_bound_holds`, `tv_bound_holds` are obtained by applying these to
`fixed_time_of_averaging` (`S4Average/Assembly.lean`; `MainTheorem.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 `eq:log` from Proposition 3 (A.S2.16; Theorem 1, steps 1-6). -/
theorem log_bound_of_fixed_time (hfix : FixedTimeEstimate) : LogBoundStatement := by
  intro ω hω T hT c hc M B
  obtain ⟨τ₀, hτ, hstep⟩ := bootstrap_step hfix ω hω T hT c hc M B
  set K : ℕ := ⌈T / τ₀⌉₊ with hK
  refine ⟨2 ^ K, ?_⟩
  intro D hD
  choose Ck hCk using fun k : ℕ => hstep ((2 : ℝ) ^ k) (one_le_pow₀ (by norm_num)) D hD
  refine ⟨∑ k ∈ Finset.range K, |Ck k|, ?_⟩
  intro fin hfin f hf h0 N hN Φ hΦ
  have hp0 : 0 ≤ pScale N := by unfold pScale; positivity
  -- the events of the bootstrap steps
  set E : ℕ → Set (Config N) := fun k =>
    {Z₀ | logRatio Φ f fin ((k : ℝ) * τ₀) Z₀ ≤ (2 : ℝ) ^ k * pScale N ∧
      ∃ t ∈ Set.Icc ((k : ℝ) * τ₀) (min T ((k : ℝ) * τ₀ + τ₀)),
        (2 : ℝ) ^ k * pScale N < |logRatio Φ f fin t Z₀ - logRatio Φ f fin ((k : ℝ) * τ₀) Z₀|}
    with hE
  have hl0 : ∀ Z₀, logRatio Φ f fin 0 Z₀ = 0 := by
    intro Z₀
    simp only [logRatio, hΦ.zero, jointDensity_zero hΦ, h0, sub_self]
  have hcover : badSet Φ f fin T ((2 : ℝ) ^ K) ⊆ ⋃ k ∈ Finset.range K, E k := by
    intro Z₀ hZ
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    have hnE : ∀ k < K, Z₀ ∉ E k := fun k hk => hnot k (Finset.mem_range.2 hk)
    have hind : ∀ k ≤ K, ∀ s ∈ Set.Icc (0 : ℝ) (min T ((k : ℝ) * τ₀)),
        |logRatio Φ f fin s Z₀| ≤ ((2 : ℝ) ^ k - 1) * pScale N := by
      intro k
      induction k with
      | zero =>
        intro _ s hs
        have : s = 0 := by
          have := hs.2.trans (min_le_right _ _)
          simp at this
          linarith [hs.1]
        subst this
        rw [hl0]; simp
      | succ k ih =>
        intro hk s hs
        have hkK : k < K := hk
        have hkT : (k : ℝ) * τ₀ < T := by
          have := (Nat.lt_ceil.1 hkK)
          rwa [lt_div_iff₀ hτ] at this
        have hmin : min T ((k : ℝ) * τ₀) = (k : ℝ) * τ₀ := min_eq_right hkT.le
        have hmono : ((2 : ℝ) ^ k - 1) * pScale N ≤ ((2 : ℝ) ^ (k + 1) - 1) * pScale N := by
          apply mul_le_mul_of_nonneg_right _ hp0
          rw [pow_succ]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)]
        by_cases hs1 : s ≤ min T ((k : ℝ) * τ₀)
        · exact (ih hkK.le s ⟨hs.1, hs1⟩).trans hmono
        · push Not at hs1
          rw [hmin] at hs1
          have hsk : (k : ℝ) * τ₀ ∈ Set.Icc (0 : ℝ) (min T ((k : ℝ) * τ₀)) :=
            ⟨by positivity, by rw [hmin]⟩
          have h1 := ih hkK.le _ hsk
          have hnEk := hnE k hkK
          have hs2 : s ∈ Set.Icc ((k : ℝ) * τ₀) (min T ((k : ℝ) * τ₀ + τ₀)) := by
            refine ⟨hs1.le, ?_⟩
            have : ((k + 1 : ℕ) : ℝ) * τ₀ = (k : ℝ) * τ₀ + τ₀ := by push_cast; ring
            rw [← this]; exact hs.2
          have hle : logRatio Φ f fin ((k : ℝ) * τ₀) Z₀ ≤ (2 : ℝ) ^ k * pScale N := by
            refine (le_abs_self _).trans (h1.trans ?_)
            exact mul_le_mul_of_nonneg_right (by linarith) hp0
          have h2 : |logRatio Φ f fin s Z₀ - logRatio Φ f fin ((k : ℝ) * τ₀) Z₀| ≤
              (2 : ℝ) ^ k * pScale N := by
            by_contra hcon
            push Not at hcon
            exact hnEk ⟨hle, s, hs2, hcon⟩
          calc |logRatio Φ f fin s Z₀|
              ≤ |logRatio Φ f fin ((k : ℝ) * τ₀) Z₀| +
                |logRatio Φ f fin s Z₀ - logRatio Φ f fin ((k : ℝ) * τ₀) Z₀| := by
                  have := abs_add_le (logRatio Φ f fin ((k : ℝ) * τ₀) Z₀)
                    (logRatio Φ f fin s Z₀ - logRatio Φ f fin ((k : ℝ) * τ₀) Z₀)
                  simpa using this
            _ ≤ ((2 : ℝ) ^ k - 1) * pScale N + (2 : ℝ) ^ k * pScale N := add_le_add h1 h2
            _ = ((2 : ℝ) ^ (k + 1) - 1) * pScale N := by ring
    obtain ⟨t, ht, htb⟩ := hZ
    have hKT : T ≤ (K : ℝ) * τ₀ := by
      have := Nat.le_ceil (T / τ₀)
      rwa [div_le_iff₀ hτ] at this
    have := hind K le_rfl t ⟨ht.1, le_min ht.2 (ht.2.trans hKT)⟩
    have h3 : ((2 : ℝ) ^ K - 1) * pScale N ≤ (2 : ℝ) ^ K * pScale N :=
      mul_le_mul_of_nonneg_right (by linarith) hp0
    exact absurd htb (not_lt.2 (this.trans h3))
  -- the union bound
  refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have hNr : (0 : ℝ) ≤ (N : ℝ) ^ (-D) := by positivity
  calc ∑ k ∈ Finset.range K, initialLaw fin N (E k)
      ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (|Ck k| * (N : ℝ) ^ (-D)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        refine (hCk k fin hfin f hf h0 N hN Φ hΦ ((k : ℝ) * τ₀) ?_).trans ?_
        · refine ⟨by positivity, ?_⟩
          have := Nat.lt_ceil.1 (Finset.mem_range.1 hk)
          rw [lt_div_iff₀ hτ] at this
          exact this.le
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hNr)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range K, |Ck k| * (N : ℝ) ^ (-D)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _; positivity
    _ = _ := by rw [Finset.sum_mul]

/-- rev4 `eq:tv` from Proposition 3 (A.S2.16; Theorem 1, steps 7-8). -/
theorem tv_bound_of_fixed_time (hfix : FixedTimeEstimate) : TVBoundStatement :=
  tv_marginal_le (entropy_le_of_log_bound (log_bound_of_fixed_time hfix))

/-- **Theorem 1 of rev4 from Proposition 3** (A.S1.1, A.S2.16): `FixedTimeEstimate` implies
the headline statement (density clause, `eq:log`, `eq:tv`). -/
theorem main_of_fixedTime (hfix : FixedTimeEstimate) : ShortMainStatement := by
  intro ω hω T hT c hc M B
  obtain ⟨C₁, hC₁⟩ := log_bound_of_fixed_time hfix ω hω T hT c hc M B
  obtain ⟨C₂, hC₂⟩ := tv_bound_of_fixed_time hfix ω hω T hT c hc M B
  refine ⟨max C₁ C₂, fun D hD => ?_⟩
  obtain ⟨CD, hCD⟩ := hC₁ D hD
  refine ⟨CD, fun fin hfin f hf h0 N hN Φ hΦ => ?_⟩
  refine ⟨fun t => law_particleFlow hfin hΦ (by omega) t, ?_, ?_⟩
  · refine (measure_mono ?_).trans (hCD fin hfin f hf h0 N hN Φ hΦ)
    rintro Z₀ ⟨t, ht, hlt⟩
    exact ⟨t, ht, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlt⟩
  · intro k hk hk1 t ht
    refine (hC₂ fin hfin f hf h0 N hN Φ hΦ k hk hk1 t ht).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (by positivity)

end CoulombCutoff
