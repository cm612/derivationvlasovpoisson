module

public import RieszChaos.ProofsB.Lead.IncPath
public import RieszChaos.ProofsB.Lead.LmdC

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace RieszChaos.ProofsB

open RieszChaos

lemma incProb {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) : ∀ n : ℕ, IsProbabilityMeasure (productLaw f 0 n) := by
  intro n
  have h1 : IsProbabilityMeasure (oneParticleMeasure (f 0)) :=
    (E4Inc.e4_prob0 D : IsProbabilityMeasure (vlasovMeasure f 0))
  unfold productLaw productMeasure
  infer_instance

lemma incSqRatio {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : (1 + ℓ) ^ 2 / ℓ ^ 2 ≤ 4 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Eventual data for the unscaled second modulus: a fourth-moment constant `C`, and
`N1` beyond which `1 ≤ ℓ_n`, `1 ≤ n` and `M / ℓ_n ≤ T0`, together with the fourth-moment
bound of `inc_BN_fourth`. -/
lemma incEventualN {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N1 : ℕ, ∀ n : ℕ, N1 ≤ n →
      (∀ t t' : ℝ, 0 ≤ t → t ≤ t' → t' ≤ T0 →
        Integrable (fun Z : Config n => (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4)
            (productLaw f 0 n) ∧
          ∫ Z : Config n, (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4
              ∂(productLaw f 0 n)
            ≤ C * (1 + softLogScale σ n) ^ 2 * (t' - t) ^ 2) ∧
      1 ≤ n ∧ 1 ≤ softLogScale σ n ∧ M / softLogScale σ n ≤ T0 := by
  obtain ⟨C, hC0, hev⟩ := inc_BN_fourth D
  have hT0 : 0 < T0 := D.base.hT0
  have hℓ : ∀ᶠ n : ℕ in atTop, max 1 (M / T0) ≤ softLogScale σ n :=
    (tendsto_softLogScale_atTop D.base.hσ0).eventually (eventually_ge_atTop _)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hev.and (hℓ.and (eventually_ge_atTop 1)))
  refine ⟨C, hC0, N1, fun n hn => ?_⟩
  obtain ⟨hb, hm, hn1⟩ := hN1 n hn
  have hℓ1 : 1 ≤ softLogScale σ n := le_trans (le_max_left _ _) hm
  have hℓpos : 0 < softLogScale σ n := by linarith
  have h2 : M / T0 ≤ softLogScale σ n := le_trans (le_max_right _ _) hm
  have h3 : M ≤ softLogScale σ n * T0 := (div_le_iff₀ hT0).mp h2
  refine ⟨hb, hn1, hℓ1, ?_⟩
  rw [div_le_iff₀ hℓpos]
  linarith [mul_comm (softLogScale σ n) T0]

/-- Unscaled pair increment at rescaled times `s/ℓ ≤ t/ℓ`, with bound `4 C (t - s)^2`. -/
lemma incUnscaledPair {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {n : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hℓ : 1 ≤ softLogScale σ n)
    (hC4 : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → t' ≤ T0 →
      Integrable (fun Z : Config n => (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4)
          (productLaw f 0 n) ∧
        ∫ Z : Config n, (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4
            ∂(productLaw f 0 n)
          ≤ C * (1 + softLogScale σ n) ^ 2 * (t' - t) ^ 2)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htb : t / softLogScale σ n ≤ T0) :
    Integrable (fun Z : Config n =>
        (exactCoulombLeadingBN D n (t / softLogScale σ n) Z
          - exactCoulombLeadingBN D n (s / softLogScale σ n) Z) ^ 4)
        (productLaw f 0 n) ∧
      ∫ Z : Config n, (exactCoulombLeadingBN D n (t / softLogScale σ n) Z
          - exactCoulombLeadingBN D n (s / softLogScale σ n) Z) ^ 4 ∂(productLaw f 0 n)
        ≤ 4 * C * (t - s) ^ 2 := by
  have hℓpos : 0 < softLogScale σ n := by linarith
  have ha : 0 ≤ s / softLogScale σ n := div_nonneg hs hℓpos.le
  have hab : s / softLogScale σ n ≤ t / softLogScale σ n :=
    div_le_div_of_nonneg_right hst hℓpos.le
  obtain ⟨hi, hle⟩ := hC4 (s / softLogScale σ n) (t / softLogScale σ n) ha hab htb
  refine ⟨hi, hle.trans ?_⟩
  have e : C * (1 + softLogScale σ n) ^ 2 * (t / softLogScale σ n - s / softLogScale σ n) ^ 2
      = (C * (t - s) ^ 2) * ((1 + softLogScale σ n) ^ 2 / softLogScale σ n ^ 2) := by
    rw [← sub_div, div_pow]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_left (incSqRatio hℓ) (mul_nonneg hC0 (sq_nonneg (t - s)))
  linarith

/-- Continuity of the unscaled rescaled path `u ↦ BN_N(u/ℓ_N)` on `[0,M]`. -/
lemma incBN_second_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {M : ℝ} (hℓ : 0 < softLogScale σ N)
    (hMle : M / softLogScale σ N ≤ T0) (Z : Config N) :
    Continuous (fun u : Set.Icc (0:ℝ) M => exactCoulombLeadingBN D N (u.1 / softLogScale σ N) Z) := by
  have hmaps : MapsTo (fun u : ℝ => u / softLogScale σ N) (Set.Icc (0:ℝ) M) (Set.Icc (0:ℝ) T0) := by
    intro u hu
    exact ⟨div_nonneg hu.1 hℓ.le, (div_le_div_of_nonneg_right hu.2 hℓ.le).trans hMle⟩
  have hdiv : ContinuousOn (fun u : ℝ => u / softLogScale σ N) (Set.Icc (0:ℝ) M) :=
    continuousOn_id.div_const _
  have hB : ContinuousOn (fun t => exactCoulombLeadingBN D N t Z) (softTimeInterval T0) :=
    continuousOn_exactCoulombLeadingBN D N le_rfl Z
  exact continuousOn_iff_continuous_restrict.mp (hB.comp hdiv hmaps)

/-- Pair bound for the second path, for arbitrary (unordered) times in `[0,M]`. -/
lemma incSecondPair {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {n : ℕ} {M C : ℝ} (hC0 : 0 ≤ C)
    (hℓ : 1 ≤ softLogScale σ n) (hMle : M / softLogScale σ n ≤ T0)
    (hC4 : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → t' ≤ T0 →
      Integrable (fun Z : Config n => (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4)
          (productLaw f 0 n) ∧
        ∫ Z : Config n, (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4
            ∂(productLaw f 0 n)
          ≤ C * (1 + softLogScale σ n) ^ 2 * (t' - t) ^ 2)
    (s t : Set.Icc (0:ℝ) M) :
    Integrable (fun Z : Config n =>
        (exactCoulombLeadingBN D n (t.1 / softLogScale σ n) Z
          - exactCoulombLeadingBN D n (s.1 / softLogScale σ n) Z) ^ 4) (productLaw f 0 n) ∧
      ∫ Z : Config n, (exactCoulombLeadingBN D n (t.1 / softLogScale σ n) Z
          - exactCoulombLeadingBN D n (s.1 / softLogScale σ n) Z) ^ 4 ∂(productLaw f 0 n)
        ≤ 4 * C * dist s t ^ 2 := by
  have hℓpos : 0 < softLogScale σ n := by linarith
  have htb : ∀ u : Set.Icc (0:ℝ) M, u.1 / softLogScale σ n ≤ T0 := fun u =>
    ((div_le_div_of_nonneg_right u.2.2 hℓpos.le).trans hMle)
  rcases le_total s t with h | h
  · obtain ⟨hi, hle⟩ := incUnscaledPair D hC0 hℓ hC4 s.2.1 h (htb t)
    have hd : dist s t ^ 2 = (t.1 - s.1) ^ 2 := by
      rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
      ring
    rw [hd]
    exact ⟨hi, hle⟩
  · obtain ⟨hi, hle⟩ := incUnscaledPair D hC0 hℓ hC4 t.2.1 h (htb s)
    have e : (fun Z : Config n =>
        (exactCoulombLeadingBN D n (t.1 / softLogScale σ n) Z
          - exactCoulombLeadingBN D n (s.1 / softLogScale σ n) Z) ^ 4)
        = fun Z : Config n =>
          (exactCoulombLeadingBN D n (s.1 / softLogScale σ n) Z
          - exactCoulombLeadingBN D n (t.1 / softLogScale σ n) Z) ^ 4 := by
      funext Z
      ring
    have hd : dist s t ^ 2 = (s.1 - t.1) ^ 2 := by
      rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
    rw [e, hd]
    exact ⟨hi, hle⟩

/-- **Modulus of continuity of the rescaled initial-layer path** `u ↦ BN_N(u/ℓ_N)` on
`[0,M]`: for every `ε, δ > 0` there is `r > 0` such that, eventually in `N`, the
probability that some pair of times at distance `< r` has increment `> ε` is at most `δ`. -/
theorem inc_second_modulus {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {M : ℝ} (hM : 0 < M) {ε : ℝ} (he : 0 < ε)
    {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      productLaw f 0 N {Z : Config N | ∃ s t : Set.Icc (0:ℝ) M, s ≤ t ∧ dist s t < r ∧
        ε < |exactCoulombLeadingBN D N (t.1 / softLogScale σ N) Z
          - exactCoulombLeadingBN D N (s.1 / softLogScale σ N) Z|} ≤ δ := by
  haveI hprob : ∀ n : ℕ, IsProbabilityMeasure (productLaw f 0 n) := incProb D
  obtain ⟨C, hC0, N1, hN1⟩ := incEventualN D M
  have hcont : ∀ (n : ℕ) (z : Config n), Continuous (fun u : Set.Icc (0:ℝ) M =>
      if N1 ≤ n then exactCoulombLeadingBN D n (u.1 / softLogScale σ n) z else 0) := by
    intro n z
    by_cases h : N1 ≤ n
    · simp only [if_pos h]
      exact incBN_second_cont D n (by linarith [(hN1 n h).2.2.1]) (hN1 n h).2.2.2 z
    · simp only [if_neg h]
      exact continuous_const
  have hbound : ∀ (n : ℕ) (s t : Set.Icc (0:ℝ) M),
      Integrable (fun z : Config n =>
        ((if N1 ≤ n then exactCoulombLeadingBN D n (t.1 / softLogScale σ n) z else 0)
          - (if N1 ≤ n then exactCoulombLeadingBN D n (s.1 / softLogScale σ n) z else 0)) ^ 4)
        (productLaw f 0 n) ∧
      ∫ z : Config n, ((if N1 ≤ n then exactCoulombLeadingBN D n (t.1 / softLogScale σ n) z else 0)
          - (if N1 ≤ n then exactCoulombLeadingBN D n (s.1 / softLogScale σ n) z else 0)) ^ 4
          ∂(productLaw f 0 n)
        ≤ 4 * C * dist s t ^ 2 := by
    intro n s t
    by_cases h : N1 ≤ n
    · simp only [if_pos h]
      obtain ⟨hC4, _, hℓ1, hMle⟩ := hN1 n h
      exact incSecondPair D hC0 hℓ1 hMle hC4 s t
    · simp only [if_neg h, sub_self]
      refine ⟨by simpa using (integrable_const (0:ℝ) :
        Integrable (fun _ : Config n => (0:ℝ)) (productLaw f 0 n)), ?_⟩
      simp only [zero_pow (by norm_num : (4:ℕ) ≠ 0), integral_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _)
  obtain ⟨r, hr, hmod⟩ := lead_modulus_fourth (μ := fun n => productLaw f 0 n) hM
    (fun n z t => if N1 ≤ n then exactCoulombLeadingBN D n (t.1 / softLogScale σ n) z else 0)
    hcont (mul_nonneg (by norm_num) hC0) hbound he hd
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_ge_atTop N1] with n hn
  have h := hmod n
  simp only [if_pos hn] at h
  exact h

/-- Scaled pair increment `(BN_b/√ℓ - BN_a/√ℓ)^4`, bounded by `4 C (b - a)^2`. -/
lemma incScaledPair {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {n : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hℓ : 1 ≤ softLogScale σ n)
    (hC4 : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → t' ≤ T0 →
      Integrable (fun Z : Config n => (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4)
          (productLaw f 0 n) ∧
        ∫ Z : Config n, (exactCoulombLeadingBN D n t' Z - exactCoulombLeadingBN D n t Z) ^ 4
            ∂(productLaw f 0 n)
          ≤ C * (1 + softLogScale σ n) ^ 2 * (t' - t) ^ 2)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T0) :
    Integrable (fun Z : Config n =>
        (exactCoulombLeadingBN D n b Z / Real.sqrt (softLogScale σ n)
          - exactCoulombLeadingBN D n a Z / Real.sqrt (softLogScale σ n)) ^ 4) (productLaw f 0 n) ∧
      ∫ Z : Config n, (exactCoulombLeadingBN D n b Z / Real.sqrt (softLogScale σ n)
          - exactCoulombLeadingBN D n a Z / Real.sqrt (softLogScale σ n)) ^ 4 ∂(productLaw f 0 n)
        ≤ 4 * C * (b - a) ^ 2 := by
  have hℓpos : 0 < softLogScale σ n := by linarith
  have hsq : Real.sqrt (softLogScale σ n) ^ 4 = softLogScale σ n ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hℓpos.le]
  have hfun : (fun Z : Config n =>
      (exactCoulombLeadingBN D n b Z / Real.sqrt (softLogScale σ n)
        - exactCoulombLeadingBN D n a Z / Real.sqrt (softLogScale σ n)) ^ 4)
      = fun Z : Config n =>
        (1 / softLogScale σ n ^ 2) *
          (exactCoulombLeadingBN D n b Z - exactCoulombLeadingBN D n a Z) ^ 4 := by
    funext Z
    rw [← sub_div, div_pow, hsq]
    ring
  obtain ⟨hi, hle⟩ := hC4 a b ha hab hb
  rw [hfun]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hpos : 0 ≤ 1 / softLogScale σ n ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hle hpos
  have h2 := mul_le_mul_of_nonneg_left (incSqRatio hℓ) (mul_nonneg hC0 (sq_nonneg (b - a)))
  have e : 1 / softLogScale σ n ^ 2 * (C * (1 + softLogScale σ n) ^ 2 * (b - a) ^ 2)
      = (C * (b - a) ^ 2) * ((1 + softLogScale σ n) ^ 2 / softLogScale σ n ^ 2) := by
    ring
  linarith

/-- **Modulus of continuity of the scaled first pair statistic** `BN_t/√ℓ_N` on `[0,T]`
(pair statistic only: no mass or softBeta term). -/
theorem inc_first_modulus {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {ε : ℝ} (he : 0 < ε) {δ : ℝ≥0∞} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      productLaw f 0 N {Z : Config N | ∃ s t : softTimeInterval T, s ≤ t ∧ dist s t < r ∧
        ε < |exactCoulombLeadingBN D N t.1 Z / Real.sqrt (softLogScale σ N)
          - exactCoulombLeadingBN D N s.1 Z / Real.sqrt (softLogScale σ N)|} ≤ δ := by
  haveI hprob : ∀ n : ℕ, IsProbabilityMeasure (productLaw f 0 n) := incProb D
  obtain ⟨C, hC0, N1, hN1⟩ := incEventualN D T
  have hcont : ∀ (n : ℕ) (z : Config n), Continuous (fun t : Set.Icc (0:ℝ) T =>
      if N1 ≤ n then exactCoulombLeadingBN D n t.1 z / Real.sqrt (softLogScale σ n) else 0) := by
    intro n z
    by_cases h : N1 ≤ n
    · simp only [if_pos h]
      have hB : ContinuousOn (fun t => exactCoulombLeadingBN D n t z) (softTimeInterval T) :=
        continuousOn_exactCoulombLeadingBN D n hT z
      exact continuousOn_iff_continuous_restrict.mp (hB.div_const _)
    · simp only [if_neg h]
      exact continuous_const
  have hbound : ∀ (n : ℕ) (s t : Set.Icc (0:ℝ) T),
      Integrable (fun z : Config n =>
        ((if N1 ≤ n then exactCoulombLeadingBN D n t.1 z / Real.sqrt (softLogScale σ n) else 0)
          - (if N1 ≤ n then exactCoulombLeadingBN D n s.1 z / Real.sqrt (softLogScale σ n) else 0)) ^ 4)
        (productLaw f 0 n) ∧
      ∫ z : Config n, ((if N1 ≤ n then exactCoulombLeadingBN D n t.1 z / Real.sqrt (softLogScale σ n) else 0)
          - (if N1 ≤ n then exactCoulombLeadingBN D n s.1 z / Real.sqrt (softLogScale σ n) else 0)) ^ 4
          ∂(productLaw f 0 n)
        ≤ 4 * C * dist s t ^ 2 := by
    intro n s t
    by_cases h : N1 ≤ n
    · simp only [if_pos h]
      obtain ⟨hC4, _, hℓ1, _⟩ := hN1 n h
      rcases le_total s t with hst | hst
      · obtain ⟨hi, hle⟩ := incScaledPair D hC0 hℓ1 hC4 s.2.1 hst (t.2.2.trans hT)
        have hd2 : dist s t ^ 2 = (t.1 - s.1) ^ 2 := by
          rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
          ring
        rw [hd2]
        exact ⟨hi, hle⟩
      · obtain ⟨hi, hle⟩ := incScaledPair D hC0 hℓ1 hC4 t.2.1 hst (s.2.2.trans hT)
        have e : (fun z : Config n =>
            (exactCoulombLeadingBN D n t.1 z / Real.sqrt (softLogScale σ n)
              - exactCoulombLeadingBN D n s.1 z / Real.sqrt (softLogScale σ n)) ^ 4)
            = fun z : Config n =>
              (exactCoulombLeadingBN D n s.1 z / Real.sqrt (softLogScale σ n)
              - exactCoulombLeadingBN D n t.1 z / Real.sqrt (softLogScale σ n)) ^ 4 := by
          funext z
          ring
        have hd2 : dist s t ^ 2 = (s.1 - t.1) ^ 2 := by
          rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
        rw [e, hd2]
        exact ⟨hi, hle⟩
    · simp only [if_neg h, sub_self]
      refine ⟨by simpa using (integrable_const (0:ℝ) :
        Integrable (fun _ : Config n => (0:ℝ)) (productLaw f 0 n)), ?_⟩
      simp only [zero_pow (by norm_num : (4:ℕ) ≠ 0), integral_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hC0) (sq_nonneg _)
  obtain ⟨r, hr, hmod⟩ := lead_modulus_fourth (μ := fun n => productLaw f 0 n) hTpos
    (fun n z t => if N1 ≤ n then exactCoulombLeadingBN D n t.1 z / Real.sqrt (softLogScale σ n) else 0)
    hcont (mul_nonneg (by norm_num) hC0) hbound he hd
  refine ⟨r, hr, ?_⟩
  filter_upwards [eventually_ge_atTop N1] with n hn
  have h := hmod n
  simp only [if_pos hn] at h
  exact h

end RieszChaos.ProofsB
