module

public import RieszChaos.ProofsB.Lead.PthMain
public import RieszChaos.ProofsB.Lead.LimJ
public import RieszChaos.ProofsB.ExactCoulombLeadingDefs

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open RieszChaos RieszChaos.ProofsB RieszChaos.LimJ

namespace RieszChaos.ProofsB

/-- The regime `0 < ℓ_N`, `M / ℓ_N ≤ T0` holds for all large `N`. -/
lemma fin_good_eventually {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < softLogScale σ N ∧ M / softLogScale σ N ≤ T0 := by
  have hT0 : 0 < T0 := D.base.hT0
  have h1 : ∀ᶠ N : ℕ in atTop, max 1 (M / T0) ≤ softLogScale σ N :=
    (tendsto_softLogScale_atTop D.base.hσ0).eventually (eventually_ge_atTop _)
  filter_upwards [h1] with N hℓge
  have hℓ1 : 1 ≤ softLogScale σ N := le_trans (le_max_left _ _) hℓge
  have hℓpos : 0 < softLogScale σ N := by linarith
  refine ⟨hℓpos, ?_⟩
  have h2 : M / T0 ≤ softLogScale σ N := le_trans (le_max_right _ _) hℓge
  have h3 : M ≤ softLogScale σ N * T0 := (div_le_iff₀ hT0).mp h2
  rw [div_le_iff₀ hℓpos, mul_comm]
  exact h3

/-- Eventual equality of the path maps turns a limit in distribution into the same limit. -/
lemma fin_tid_congr {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω' : Type*} [MeasurableSpace Ω']
    {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → E}
    (X X' : (n : ℕ) → Config n → E) (hX' : ∀ n, AEMeasurable (X' n) (μ n))
    (hev : ∀ᶠ n in atTop, X' n = X n)
    (h : TendstoInDistribution X atTop Z μ ν) :
    TendstoInDistribution X' atTop Z μ ν := by
  refine ⟨hX', h.aemeasurable_limit, ?_⟩
  refine h.tendsto.congr' ?_
  filter_upwards [hev] with n hn
  rw [hn]

/-- Joint measurability of the finite-dimensional maps of two measurable path maps. -/
lemma fin_fdd_aemeas {T M : ℝ} {N : ℕ} {ν : Measure (Config N)} {d k : ℕ}
    (g : Fin d → softTimeInterval T) (g' : Fin k → softTimeInterval M)
    (X₁ : Config N → C(softTimeInterval T, ℝ)) (X₂ : Config N → C(softTimeInterval M, ℝ))
    (h₁ : AEMeasurable X₁ ν) (h₂ : AEMeasurable X₂ ν) :
    AEMeasurable (fun Z : Config N => ((fun i => X₁ Z (g i)), (fun j => X₂ Z (g' j)))) ν := by
  refine AEMeasurable.prodMk ?_ ?_
  · exact AEMeasurable.of_eval fun i =>
      ((continuous_eval_const (g i)).measurable.comp_aemeasurable h₁)
  · exact AEMeasurable.of_eval fun j =>
      ((continuous_eval_const (g' j)).measurable.comp_aemeasurable h₂)

lemma fin_div_abs_le {x s c : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c) (h : |x| ≤ c * s) :
    |x / s| ≤ c := by
  rcases hs.eq_or_lt with rfl | hpos
  · simp [hc]
  · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact h

/-- The leading scalar splits into the pair statistic and the mass part. -/
lemma fin_scaled_split {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (t : ℝ) (Z : Config N) :
    exactCoulombLeadingScaledAt D N t Z =
      exactCoulombLeadingBN D N t Z / Real.sqrt (softLogScale σ N) +
        (exactCoulombLeadingMass D N t - softLogScale σ N * softBeta f t) /
          Real.sqrt (softLogScale σ N) := by
  unfold exactCoulombLeadingScaledAt
  rw [exactCoulombLeadingTerm_eq_add]
  ring

/-- The unscaled second leading term splits into the pair statistic and the mass part. -/
lemma fin_layer_split {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (u : ℝ) (Z : Config N) :
    exactCoulombLeadingInitialLayerAt D N u Z =
      exactCoulombLeadingBN D N (u / softLogScale σ N) Z +
        exactCoulombLeadingMass D N (u / softLogScale σ N) := by
  unfold exactCoulombLeadingInitialLayerAt
  rw [exactCoulombLeadingTerm_eq_add]

lemma fin_mod_split {ε p q mt ms : ℝ} (hk : |mt - ms| ≤ ε / 2)
    (h : ε < |(p + mt) - (q + ms)|) : ε / 2 < |p - q| := by
  have e : (p + mt) - (q + ms) = (p - q) + (mt - ms) := by ring
  rw [e] at h
  have := abs_add_le (p - q) (mt - ms)
  linarith

lemma fin_mass_diff {ε mt ms κt κs : ℝ} (ha : |mt - κt| ≤ ε / 8)
    (hb : |ms - κs| ≤ ε / 8) (hd : |κt - κs| ≤ ε / 4) : |mt - ms| ≤ ε / 2 := by
  have e : mt - ms = (mt - κt) - (ms - κs) + (κt - κs) := by ring
  rw [e]
  have h1 := abs_add_le ((mt - κt) - (ms - κs)) (κt - κs)
  have h2 := abs_sub (mt - κt) (ms - κs)
  linarith

end RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB RieszChaos.LimJ in
/-- **Finite-data form of `exactCoulomb_leading_limits`.** The inputs are explicit:
the mass limits (`lim_mass_scaled`, `lim_mass_layer`), continuity and measurability of the
two leading paths, their moduli in probability, and the finite-dimensional Gaussian limit
(`gau_fdd`). The horizon is `limT T0 B`. -/
theorem fin_cond (σ T0 : ℝ) (χ : ℝ → ℝ) (B : SoftBounds)
    (hσ0 : 0 < σ) (hσ1 : σ < 1 / 6) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    (lim_mass_scaled : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (ε : ℝ), 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) (limT T0 B),
        |exactCoulombLeadingMass D N t - softLogScale σ N * softBeta f t| ≤
          ε * Real.sqrt (softLogScale σ N))
    (lim_mass_layer : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (M ε : ℝ), 0 < M → 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) M,
        |exactCoulombLeadingMass D N (u / softLogScale σ N) - softKappa f * u| ≤ ε)
    (inc_first_cont : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f),
      ∀ᶠ N : ℕ in atTop, ∀ Z : Config N,
        Continuous (fun t : softTimeInterval (limT T0 B) =>
          exactCoulombLeadingScaledAt D N t.1 Z))
    (inc_second_cont : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (M : ℝ),
      ∀ᶠ N : ℕ in atTop, ∀ Z : Config N,
        Continuous (fun u : softTimeInterval M =>
          exactCoulombLeadingInitialLayerAt D N u.1 Z))
    (inc_first_meas : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (N : ℕ),
      AEMeasurable (exactCoulombLeadingFirstPath D (T := limT T0 B) (N := N))
        (productLaw f 0 N))
    (inc_second_meas : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (M : ℝ) (N : ℕ),
      AEMeasurable (exactCoulombLeadingSecondPath D (M := M) (N := N))
        (productLaw f 0 N))
    (inc_first_mod : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (ε : ℝ), 0 < ε →
      ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
        (productLaw f 0 N) {Z : Config N | ∃ s t : softTimeInterval (limT T0 B),
          s ≤ t ∧ dist s t < r ∧
          ε < |exactCoulombLeadingBN D N t.1 Z / Real.sqrt (softLogScale σ N) -
            exactCoulombLeadingBN D N s.1 Z / Real.sqrt (softLogScale σ N)|} ≤ δ)
    (inc_second_mod : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (M ε : ℝ), 0 < M → 0 < ε →
      ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
        (productLaw f 0 N) {Z : Config N | ∃ s t : softTimeInterval M,
          s ≤ t ∧ dist s t < r ∧
          ε < |exactCoulombLeadingBN D N (t.1 / softLogScale σ N) Z -
            exactCoulombLeadingBN D N (s.1 / softLogScale σ N) Z|} ≤ δ)
    (gau_fdd : ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
      (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f) (M : ℝ), 0 < M →
      ∀ (L : SoftGaussianLimit (softBeta f) (softKappa f) (limT T0 B) M),
      letI : MeasurableSpace L.Ω := L.mΩ
      haveI : IsProbabilityMeasure L.μ := L.prob
      letI : ∀ N : ℕ, IsProbabilityMeasure (productLaw f 0 N) :=
        fun N => exactCoulombSetup_productLaw_zero_isProbability h N
      ∀ (d k : ℕ) (g : Fin d → softTimeInterval (limT T0 B))
        (g' : Fin k → softTimeInterval M)
        (O : ∀ N : ℕ, Config N → (Fin d → ℝ) × (Fin k → ℝ)),
        (∀ N : ℕ, AEMeasurable (O N) (productLaw f 0 N)) →
        (∀ᶠ N : ℕ in atTop, ∀ Z : Config N,
          O N Z = ((fun i => exactCoulombLeadingScaledAt D N (g i).1 Z),
            (fun j => exactCoulombLeadingInitialLayerAt D N (g' j).1 Z))) →
        TendstoInDistribution O atTop
          (fun ω => ((fun i => L.pathFirst ω (g i)), (fun j => L.pathSecond ω (g' j))))
          (fun N : ℕ => productLaw f 0 N) L.μ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ T0 ∧
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ)
        (h : SoftSetup σ T0 χ B f fd),
        ∀ (M : ℝ), 0 < M →
        ∀ (D : ExactCoulombSetup σ T0 χ f),
        ∀ (L : SoftGaussianLimit (softBeta f) (softKappa f) T M),
          ExactCoulombLeadingLimitConclusion h T M D L := by
  refine ⟨limT T0 B, limT_pos B hT0, limT_le_T0 T0 B, ?_⟩
  intro f fd h M hM D L
  unfold ExactCoulombLeadingLimitConclusion
  letI : MeasurableSpace L.Ω := L.mΩ
  haveI : IsProbabilityMeasure L.μ := L.prob
  letI : ∀ N : ℕ, IsProbabilityMeasure (productLaw f 0 N) :=
    fun N => exactCoulombSetup_productLaw_zero_isProbability h N
  have hT : 0 < limT T0 B := limT_pos B hT0
  -- the two leading paths are the explicit formulas for N large
  have heqX1 : ∀ᶠ N : ℕ in atTop, ∀ Z : Config N, ∀ t : softTimeInterval (limT T0 B),
      exactCoulombLeadingFirstPath D (T := limT T0 B) (N := N) Z t =
        exactCoulombLeadingScaledAt D N t.1 Z := by
    filter_upwards [inc_first_cont f fd h D] with N hN Z t
    rw [exactCoulombLeadingFirstPath_eq_of_continuous D (hN Z)]
    rfl
  have heqX2 : ∀ᶠ N : ℕ in atTop, ∀ Z : Config N, ∀ u : softTimeInterval M,
      exactCoulombLeadingSecondPath D (M := M) (N := N) Z u =
        exactCoulombLeadingInitialLayerAt D N u.1 Z := by
    filter_upwards [inc_second_cont f fd h D M, fin_good_eventually D M] with N hN hg Z u
    rw [exactCoulombLeadingSecondPath_eq_of_continuous D (hg) (hN Z)]
    rfl
  -- modulus of the first path
  have hmod₁ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop,
      (productLaw f 0 N) {z | ∃ s t : softTimeInterval (limT T0 B), s ≤ t ∧ dist s t < r ∧
        ε < |exactCoulombLeadingFirstPath D (T := limT T0 B) (N := N) z t -
          exactCoulombLeadingFirstPath D (T := limT T0 B) (N := N) z s|} ≤ δ := by
    intro ε hε δ hδ
    obtain ⟨r, hr, hEv⟩ := inc_first_mod f fd h D (ε / 2) (by linarith) δ hδ
    refine ⟨r, hr, ?_⟩
    filter_upwards [hEv, lim_mass_scaled f fd h D (ε / 4) (by linarith), heqX1] with
      N hN hmN hpath
    refine (measure_mono ?_).trans hN
    rintro Z ⟨s, t, hst, hd, hlt⟩
    refine ⟨s, t, hst, hd, ?_⟩
    have hs0 := Real.sqrt_nonneg (softLogScale σ N)
    have hc : (0 : ℝ) ≤ ε / 4 := by linarith
    have hat := fin_div_abs_le hs0 hc (hmN t.1 t.2)
    have has := fin_div_abs_le hs0 hc (hmN s.1 s.2)
    rw [hpath Z t, hpath Z s, fin_scaled_split, fin_scaled_split] at hlt
    exact fin_mod_split ((abs_sub _ _).trans (by linarith)) hlt
  -- modulus of the second path
  have hmod₂ : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop,
      (productLaw f 0 N) {z | ∃ s t : softTimeInterval M, s ≤ t ∧ dist s t < r ∧
        ε < |exactCoulombLeadingSecondPath D (M := M) (N := N) z t -
          exactCoulombLeadingSecondPath D (M := M) (N := N) z s|} ≤ δ := by
    intro ε hε δ hδ
    obtain ⟨r, hr, hEv⟩ := inc_second_mod f fd h D M (ε / 2) hM (by linarith) δ hδ
    have hρ : 0 < ε / (4 * (|softKappa f| + 1)) := by positivity
    refine ⟨min r (ε / (4 * (|softKappa f| + 1))), lt_min hr hρ, ?_⟩
    filter_upwards [hEv, lim_mass_layer f fd h D M (ε / 8) hM (by linarith), heqX2] with
      N hN hmN hpath
    refine (measure_mono ?_).trans hN
    rintro Z ⟨s, t, hst, hd, hlt⟩
    have hd' : dist s t < r := lt_of_lt_of_le hd (min_le_left _ _)
    have hdρ : dist s t < ε / (4 * (|softKappa f| + 1)) :=
      lt_of_lt_of_le hd (min_le_right _ _)
    refine ⟨s, t, hst, hd', ?_⟩
    have hdist : |t.1 - s.1| < ε / (4 * (|softKappa f| + 1)) := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hdρ
      exact hdρ
    have hkey : |softKappa f| * (ε / (4 * (|softKappa f| + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg (softKappa f)]
    have hκ : |softKappa f * t.1 - softKappa f * s.1| ≤ ε / 4 := by
      have e : softKappa f * t.1 - softKappa f * s.1 = softKappa f * (t.1 - s.1) := by ring
      rw [e, abs_mul]
      calc |softKappa f| * |t.1 - s.1| ≤ |softKappa f| * (ε / (4 * (|softKappa f| + 1))) :=
            mul_le_mul_of_nonneg_left hdist.le (abs_nonneg _)
        _ ≤ ε / 4 := hkey
    have hmt := hmN t.1 t.2
    have hms := hmN s.1 s.2
    rw [hpath Z t, hpath Z s, fin_layer_split, fin_layer_split] at hlt
    exact fin_mod_split (fin_mass_diff hmt hms hκ) hlt
  -- finite-dimensional limits of the two leading paths
  have hfdd : ∀ (d k : ℕ) (g : Fin d → softTimeInterval (limT T0 B))
      (g' : Fin k → softTimeInterval M),
      TendstoInDistribution
        (fun n z => ((fun i => exactCoulombLeadingFirstPath D (T := limT T0 B) (N := n) z (g i)),
          (fun j => exactCoulombLeadingSecondPath D (M := M) (N := n) z (g' j))))
        atTop
        (fun ω => ((fun i => (softGaussianPair L ω).1 (g i)),
          (fun j => (softGaussianPair L ω).2 (g' j))))
        (fun n : ℕ => productLaw f 0 n) L.μ := by
    intro d k g g'
    refine gau_fdd f fd h D M hM L d k g g' _ (fun n => ?_) ?_
    · exact fin_fdd_aemeas g g' _ _ (inc_first_meas f fd h D n) (inc_second_meas f fd h D M n)
    · filter_upwards [heqX1, heqX2] with n h1 h2 Z
      exact Prod.ext (funext fun i => h1 Z (g i)) (funext fun j => h2 Z (g' j))
  have hY : AEMeasurable (fun ω => softGaussianPair L ω) L.μ :=
    L.measurable_pair.aemeasurable
  exact pth_joint_process hT hM
    (fun n Z => exactCoulombLeadingFirstPath D (T := limT T0 B) (N := n) Z)
    (fun n Z => exactCoulombLeadingSecondPath D (M := M) (N := n) Z)
    (fun ω => softGaussianPair L ω)
    (fun n => inc_first_meas f fd h D n) (fun n => inc_second_meas f fd h D M n)
    hY hmod₁ hmod₂ hfdd
