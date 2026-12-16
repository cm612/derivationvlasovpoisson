module

public import CoulombCutoff.Short.S2Log.Stopping
public import CoulombCutoff.Short.S2Log.ExceptionalTimes
public import CoulombCutoff.Short.S2Log.Velocities
public import CoulombCutoff.Short.S2Log.Mesh
public import CoulombCutoff.Short.S2Log.Centred
public import CoulombCutoff.Short.S1Intro.LogBound
public import CoulombCutoff.Short.S2Log.Score
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S2Log.Exponents
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Integration of `eq:centred` and one bootstrap step (Theorem 1, step 6)

Realises step 6 of the proof of rev4 Theorem 1 and R4.2.8 (node A.S2.13):
`|λ(t) - λ(s)| ≤ o(p) + 3 C B p (t - s)`, so that the stop is excluded for `t - s ≤ 1/(6C)`;
starting with `B = 1` and doubling `B` finitely many times gives `eq:log` on `[0,T]`.

Lean form: (i) `increment_bound_of_exceptional_times`: the real-analysis integration, for a
`C¹` function `g` (here `λ(·, Z₀)`) and a function `q` (here `P(·, Φ_· Z₀)`) with
`q t - q s = ∫_s^t Q̃` (`Q̃ = Q(·, Φ_· Z₀)`, interval integrable, `|Q̃| ≤ Lq`; F31) such that
`Q̃` is within `a` of `g'` outside an exceptional set of small measure; (ii) `bootstrap_step`, the
probabilistic one-step statement from `FixedTimeEstimate`: there is `τ₀ > 0` such that for every
`β ≥ 1` and `D > 0` the event `{λ(s) ≤ βp, ∃ t ∈ [s, s + τ₀], |λ(t) - λ(s)| > βp}` has
`initialLaw` measure `≤ C_D N^{-D}`, uniformly in the deterministic start time `s ∈ [0, T]`.
The assembly of the finitely many steps (Q4, Q6: bookkeeping of `A = 3B`, the number of
doublings `⌈T/τ₀⌉`) is `log_bound_of_fixed_time`.  Differs from the paper (Q6): the chaining of
exceptional events is made explicit there; here the step is for each `β` separately.

Proof of `bootstrap_step` (Lean form of step 6): `τ₀ = 1/(1 + 18|C|)`; for `β ≥ 1` use `A = 9β/2`,
`δ = β/16` in `FixedTimeEstimate` (with `ψ = score f`, `score_boundedC1_family`) and the stopping
level `2 β₂ p`, `β₂ = 3β/2`.  `bootstrap_event_le` is the abstract probabilistic core: outside
(i) large initial velocities, (ii) the stopped mesh event `sup_P_small_on_mesh_stopped` and
(iii) the exceptional-time event (`exceptional_times_small`), the first exit time `t₁` of
`|λ - λ(s)|` from `[0, βp]` satisfies `|λ(t₁) - λ(s)| < βp` by `increment_bound_of_exceptional_times`,
a contradiction.  The change of measure is applied only on the slices `{λ(t) < 2β₂p, (t,Z(t)) ∈ G}`,
so joint measurability of that event (`measurableSet_exceptional`) is all that is needed for
Fubini–Markov.  Differs from the paper: the stopped form of the mesh lemma
(`sup_P_small_on_mesh_stopped`, a copy of `sup_P_small_on_mesh` whose event only asks `λ < 2β₂p`
up to the time `u` at which `|P|` is large) is proved here since the stop is random; no
stopping-time machinery.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- First exit time (A.S2.13): if `g` is continuous on `[s, b]` and `|g t - g s| > r > 0` for some
`t ∈ [s, b]`, there is a first time `t₁` with `|g t₁ - g s| = r`, and `|g u - g s| < r` before it. -/
theorem exists_exit_time {g : ℝ → ℝ} {s b r : ℝ} (hg : ContinuousOn g (Set.Icc s b))
    (hr : 0 < r) (h : ∃ t ∈ Set.Icc s b, r < |g t - g s|) :
    ∃ t₁ ∈ Set.Icc s b, |g t₁ - g s| = r ∧ ∀ u ∈ Set.Ico s t₁, |g u - g s| < r := by
  obtain ⟨t, ht, htr⟩ := h
  have hsb : s ≤ b := ht.1.trans ht.2
  have hφ : ContinuousOn (fun u => |g u - g s|) (Set.Icc s b) :=
    (hg.sub continuousOn_const).abs
  set S : Set ℝ := Set.Icc s b ∩ (fun u => |g u - g s|) ⁻¹' Set.Ici r with hS
  have hSc : IsClosed S := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t, ht, htr.le⟩
  have hSbdd : BddBelow S := ⟨s, fun u hu => hu.1.1⟩
  have h1 : sInf S ∈ S := hSc.csInf_mem hSne hSbdd
  have hlow : ∀ u ∈ S, sInf S ≤ u := fun u hu => csInf_le hSbdd hu
  refine ⟨sInf S, h1.1, ?_, ?_⟩
  · have hs1 : s ≤ sInf S := h1.1.1
    have hφ' : ContinuousOn (fun u => |g u - g s|) (Set.Icc s (sInf S)) :=
      hφ.mono (Set.Icc_subset_Icc_right h1.1.2)
    have hivt := intermediate_value_Icc hs1 hφ' (show r ∈ Set.Icc (|g s - g s|) (|g (sInf S) - g s|) by
      simp only [sub_self, abs_zero]; exact ⟨hr.le, h1.2⟩)
    obtain ⟨u, hu, hur⟩ := hivt
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.trans h1.1.2⟩, by simp only [Set.mem_preimage, Set.mem_Ici]; exact hur.ge⟩
    have : u = sInf S := le_antisymm hu.2 (hlow u huS)
    rw [← this]; exact hur
  · intro u hu
    by_contra hcon
    push Not at hcon
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans h1.1.2⟩, hcon⟩
    exact absurd (hlow u huS) (not_le.2 hu.2)

/-- Joint continuity of the particle flow `(t, Z) ↦ Φ t Z` (A.I1.4) for the cutoff kernel. -/
theorem continuous_particleFlow {N : ℕ} {ω : ℝ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (hN : 1 ≤ N) :
    Continuous (fun p : ℝ × Config N => Φ p.1 p.2) := by
  have hε : 0 < shortCutoff N := by
    unfold shortCutoff; have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  have hF := (isParticleFlow_iff_isFlow _ Φ).1 hΦ
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (shortCutoff N ^ 3)⁻¹)) (particleField (maxCutoffKernel ω (shortCutoff N)) : Config N → Config N) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z Z'
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact particleField_sub_le hε hC₀ hK Z Z'
  exact continuous_flow hL hF

/-- The initial law of a short datum is a probability measure. -/
theorem isProbabilityMeasure_initialLaw {c M B : ℝ} {fin : Phase → ℝ}
    (h : IsShortDatum c M B fin) (N : ℕ) : IsProbabilityMeasure (initialLaw fin N) := by
  have h1 : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable
        (Filter.Eventually.of_forall fun z => (h.pos z).le), h.integral_eq_one]
    simp
  unfold initialLaw
  infer_instance

/-- The law of `Z(t)` has density `F_N(t, ·)` (A.I2.5), for the cutoff flow of a short datum. -/
theorem law_particleFlow {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin)
    {N : ℕ} {ω : ℝ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (hN : 1 ≤ N) (t : ℝ) :
    (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z)) := by
  have hε : 0 < shortCutoff N := by
    unfold shortCutoff; have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  exact law_eq_withDensity_jointDensity hε hC₀ hK hΦ h.contDiff.continuous.measurable
    (fun z => (h.pos z).le) t

/-- `initialLaw ≪ volume` for a short datum. -/
theorem initialLaw_absolutelyContinuous {c M B : ℝ} {fin : Phase → ℝ}
    (h : IsShortDatum c M B fin) (N : ℕ) :
    initialLaw fin N ≪ (volume : Measure (Config N)) := by
  rw [initialLaw_eq_withDensity h.contDiff.continuous.measurable]
  exact withDensity_absolutelyContinuous _ _

/-- Joint measurability of the exceptional event `{(t, Z₀) | λ(t) < a, (t, Φ_t Z₀) ∈ G}`. -/
theorem measurableSet_exceptional {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin)
    {N : ℕ} {ω : ℝ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (hN : 1 ≤ N)
    {f : ℝ → Phase → ℝ} (hfm : Measurable (fun p : ℝ × Phase => f p.1 p.2))
    {G : Set (ℝ × Config N)} (hG : MeasurableSet G) (a : ℝ) :
    MeasurableSet {x : ℝ × Config N | logRatio Φ f fin x.1 x.2 < a ∧ (x.1, Φ x.1 x.2) ∈ G} := by
  have hc := (continuous_particleFlow hΦ hN).measurable
  have hfinm : Measurable fin := h.contDiff.continuous.measurable
  have h1 : Measurable (fun x : ℝ × Config N => Φ x.1 x.2) := hc
  have h2 : Measurable (fun x : ℝ × Config N => Φ (-x.1) (Φ x.1 x.2)) :=
    hc.comp (measurable_fst.neg.prodMk h1)
  have hJ : Measurable (fun x : ℝ × Config N => jointDensity Φ fin x.1 (Φ x.1 x.2)) :=
    Finset.measurable_prod _ fun i _ => hfinm.comp ((measurable_pi_apply i).comp h2)
  have hF : Measurable (fun x : ℝ × Config N => ∏ i, f x.1 ((Φ x.1 x.2) i)) :=
    Finset.measurable_prod _ fun i _ =>
      hfm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp h1))
  refine MeasurableSet.inter (s₁ := {x : ℝ × Config N | logRatio Φ f fin x.1 x.2 < a})
    (s₂ := {x : ℝ × Config N | (x.1, Φ x.1 x.2) ∈ G}) ?_ (hG.preimage (measurable_fst.prodMk h1))
  exact measurableSet_lt ((Real.measurable_log.comp hJ).sub (Real.measurable_log.comp hF))
    measurable_const


/-- rev4 Theorem 1, step 5 (A.S2.12), stopped form of `sup_P_small_on_mesh`: `|P(u)| ≤ 2 δ p` for every `u ∈ [s,T]` such that `λ < 2βp` on `[s,u]`, except on an
event of `initialLaw`-measure at most `(⌈(T-s)/h⌉ + 1) e^{(2β - A) p}`. Measurability of `f u`
(implicit in the paper: `f` is a classical solution) is a hypothesis, as in `stopped_failure_prob_le`. -/
theorem sup_P_small_on_mesh_stopped {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {ω : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {P Q : ℝ → Config N → ℝ} {G : Set (ℝ × Config N)} {T s β A δ κ h : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hβ : 1 ≤ β)
    (hδ : 0 < δ) (hh : h = δ * pScale N * (N : ℝ) ^ (-κ))
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) →
      |Q t Z| ≤ (N : ℝ) ^ κ)
    (hac : initialLaw fin N ≪ (volume : Measure (Config N)))
    (hint : ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
      ∀ s' ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s' T,
        IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s' t ∧
        P t (Φ t Z₀) - P s' (Φ s' Z₀) = ∫ r in s'..t, Q r (Φ r Z₀))
    (hvel : ∀ Z₀ : Config N, (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, ‖(Φ t Z₀ i).2‖ ≤ (N : ℝ) ^ 2)
    (hpos : ∀ u ∈ Set.Icc s T, ∀ z, 0 < f u z) (hfm : ∀ u ∈ Set.Icc s T, Measurable (f u))
    (hlaw : ∀ u ∈ Set.Icc s T, (initialLaw fin N).map (Φ u) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin u Z)))
    (hG : MeasurableSet G)
    (hmesh : ∀ u ∈ Set.Icc s T, {Z | δ * pScale N < |P u Z|} ⊆ Prod.mk u ⁻¹' G ∧
      Measure.pi (fun _ : Fin N => vlasovMeasure f u) (Prod.mk u ⁻¹' G) ≤
        ENNReal.ofReal (Real.exp (-(A * pScale N)))) :
    initialLaw fin N {Z₀ | (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) ∧
        ∃ u ∈ Set.Icc s T, (∀ r ∈ Set.Icc s u, logRatio Φ f fin r Z₀ < 2 * β * pScale N) ∧
          2 * δ * pScale N < |P u (Φ u Z₀)|} ≤
      ((⌈(T - s) / h⌉₊ + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp ((2 * β - A) * pScale N)) := by
  classical
  have hΦm := measurable_particleFlow hΦ
  set p := pScale N with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set E : Set (Config N) := {Z₀ | (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) ∧
        ∃ u ∈ Set.Icc s T, (∀ r ∈ Set.Icc s u, logRatio Φ f fin r Z₀ < 2 * β * pScale N) ∧
          2 * δ * pScale N < |P u (Φ u Z₀)|} with hE
  -- the slice bound at a single time
  have hcm : ∀ u ∈ Set.Icc s T, initialLaw fin N
      {Z₀ | logRatio Φ f fin u Z₀ < 2 * β * p ∧ (u, Φ u Z₀) ∈ G} ≤
      ENNReal.ofReal (Real.exp ((2 * β - A) * p)) := by
    intro u hu
    refine (change_of_measure_le ⟨c, M, B, hfin⟩ hG hΦm (hfm u hu) (hpos u hu) (hlaw u hu)).trans ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (2 * β * p)) * ENNReal.ofReal (Real.exp (-(A * p))) := by
          gcongr; exact (hmesh u hu).2
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  have hK1 : (1 : ENNReal) ≤ ((⌈(T - s) / h⌉₊ + 1 : ℕ) : ENNReal) := by
    exact_mod_cast Nat.le_add_left 1 _
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · -- degenerate case `N = 0`
    by_cases hne : E.Nonempty
    · obtain ⟨Z₁, hZ₁1, u₁, hu₁, hZ₁2, hu₁'⟩ := hne
      have hsub : E ⊆ {Z₀ | logRatio Φ f fin u₁ Z₀ < 2 * β * p ∧ (u₁, Φ u₁ Z₀) ∈ G} := by
        intro Z₀ _
        have hZ : Z₀ = Z₁ := by subst hN0; exact Subsingleton.elim _ _
        subst hZ
        refine ⟨hZ₁2 u₁ ⟨hu₁.1, le_rfl⟩, (hmesh u₁ hu₁).1 ?_⟩
        show δ * pScale N < |P u₁ (Φ u₁ Z₀)|
        have : 0 ≤ δ * pScale N := mul_nonneg hδ.le hp0
        linarith
      calc _ ≤ _ := measure_mono hsub
        _ ≤ _ := hcm u₁ hu₁
        _ ≤ _ := by
          calc _ = 1 * ENNReal.ofReal (Real.exp ((2 * β - A) * p)) := (one_mul _).symm
            _ ≤ _ := by gcongr
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp1 : 0 < p := Real.rpow_pos_of_pos hNpos _
  have hh0 : 0 < h := by rw [hh]; have := Real.rpow_pos_of_pos hNpos (-κ); positivity
  have hhN : h * (N : ℝ) ^ κ = δ * p := by
    rw [hh, mul_assoc, ← Real.rpow_add hNpos]; simp
  set K := ⌈(T - s) / h⌉₊ with hK
  set u' : ℕ → ℝ := fun k => min (s + k * h) T with hu'
  have hu'I : ∀ k, k ≤ K → u' k ∈ Set.Icc s T := by
    intro k _
    refine ⟨le_min (by have : 0 ≤ (k : ℝ) * h := by positivity
                       linarith) hsT, min_le_right _ _⟩
  have hae := hac.ae_le hint
  have hcover : E ≤ᵐ[initialLaw fin N] ⋃ k ∈ Finset.range (K + 1),
      {Z₀ | logRatio Φ f fin (u' k) Z₀ < 2 * β * p ∧ (u' k, Φ (u' k) Z₀) ∈ G} := by
    filter_upwards [hae] with Z₀ hZ₀ hE'
    obtain ⟨h1, u, hu, h2, hbig⟩ := hE'
    set k : ℕ := ⌊(u - s) / h⌋₊ with hk
    have h0 : 0 ≤ (u - s) / h := div_nonneg (sub_nonneg.2 hu.1) hh0.le
    have hk1 : (k : ℝ) ≤ (u - s) / h := Nat.floor_le h0
    have hk2 : (u - s) / h < k + 1 := Nat.lt_floor_add_one _
    have hm1 : (k : ℝ) * h ≤ u - s := by rwa [le_div_iff₀ hh0] at hk1
    have hm2 : u - s < (k + 1) * h := by rwa [div_lt_iff₀ hh0] at hk2
    have hkK : k ≤ K := by
      refine (Nat.floor_le_ceil _).trans (Nat.ceil_mono ?_)
      exact div_le_div_of_nonneg_right (by linarith [hu.2]) hh0.le
    have hv : u' k = s + k * h := min_eq_left (by linarith [hu.2])
    have hvI := hu'I k hkK
    rw [hv] at hvI
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    refine ⟨k, Nat.lt_succ_of_le hkK, ?_, ?_⟩
    · rw [hv]; exact h2 _ ⟨hvI.1, by linarith⟩
    · rw [hv]
      refine (hmesh _ hvI).1 ?_
      show δ * p < |P (s + k * h) (Φ (s + k * h) Z₀)|
      obtain ⟨hI, hEq⟩ := hZ₀ (s + k * h) ⟨by linarith [hvI.1], by linarith [hvI.2]⟩ u
        ⟨by linarith, hu.2⟩
      have hbd : ‖∫ r in (s + k * h)..u, Q r (Φ r Z₀)‖ ≤ (N : ℝ) ^ κ * |u - (s + k * h)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro r hr
        rw [Set.uIoc_of_le (by linarith)] at hr
        rw [Real.norm_eq_abs]
        exact hQ r ⟨by linarith [hvI.1, hr.1], hr.2.trans hu.2⟩ _
          (hvel Z₀ h1 r ⟨by linarith [hvI.1, hr.1], hr.2.trans hu.2⟩)
      have hlen : |u - (s + k * h)| ≤ h := by
        rw [abs_of_nonneg (by linarith)]; nlinarith
      have hpow : 0 ≤ (N : ℝ) ^ κ := Real.rpow_nonneg hNpos.le _
      rw [Real.norm_eq_abs, ← hEq] at hbd
      have h3 : (N : ℝ) ^ κ * |u - (s + k * h)| ≤ δ * p := by
        calc _ ≤ (N : ℝ) ^ κ * h := mul_le_mul_of_nonneg_left hlen hpow
          _ = δ * p := by rw [mul_comm]; exact hhN
      have h4 := abs_sub_abs_le_abs_sub (P u (Φ u Z₀)) (P (s + k * h) (Φ (s + k * h) Z₀))
      have : 2 * δ * p < |P u (Φ u Z₀)| := hbig
      linarith
  calc initialLaw fin N E ≤ _ := measure_mono_ae hcover
    _ ≤ ∑ k ∈ Finset.range (K + 1), initialLaw fin N
          {Z₀ | logRatio Φ f fin (u' k) Z₀ < 2 * β * p ∧ (u' k, Φ (u' k) Z₀) ∈ G} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (Real.exp ((2 * β - A) * p)) :=
        Finset.sum_le_sum fun k hk => hcm _ (hu'I k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    _ = _ := by simp



/-- Integration along a trajectory (R4.2.8; A.S2.13): if `g' = g` is within `a` of `Q̃` off a
measurable set `E` of measure `≤ η`, `|g'| ≤ L`, `|Q̃| ≤ Lq` on `[s,t]`, `Q̃` is interval
integrable and `q t - q s = ∫_s^t Q̃`, then
`|(g t - g s) - (q t - q s)| ≤ a (t - s) + (L + Lq) η`. -/
theorem increment_bound_of_exceptional_times {g q g' Qt : ℝ → ℝ} {s t a L Lq η : ℝ} (hst : s ≤ t)
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hLq : 0 ≤ Lq) (hη : 0 ≤ η)
    (hg : ∀ u ∈ Set.Icc s t, HasDerivAt g (g' u) u) (hgL : ∀ u ∈ Set.Icc s t, |g' u| ≤ L)
    (hQint : IntervalIntegrable Qt volume s t) (hq : q t - q s = ∫ r in s..t, Qt r)
    (hQL : ∀ u ∈ Set.Icc s t, |Qt u| ≤ Lq) {E : Set ℝ} (hE : MeasurableSet E)
    (hEη : volume E ≤ ENNReal.ofReal η)
    (hgood : ∀ u ∈ Set.Icc s t \ E, |g' u - Qt u| ≤ a) :
    |(g t - g s) - (q t - q s)| ≤ a * (t - s) + (L + Lq) * η := by
  -- `g'` is a.e. equal to `deriv g` on `[s, t]`, hence measurable there, and bounded
  have hcongr : ∀ u ∈ Set.Icc s t, g' u = deriv g u := fun u hu => (hg u hu).deriv.symm
  have hmeas : AEStronglyMeasurable g' (volume.restrict (Set.Ioc s t)) := by
    have h1 : AEStronglyMeasurable (deriv g) (volume.restrict (Set.Ioc s t)) :=
      (measurable_deriv g).aestronglyMeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact (hcongr u ⟨hu.1.le, hu.2⟩).symm
  have hg'int : IntervalIntegrable g' volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine Integrable.of_bound (C := L) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simpa using hgL u ⟨hu.1.le, hu.2⟩
  have hFTC : g t - g s = ∫ r in s..t, g' r :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => hg u (by rwa [Set.uIcc_of_le hst] at hu)) hg'int).symm
  have hdiff : (g t - g s) - (q t - q s) = ∫ r in s..t, (g' r - Qt r) := by
    rw [hFTC, hq, intervalIntegral.integral_sub hg'int hQint]
  -- the dominating function
  set B : ℝ → ℝ := fun u => a + (L + Lq) * E.indicator (fun _ => (1 : ℝ)) u with hB
  have hBint : IntervalIntegrable B volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    exact (integrable_const a).add (((integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc s t))).indicator hE).const_mul _)
  have hbound : ‖∫ r in s..t, (g' r - Qt r)‖ ≤ ∫ r in s..t, B r := by
    apply intervalIntegral.norm_integral_le_of_norm_le hst _ hBint
    filter_upwards with u hu
    have hu' : u ∈ Set.Icc s t := ⟨hu.1.le, hu.2⟩
    by_cases huE : u ∈ E
    · simp only [hB, Set.indicator_of_mem huE, Real.norm_eq_abs]
      have := abs_sub (g' u) (Qt u)
      have h1 := hgL u hu'
      have h2 := hQL u hu'
      nlinarith
    · simp only [hB, Set.indicator_of_notMem huE, Real.norm_eq_abs]
      have := hgood u ⟨hu', huE⟩
      simpa using this
  have hBval : ∫ r in s..t, B r ≤ a * (t - s) + (L + Lq) * η := by
    rw [intervalIntegral.integral_of_le hst]
    have hI1 : IntegrableOn (fun _ : ℝ => a) (Set.Ioc s t) volume := by
      exact integrableOn_const (by simp)
    have hI2 : IntegrableOn (fun u => (L + Lq) * E.indicator (fun _ => (1 : ℝ)) u)
        (Set.Ioc s t) volume :=
      (((integrable_const (1 : ℝ) (μ := volume.restrict (Set.Ioc s t))).indicator hE).const_mul _)
    simp only [hB]
    rw [integral_add hI1 hI2, integral_const_mul, integral_const]
    have hind : ∫ x in Set.Ioc s t, E.indicator (fun _ => (1 : ℝ)) x
        = (volume.restrict (Set.Ioc s t)).real E := by
      rw [integral_indicator hE]; simp
    have hEreal : (volume.restrict (Set.Ioc s t)).real E ≤ η := by
      have h1 : (volume.restrict (Set.Ioc s t)) E ≤ ENNReal.ofReal η :=
        (Measure.restrict_apply_le _ _).trans hEη
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal hη] at h2
    have hu : (volume.restrict (Set.Ioc s t)).real Set.univ = t - s := by
      simp [Measure.real, Real.volume_Ioc, hst]
    rw [hind, hu, smul_eq_mul, mul_comm]
    nlinarith
  rw [hdiff, ← Real.norm_eq_abs]
  exact hbound.trans hBval


/-- Probabilistic core of one bootstrap step (A.S2.13, step 6), for abstract objects: `D` is the
derivative of `λ` along the flow, `R` the centred sum `𝓡`, `P, Q, G` as in `FixedTimeEstimate`.
Outside the union of (i) large initial velocities, (ii) the stopped mesh event of
`sup_P_small_on_mesh_stopped` and (iii) the event that the exceptional times in `[s, b]` have
length `> q`, the exit time `t₁` of `|λ - λ(s)|` from `[0, βp]` cannot occur before `s + τ₀`,
by integration of `eq:centred` (`increment_bound_of_exceptional_times`). -/
theorem bootstrap_event_le {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {ω : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} (hN : 1 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {T s β β₂ A δ κ h τ₀ Cf C₁ L : ℝ}
    (hfm : Measurable (fun p : ℝ × Phase => f p.1 p.2))
    (hpos : ∀ u ∈ Set.Icc (0 : ℝ) T, ∀ z, 0 < f u z)
    {D R P Q : ℝ → Config N → ℝ} {G : Set (ℝ × Config N)}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hβ : 1 ≤ β) (hββ₂ : β < β₂) (hτ : 0 < τ₀) (hδ : 0 < δ)
    (hh : h = δ * pScale N * (N : ℝ) ^ (-κ)) (hA : 2 * β₂ < A) (hC₁ : 0 ≤ C₁)
    (hD : ∀ Z₀ : Config N, ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun r => logRatio Φ f fin r Z₀) (D t (Φ t Z₀)) t)
    (hDL : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, |D t Z| ≤ L)
    (hDR : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, |D t Z - R t Z| ≤ C₁)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) →
      |Q t Z| ≤ (N : ℝ) ^ κ)
    (hint : ∀ᵐ Z₀ ∂(volume : Measure (Config N)),
      ∀ s' ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s' T,
        IntervalIntegrable (fun r => Q r (Φ r Z₀)) volume s' t ∧
        P t (Φ t Z₀) - P s' (Φ s' Z₀) = ∫ r in s'..t, Q r (Φ r Z₀))
    (hvel : ∀ Z₀ : Config N, (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, ‖(Φ t Z₀ i).2‖ ≤ (N : ℝ) ^ 2)
    (hG : MeasurableSet G)
    (hbad : ∀ t ∈ Set.Icc (0 : ℝ) T,
      {Z | δ * pScale N < |P t Z| ∨ Cf * A * pScale N < |R t Z - Q t Z|} ⊆ Prod.mk t ⁻¹' G ∧
      Measure.pi (fun _ : Fin N => vlasovMeasure f t) (Prod.mk t ⁻¹' G) ≤
        ENNReal.ofReal (Real.exp (-(A * pScale N))))
    (hsmall : 4 * δ * pScale N + (C₁ + |Cf| * A * pScale N) * τ₀ +
      (L + (N : ℝ) ^ κ) * Real.exp (-(A - 2 * β₂) * pScale N / 2) < β * pScale N) :
    initialLaw fin N {Z₀ | logRatio Φ f fin s Z₀ ≤ β * pScale N ∧
        ∃ t ∈ Set.Icc s (min T (s + τ₀)),
          β * pScale N < |logRatio Φ f fin t Z₀ - logRatio Φ f fin s Z₀|} ≤
      initialLaw fin N {Z₀ | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} +
        ((⌈(T - s) / h⌉₊ + 1 : ℕ) : ENNReal) * ENNReal.ofReal (Real.exp ((2 * β₂ - A) * pScale N)) +
        ENNReal.ofReal (T * Real.exp (-(A - 2 * β₂) * pScale N / 2)) := by
  classical
  haveI := isProbabilityMeasure_initialLaw hfin N
  set p := pScale N with hp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hp0 : 0 < p := Real.rpow_pos_of_pos hNpos _
  set b := min T (s + τ₀) with hb
  have hsb : s ≤ b := le_min hsT (by linarith)
  have hbT : b ≤ T := min_le_left _ _
  have hbs : b ≤ s + τ₀ := min_le_right _ _
  set q := Real.exp (-(A - 2 * β₂) * p / 2) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq2 : q ^ 2 = Real.exp ((2 * β₂ - A) * p) := by
    rw [hq, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  set Ej : Set (ℝ × Config N) :=
    {x | logRatio Φ f fin x.1 x.2 < 2 * β₂ * p ∧ (x.1, Φ x.1 x.2) ∈ G} with hEj
  have hEjm : MeasurableSet Ej := measurableSet_exceptional hfin hΦ hN hfm hG _
  have hΦm := measurable_particleFlow hΦ
  have hfmu : ∀ u, Measurable (f u) := fun u => hfm.comp measurable_prodMk_left
  have hlaw := law_particleFlow hfin hΦ hN
  have hI0 : ∀ u ∈ Set.Icc s T, u ∈ Set.Icc (0 : ℝ) T := fun u hu => ⟨hs.trans hu.1, hu.2⟩
  have hslice : ∀ t ∈ Set.Icc s b, initialLaw fin N {Z₀ | (t, Z₀) ∈ Ej} ≤
      ENNReal.ofReal (q ^ 2) := by
    intro t ht
    have ht' : t ∈ Set.Icc s T := ⟨ht.1, ht.2.trans hbT⟩
    refine (change_of_measure_le ⟨c, M, B, hfin⟩ hG hΦm (hfmu t) (hpos t (hI0 t ht'))
      (hlaw t)).trans ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (2 * β₂ * p)) * ENNReal.ofReal (Real.exp (-(A * p))) := by
          gcongr; exact (hbad t (hI0 t ht')).2
      _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hq2]; congr 2; ring
  have hX := exceptional_times_small (initialLaw fin N) hEjm hsb hq0 hslice
  have hM := sup_P_small_on_mesh_stopped (T := T) (s := s) (β := β₂) (A := A) (δ := δ) (κ := κ)
    (h := h) hfin hΦ (P := P) (Q := Q) (G := G) hs hsT (by linarith) hδ hh
    (fun t ht Z hZ => hQ t ht Z hZ) (initialLaw_absolutelyContinuous hfin N) hint hvel
    (fun u hu z => hpos u (hI0 u hu) z) (fun u _ => hfmu u) (fun u _ => hlaw u) hG
    (fun u hu => ⟨fun Z hZ => (hbad u (hI0 u hu)).1 (Or.inl hZ), (hbad u (hI0 u hu)).2⟩)
  have hae := (initialLaw_absolutelyContinuous hfin N).ae_le hint
  set V : Set (Config N) := {Z₀ | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} with hV
  set M₁ : Set (Config N) := {Z₀ | (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) ∧
        ∃ u ∈ Set.Icc s T, (∀ r ∈ Set.Icc s u, logRatio Φ f fin r Z₀ < 2 * β₂ * pScale N) ∧
          2 * δ * pScale N < |P u (Φ u Z₀)|} with hM₁
  set X : Set (Config N) := {x | ENNReal.ofReal q <
    volume {t | t ∈ Set.Icc s b ∧ (t, x) ∈ Ej}} with hXdef
  have hsub : {Z₀ | logRatio Φ f fin s Z₀ ≤ β * p ∧ ∃ t ∈ Set.Icc s b,
      β * p < |logRatio Φ f fin t Z₀ - logRatio Φ f fin s Z₀|} ≤ᵐ[initialLaw fin N]
      (V ∪ M₁ ∪ X : Set (Config N)) := by
    filter_upwards [hae] with Z₀ hZ₀ hBad
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨hVn, hM1n⟩, hXn⟩ := hcon
    have hVn' : ∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ) := fun i => not_lt.1 fun hlt => hVn ⟨i, hlt⟩
    obtain ⟨hl0, t, ht, htbig⟩ := hBad
    have hcont : ContinuousOn (fun r => logRatio Φ f fin r Z₀) (Set.Icc s b) := fun r hr =>
      (hD Z₀ r ⟨hs.trans hr.1, hr.2.trans hbT⟩).continuousAt.continuousWithinAt
    obtain ⟨t₁, ht₁, ht₁eq, hbefore⟩ := exists_exit_time hcont (by positivity) ⟨t, ht, htbig⟩
    have hst : s ≤ t₁ := ht₁.1
    have hle : ∀ u ∈ Set.Icc s t₁, |logRatio Φ f fin u Z₀ - logRatio Φ f fin s Z₀| ≤ β * p := by
      intro u hu
      rcases hu.2.eq_or_lt with rfl | hlt
      · exact ht₁eq.le
      · exact (hbefore u ⟨hu.1, hlt⟩).le
    have hlt : ∀ r ∈ Set.Icc s t₁, logRatio Φ f fin r Z₀ < 2 * β₂ * p := by
      intro r hr
      have h1 := (abs_le.1 (hle r hr)).2
      nlinarith
    have hP : ∀ u ∈ Set.Icc s t₁, |P u (Φ u Z₀)| ≤ 2 * δ * p := by
      intro u hu
      by_contra hcon
      exact hM1n ⟨hVn', u, ⟨hu.1, hu.2.trans (ht₁.2.trans hbT)⟩,
        fun r hr => hlt r ⟨hr.1, hr.2.trans hu.2⟩, not_le.1 hcon⟩
    have ht₁T : t₁ ≤ T := ht₁.2.trans hbT
    have hsI : s ∈ Set.Icc (0 : ℝ) T := ⟨hs, hsT⟩
    have hL0 : 0 ≤ L := (abs_nonneg _).trans (hDL s hsI (Φ s Z₀))
    have hQ0 : 0 ≤ (N : ℝ) ^ κ := Real.rpow_nonneg hNpos.le _
    set Eset : Set ℝ := {t | t ∈ Set.Icc s b ∧ (t, Z₀) ∈ Ej} ∪ {t₁} with hEset
    have hEm : MeasurableSet Eset :=
      (measurableSet_Icc.inter (hEjm.preimage measurable_prodMk_right)).union
        (measurableSet_singleton _)
    have hEη : volume Eset ≤ ENNReal.ofReal q := by
      refine (measure_union_le _ _).trans ?_
      have : volume {t | t ∈ Set.Icc s b ∧ (t, Z₀) ∈ Ej} ≤ ENNReal.ofReal q := not_lt.1 hXn
      simpa using this
    have hgood : ∀ u ∈ Set.Icc s t₁ \ Eset,
        |D u (Φ u Z₀) - Q u (Φ u Z₀)| ≤ C₁ + |Cf| * A * p := by
      intro u ⟨hu, huE⟩
      have hub : u ∈ Set.Icc s b := ⟨hu.1, hu.2.trans ht₁.2⟩
      have huEj : (u, Z₀) ∉ Ej := fun hh => huE (Or.inl ⟨hub, hh⟩)
      have huG : (u, Φ u Z₀) ∉ G := fun hG' => huEj ⟨hlt u hu, hG'⟩
      have huI : u ∈ Set.Icc (0 : ℝ) T := ⟨hs.trans hu.1, hu.2.trans ht₁T⟩
      have hRQ : |R u (Φ u Z₀) - Q u (Φ u Z₀)| ≤ Cf * A * p := by
        by_contra hcon
        exact huG ((hbad u huI).1 (Or.inr (not_le.1 hcon)))
      have hA0 : 0 ≤ A := by linarith
      have h3 : Cf * A * p ≤ |Cf| * A * p := by
        have := le_abs_self Cf
        have : 0 ≤ A * p := by positivity
        nlinarith
      have h4 := abs_sub_le (D u (Φ u Z₀)) (R u (Φ u Z₀)) (Q u (Φ u Z₀))
      have h5 := hDR u huI (Φ u Z₀)
      linarith
    have haN : 0 ≤ C₁ + |Cf| * A * p := by
      have : 0 ≤ A := by linarith
      positivity
    obtain ⟨hQint, hqeq⟩ := hZ₀ s hsI t₁ ⟨hst, ht₁T⟩
    have hinc := increment_bound_of_exceptional_times (g := fun r => logRatio Φ f fin r Z₀)
      (q := fun r => P r (Φ r Z₀)) (g' := fun r => D r (Φ r Z₀))
      (Qt := fun r => Q r (Φ r Z₀)) (s := s) (t := t₁) (a := C₁ + |Cf| * A * p) (L := L)
      (Lq := (N : ℝ) ^ κ) (η := q) hst haN hL0 hQ0 hq0.le
      (fun u hu => hD Z₀ u ⟨hs.trans hu.1, hu.2.trans ht₁T⟩)
      (fun u hu => hDL u ⟨hs.trans hu.1, hu.2.trans ht₁T⟩ _) hQint hqeq
      (fun u hu => hQ u ⟨hs.trans hu.1, hu.2.trans ht₁T⟩ _
        (hvel Z₀ hVn' u ⟨hs.trans hu.1, hu.2.trans ht₁T⟩))
      hEm hEη hgood
    have h6 := abs_sub_abs_le_abs_sub (logRatio Φ f fin t₁ Z₀ - logRatio Φ f fin s Z₀)
      (P t₁ (Φ t₁ Z₀) - P s (Φ s Z₀))
    have h7 := abs_sub (P t₁ (Φ t₁ Z₀)) (P s (Φ s Z₀))
    have h8 := hP t₁ ⟨hst, le_rfl⟩
    have h9 := hP s ⟨le_rfl, hst⟩
    have h10 : (C₁ + |Cf| * A * p) * (t₁ - s) ≤ (C₁ + |Cf| * A * p) * τ₀ := by
      have : 0 ≤ C₁ + |Cf| * A * p := by
        have : 0 ≤ A := by linarith
        positivity
      exact mul_le_mul_of_nonneg_left (by linarith [ht₁.2]) this
    have h11 : (L + (N : ℝ) ^ κ) * q ≥ (L + (N : ℝ) ^ κ) * q := le_rfl
    rw [ht₁eq] at h6
    linarith
  have hT0 : 0 ≤ T := hs.trans hsT
  calc _ ≤ initialLaw fin N (V ∪ M₁ ∪ X) := measure_mono_ae hsub
    _ ≤ initialLaw fin N (V ∪ M₁) + initialLaw fin N X := measure_union_le _ _
    _ ≤ (initialLaw fin N V + initialLaw fin N M₁) + initialLaw fin N X := by
          gcongr; exact measure_union_le _ _
    _ ≤ _ := by
          refine add_le_add (add_le_add le_rfl hM) (hX.trans (ENNReal.ofReal_le_ofReal ?_))
          exact mul_le_mul_of_nonneg_right (by linarith) hq0.le


/-- `p = N^{7/50} → ∞`. -/
theorem tendsto_pScale_atTop : Tendsto (fun N : ℕ => pScale N) atTop atTop := by
  unfold pScale
  exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

/-- Eventually `N^a e^{-b p} < ε` (for `b, ε > 0`). -/
theorem eventually_rpow_mul_exp_lt (b a ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ a * Real.exp (-(b * pScale N)) < ε :=
  (tendsto_rpow_mul_exp_neg_pScale b a hb).eventually (gt_mem_nhds hε)

/-- The number of mesh intervals is polynomially bounded: for `0 ≤ s ≤ T`, `δ > 0`, `p ≥ 1`,
`h = δ p N^{-κ}`, `⌈(T-s)/h⌉ + 1 ≤ (T/δ + 2) N^{max κ 0}`. -/
theorem mesh_count_le {T s δ κ h : ℝ} {N : ℕ} (hN : 1 ≤ N) (hs : 0 ≤ s) (hsT : s ≤ T)
    (hδ : 0 < δ) (hp : 1 ≤ pScale N) (hh : h = δ * pScale N * (N : ℝ) ^ (-κ)) :
    ((⌈(T - s) / h⌉₊ + 1 : ℕ) : ℝ) ≤ (T / δ + 2) * (N : ℝ) ^ (max κ 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT0 : 0 ≤ T := hs.trans hsT
  have hκ : (N : ℝ) ^ (-κ) * (N : ℝ) ^ κ = 1 := by
    rw [← Real.rpow_add hNpos]; simp
  have hh0 : 0 < h := by rw [hh]; have := Real.rpow_pos_of_pos hNpos (-κ); positivity
  have hx : (T - s) / h ≤ T / δ * (N : ℝ) ^ κ := by
    rw [div_le_iff₀ hh0]
    have key : T / δ * (N : ℝ) ^ κ * h = T * pScale N := by
      rw [hh]; field_simp; first | linear_combination T * hκ | linear_combination (T * pScale N) * hκ
    rw [key]; nlinarith
  have hceil := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.2 hsT) hh0.le)
  have hκ' : (N : ℝ) ^ κ ≤ (N : ℝ) ^ (max κ 0) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (max κ 0) := Real.one_le_rpow hN1 (le_max_right _ _)
  push_cast
  have h3 : T / δ * (N : ℝ) ^ κ ≤ T / δ * (N : ℝ) ^ (max κ 0) :=
    mul_le_mul_of_nonneg_left hκ' (div_nonneg hT0 hδ.le)
  nlinarith


/-- The derivative of `λ` is polynomially bounded: `|∑_i ψ_i · ΔF_i| ≤ N Ψ (ε⁻² + C)` and this is
`≤ |Ψ| (1 + |C|) N³`. -/
theorem abs_sum_inner_le {N : ℕ} (hN : 1 ≤ N) {a b : Fin N → Pos} {Ψ Cb : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ Ψ) (hb : ∀ i, ‖b i‖ ≤ (shortCutoff N ^ 2)⁻¹ + Cb) :
    |-(∑ i, inner ℝ (a i) (b i))| ≤ |Ψ| * (1 + |Cb|) * (N : ℝ) ^ (3 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := by exact_mod_cast Real.rpow_natCast (N : ℝ) 3
  have he : (shortCutoff N ^ 2)⁻¹ ≤ (N : ℝ) ^ 2 := by
    rw [shortCutoff_inv_sq N hN]
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show (51 / 50 : ℝ) ≤ (2 : ℕ) from by norm_num)
    simpa using this
  have hterm : ∀ i, |inner ℝ (a i) (b i)| ≤ |Ψ| * (1 + |Cb|) * (N : ℝ) ^ 2 := by
    intro i
    have h1 := abs_real_inner_le_norm (a i) (b i)
    have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (ha i)
    have h2 : ‖b i‖ ≤ (1 + |Cb|) * (N : ℝ) ^ 2 := by
      have := hb i
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
      nlinarith [le_abs_self Cb, abs_nonneg Cb]
    calc _ ≤ ‖a i‖ * ‖b i‖ := h1
      _ ≤ Ψ * ((1 + |Cb|) * (N : ℝ) ^ 2) :=
          mul_le_mul (ha i) h2 (norm_nonneg _) hΨ0
      _ = Ψ * (1 + |Cb|) * (N : ℝ) ^ 2 := by ring
      _ ≤ _ := by
          rw [abs_of_nonneg hΨ0]
  rw [abs_neg]
  calc _ ≤ ∑ i, |inner ℝ (a i) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, |Ψ| * (1 + |Cb|) * (N : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h3]; ring


/-- The linear map `ℓ ↦ ∇_v ℓ` from `(Phase →L ℝ)` to `Pos`: restrict a functional on phase
space to the velocity slot and take its Riesz representative. -/
noncomputable def velGrad : (Phase →L[ℝ] ℝ) →L[ℝ] Pos :=
  ((InnerProductSpace.toDual ℝ Pos).symm : (Pos →L[ℝ] ℝ) ≃ₗᵢ[ℝ] Pos).toContinuousLinearEquiv.toContinuousLinearMap
    ∘L ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inr ℝ Pos Pos))

theorem velGrad_apply (ℓ : Phase →L[ℝ] ℝ) :
    velGrad ℓ = (InnerProductSpace.toDual ℝ Pos).symm (ℓ.comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
  rfl

theorem norm_velGrad_le (ℓ : Phase →L[ℝ] ℝ) : ‖velGrad ℓ‖ ≤ ‖ℓ‖ := by
  rw [velGrad_apply, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have : ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos
  nlinarith [norm_nonneg ℓ, norm_nonneg (ContinuousLinearMap.inr ℝ Pos Pos)]


theorem gradient_slice_eq {L : Phase → ℝ} {z : Phase} (hL : DifferentiableAt ℝ L z) :
    gradient (fun v : Pos => L (z.1, v)) z.2 = velGrad (fderiv ℝ L z) := by
  have h1 : HasFDerivAt (fun v : Pos => L (z.1, v))
      ((fderiv ℝ L z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 := by
    have hh : HasFDerivAt L (fderiv ℝ L z) (z.1, z.2) := hL.hasFDerivAt
    exact hh.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  unfold gradient
  rw [h1.fderiv, velGrad_apply]

/-- The score is `velGrad ∘ fderiv (log f_t)`. -/
theorem score_eq {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ} (hb : VPBounds ω f t c' C) :
    score f t = fun z => velGrad (fderiv ℝ (fun z => Real.log (f t z)) z) := by
  funext z
  exact gradient_slice_eq (hb.logContDiff.differentiable (by norm_num) z)

/-- Auxiliary (A.S2.13; `ψ = ∇_v log f_t` is an admissible family in `FixedTimeEstimate`):
for a short datum and the classical solution, the score `score f` is a jointly continuous
bounded `C¹` family on `[-1, T+1]`, with a bound `Ψ` depending only on `ω, T, c, M, B`
(`Ψ = C` of `VPBounds`; `score = velGrad ∘ fderiv (log f_t)`). -/
theorem score_boundedC1_family :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ Ψ : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin → IsBoundedC1Family T Ψ (score f) := by
  intro ω hω T hT c hc M B
  obtain ⟨c', hc', Cb, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  refine ⟨Cb, fun fin hfin f hf h0 => ?_⟩
  have hb := hVP fin hfin f hf h0
  have hnorm1 : ‖velGrad‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun ℓ => by simpa using norm_velGrad_le ℓ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hF : ContDiff ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) := hf.contDiff
    set F : ℝ × Phase → ℝ := fun p => f p.1 p.2 with hFdef
    set Θ : (ℝ × Phase →L[ℝ] ℝ) →L[ℝ] (Phase →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ Phase (ℝ × Phase) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Phase)
      with hΘ
    have hFc : Continuous F := hF.continuous
    have hdFc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
    have hcont : ContinuousOn (fun p : ℝ × Phase => velGrad ((F p)⁻¹ • Θ (fderiv ℝ F p)))
        {p | F p ≠ 0} := by
      refine velGrad.continuous.comp_continuousOn ?_
      exact ContinuousOn.smul (ContinuousOn.inv₀ hFc.continuousOn (fun p hp => hp))
        (Θ.continuous.comp hdFc).continuousOn
    refine hcont.mono ?_ |>.congr ?_
    · rintro ⟨t, z⟩ ⟨ht, -⟩
      exact (hb t ht).pos z |>.ne'
    · rintro ⟨t, z⟩ ⟨ht, -⟩
      have hpos := (hb t ht).pos z
      have hFd : HasFDerivAt (fun z => f t z) ((fderiv ℝ F (t, z)).comp
          (ContinuousLinearMap.inr ℝ ℝ Phase)) z := by
        have hh : HasFDerivAt F (fderiv ℝ F (t, z)) (t, z) :=
          (hF.differentiable (by norm_num) (t, z)).hasFDerivAt
        exact hh.comp z (hasFDerivAt_prodMk_right t z)
      have hlog := hFd.log hpos.ne'
      show score f t z = velGrad ((f t z)⁻¹ • Θ (fderiv ℝ F (t, z)))
      rw [score_eq (hb t ht)]
      show velGrad (fderiv ℝ (fun z => Real.log (f t z)) z) = _
      rw [hlog.fderiv]
      rfl
  · intro t ht
    rw [score_eq (hb t ht)]
    exact velGrad.contDiff.comp ((hb t ht).logContDiff.fderiv_right (m := 1) (by norm_num))
  · intro t ht z
    rw [score_eq (hb t ht)]
    exact (norm_velGrad_le _).trans ((hb t ht).grad_log_le z)
  · intro t ht z
    rw [score_eq (hb t ht)]
    have hd : DifferentiableAt ℝ (fderiv ℝ (fun z => Real.log (f t z))) z :=
      ((hb t ht).logContDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z
    rw [show (fun z => velGrad (fderiv ℝ (fun z => Real.log (f t z)) z)) =
      velGrad ∘ (fderiv ℝ (fun z => Real.log (f t z))) from rfl,
      fderiv_comp z velGrad.differentiableAt hd, velGrad.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 := (hb t ht).hess_log_le z
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h2
    nlinarith [norm_nonneg (fderiv ℝ (fderiv ℝ (fun z => Real.log (f t z))) z),
      norm_nonneg (velGrad)]


/-- One bootstrap step (rev4 Theorem 1, step 6; A.S2.13): from `FixedTimeEstimate`, there is
`τ₀ > 0` such that for all `β ≥ 1`, `D > 0` there is `C_D` with, for every deterministic
`s ∈ [0,T]`,
`initialLaw {λ(s) ≤ β p, ∃ t ∈ [s, min(T, s + τ₀)], β p < |λ(t) - λ(s)|} ≤ C_D N^{-D}`. -/
theorem bootstrap_step (hfix : FixedTimeEstimate) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ β : ℝ, 1 ≤ β → ∀ D : ℝ, 0 < D → ∃ C_D : ℝ,
        ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
          IsClassicalVPSolution ω f → f 0 = fin →
          ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
            IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
            ∀ s ∈ Set.Icc (0 : ℝ) T,
              initialLaw fin N {Z₀ | logRatio Φ f fin s Z₀ ≤ β * pScale N ∧
                  ∃ t ∈ Set.Icc s (min T (s + τ₀)),
                    β * pScale N < |logRatio Φ f fin t Z₀ - logRatio Φ f fin s Z₀|} ≤
                ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) := by
  intro ω hω T hT c hc M B
  obtain ⟨c', hc', Cb, hVP⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨C₁, hC₁⟩ := score_defect_sub_Rcal_le ω hω c' hc' Cb
  obtain ⟨Ψ, hΨ⟩ := score_boundedC1_family ω hω T hT c hc M B
  obtain ⟨Cf, κ, N₁, hfx⟩ := hfix ω hω T hT c hc M B Ψ
  obtain ⟨Nv, hNv⟩ := velocities_le_of_initial T hT
  set C₁' := max C₁ 0 with hC₁'
  set τ₀ : ℝ := 1 / (1 + 18 * |Cf|) with hτ₀
  have hτpos : 0 < τ₀ := by positivity
  have hτCf : 18 * |Cf| * τ₀ ≤ 1 := by
    have : τ₀ * (1 + 18 * |Cf|) = 1 := by rw [hτ₀]; field_simp
    nlinarith [mul_nonneg hτpos.le (abs_nonneg Cf)]
  refine ⟨τ₀, hτpos, ?_⟩
  intro β hβ D hD
  have hA : 1 ≤ 9 * β / 2 := by linarith
  have hδ : 0 < β / 16 := by linarith
  obtain ⟨N₀, hN₀⟩ := hfx (9 * β / 2) hA (β / 16) hδ
  obtain ⟨CV, hCV⟩ := initial_velocities_le c hc M D hD
  set K₁ : ℝ := |Ψ| * (1 + |Cb|) with hK₁
  set κp : ℝ := max κ 0 with hκp
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ Nv ≤ N ∧ N₁ ≤ N ∧ N₀ ≤ N ∧
      4 + 4 * C₁' * τ₀ ≤ pScale N ∧
      (N : ℝ) ^ (3 : ℝ) * Real.exp (-((3 * β / 4) * pScale N)) < 1 / (2 * (K₁ + 1)) ∧
      (N : ℝ) ^ κp * Real.exp (-((3 * β / 4) * pScale N)) < 1 / 2 ∧
      (N : ℝ) ^ (D + κp) * Real.exp (-((3 * β / 2) * pScale N)) < 1 ∧
      (N : ℝ) ^ D * Real.exp (-((3 * β / 4) * pScale N)) < 1 := by
    have hK1 : 0 ≤ K₁ := by positivity
    refine (eventually_ge_atTop 2).and ((eventually_ge_atTop Nv).and ((eventually_ge_atTop N₁).and
      ((eventually_ge_atTop N₀).and ((tendsto_pScale_atTop.eventually_ge_atTop _).and
      ((eventually_rpow_mul_exp_lt (3 * β / 4) 3 _ (by positivity) (by positivity)).and
      ((eventually_rpow_mul_exp_lt (3 * β / 4) κp (1 / 2) (by positivity) (by positivity)).and
      ((eventually_rpow_mul_exp_lt (3 * β / 2) (D + κp) 1 (by positivity) (by positivity)).and
      (eventually_rpow_mul_exp_lt (3 * β / 4) D 1 (by positivity) (by positivity)))))))))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hev
  set CK : ℝ := T / (β / 16) + 2 with hCK
  set CV' : ℝ := max CV 0 with hCV'
  set C_D : ℝ := max (CV' + CK + T) (((N₂ : ℝ) + 1) ^ D) with hCD
  refine ⟨C_D, ?_⟩
  intro fin hfin f hf h0 N hN Φ hΦ s hs
  haveI := isProbabilityMeasure_initialLaw hfin N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  by_cases hNN : N₂ ≤ N
  swap
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hlt : (N : ℝ) ≤ (N₂ : ℝ) + 1 := by
      have : N < N₂ := not_le.1 hNN
      have : (N : ℝ) ≤ N₂ := by exact_mod_cast this.le
      linarith
    have hND : (N : ℝ) ^ D ≤ ((N₂ : ℝ) + 1) ^ D := Real.rpow_le_rpow hNpos.le hlt hD.le
    have hND0 : 0 < (N : ℝ) ^ D := Real.rpow_pos_of_pos hNpos _
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, le_div_iff₀ hND0]
    calc 1 * (N : ℝ) ^ D ≤ ((N₂ : ℝ) + 1) ^ D := by linarith
      _ ≤ C_D := le_max_right _ _
  obtain ⟨-, hNv', hN₁', hN₀', hp, h1, h2, h3, h4⟩ := hN₂ N hNN
  have hN1 : 1 ≤ N := by omega
  have hb := hVP fin hfin f hf h0
  have hΨb := hΨ fin hfin f hf h0
  obtain ⟨P, Q, hQb, hint, hGex⟩ := hN₀ fin hfin f hf h0 (score f) hΨb
  obtain ⟨G, hGm, hGp⟩ := hGex N hN₀'
  have hI : ∀ t ∈ Set.Icc (0 : ℝ) T, t ∈ Set.Icc (-1 : ℝ) (T + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set p := pScale N with hpdef
  have hp1 : 4 ≤ p := by nlinarith [mul_nonneg (le_max_right C₁ 0) hτpos.le]
  have hp0 : 0 < p := by linarith
  have e1 : Real.exp ((2 * (3 * β / 2) - 9 * β / 2) * p) = Real.exp (-((3 * β / 2) * p)) := by
    congr 1; ring
  have e2 : Real.exp (-(9 * β / 2 - 2 * (3 * β / 2)) * p / 2) = Real.exp (-((3 * β / 4) * p)) := by
    congr 1; ring
  have h3' : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := by exact_mod_cast Real.rpow_natCast (N : ℝ) 3
  have hq0 := Real.exp_pos (-((3 * β / 4) * p))
  have hsmall : 4 * (β / 16) * p + (C₁' + |Cf| * (9 * β / 2) * p) * τ₀ +
      (K₁ * (N : ℝ) ^ (3 : ℝ) + (N : ℝ) ^ κ) * Real.exp (-(9 * β / 2 - 2 * (3 * β / 2)) * p / 2)
      < β * p := by
    rw [e2]
    have hK1 : 0 ≤ K₁ := by positivity
    have hq1 : K₁ * (N : ℝ) ^ (3 : ℝ) * Real.exp (-((3 * β / 4) * p)) < 1 / 2 := by
      have hh : K₁ * ((N : ℝ) ^ (3 : ℝ) * Real.exp (-((3 * β / 4) * p))) ≤
          K₁ * (1 / (2 * (K₁ + 1))) := mul_le_mul_of_nonneg_left h1.le hK1
      have : K₁ * (1 / (2 * (K₁ + 1))) < 1 / 2 := by
        rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc _ = K₁ * ((N : ℝ) ^ (3 : ℝ) * Real.exp (-((3 * β / 4) * p))) := by ring
        _ ≤ _ := hh
        _ < _ := this
    have hq2 : (N : ℝ) ^ κ * Real.exp (-((3 * β / 4) * p)) < 1 / 2 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hq0.le) h2
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (le_max_left _ _)
    have hC1 : C₁' * τ₀ ≤ p / 4 - 1 := by nlinarith
    have hCf : |Cf| * (9 * β / 2) * p * τ₀ ≤ β * p / 4 := by
      have : |Cf| * τ₀ ≤ 1 / 18 := by nlinarith
      have h5 : 0 ≤ β * p := by positivity
      nlinarith
    have hβp : p / 4 ≤ β * p / 4 := by nlinarith
    nlinarith
  have hDL : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
      |-(∑ i, inner ℝ (score f t (Z i)) (forceDefect ω f t Z i))| ≤ K₁ * (N : ℝ) ^ (3 : ℝ) := by
    intro t ht Z
    have hbt := hb t (hI t ht)
    exact abs_sum_inner_le hN1 (fun i => hΨb.bound t (hI t ht) _) (fun i => by
      unfold forceDefect
      refine (norm_sub_le _ _).trans ?_
      exact add_le_add (norm_particleForce_le hω hN1 Z i) (hbt.field_le _))
  have hbound := bootstrap_event_le hfin (ω := ω) (f := f) (N := N) hN1 hΦ (T := T) (s := s)
    (β := β) (β₂ := 3 * β / 2) (A := 9 * β / 2) (δ := β / 16) (κ := κ)
    (h := β / 16 * pScale N * (N : ℝ) ^ (-κ)) (τ₀ := τ₀) (Cf := Cf) (C₁ := C₁')
    (L := K₁ * (N : ℝ) ^ (3 : ℝ))
    hf.contDiff.continuous.measurable
    (fun u hu z => (hb u (hI u hu)).pos z)
    (D := fun t Z => -(∑ i, inner ℝ (score f t (Z i)) (forceDefect ω f t Z i)))
    (R := Rcal (score f) ω f N) (P := P N) (Q := Q N) (G := G)
    hs.1 hs.2 hβ (by linarith) hτpos hδ rfl (by linarith) (le_max_right _ _)
    (fun Z₀ t ht => (logRatio_deriv hω hT hfin hf h0 hb hN hΦ Z₀).2 t ht)
    hDL
    (fun t ht Z => (hC₁ f t (hb t (hI t ht)) N hN Z).trans (le_max_left _ _))
    (hQb N hN₁') (hint N hN₁' Φ hΦ)
    (fun Z₀ hZ t ht i => hNv N hNv' ω hω Φ hΦ Z₀ hZ t ht i)
    hGm (fun t ht => hGp t ht) hsmall
  rw [e1, e2] at hbound
  have hND0 : 0 < (N : ℝ) ^ (-D) := Real.rpow_pos_of_pos hNpos _
  have hnd : (N : ℝ) ^ (-D) * (N : ℝ) ^ D = 1 := by
    rw [← Real.rpow_add hNpos]; simp
  -- (i) large initial velocities
  have hV : initialLaw fin N {Z₀ | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} ≤
      ENNReal.ofReal (CV' * (N : ℝ) ^ (-D)) :=
    (hCV B fin hfin N hN).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hND0.le))
  -- (ii) the mesh
  have hmesh : ((⌈(T - s) / (β / 16 * pScale N * (N : ℝ) ^ (-κ))⌉₊ + 1 : ℕ) : ENNReal) *
      ENNReal.ofReal (Real.exp (-((3 * β / 2) * p))) ≤
      ENNReal.ofReal (CK * (N : ℝ) ^ (-D)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcnt := mesh_count_le (T := T) (s := s) (δ := β / 16) (κ := κ)
      (h := β / 16 * pScale N * (N : ℝ) ^ (-κ)) hN1 hs.1 hs.2 hδ (by linarith) rfl
    have hkey : (N : ℝ) ^ κp * Real.exp (-((3 * β / 2) * p)) ≤ (N : ℝ) ^ (-D) := by
      have : (N : ℝ) ^ κp * Real.exp (-((3 * β / 2) * p)) =
          (N : ℝ) ^ (-D) * ((N : ℝ) ^ (D + κp) * Real.exp (-((3 * β / 2) * p))) := by
        rw [Real.rpow_add hNpos, ← mul_assoc, ← mul_assoc, hnd, one_mul]
      rw [this]
      calc _ ≤ (N : ℝ) ^ (-D) * 1 := mul_le_mul_of_nonneg_left h3.le hND0.le
        _ = _ := mul_one _
    have he0 := (Real.exp_pos (-((3 * β / 2) * p))).le
    calc _ ≤ (CK * (N : ℝ) ^ κp) * Real.exp (-((3 * β / 2) * p)) :=
          mul_le_mul_of_nonneg_right hcnt he0
      _ = CK * ((N : ℝ) ^ κp * Real.exp (-((3 * β / 2) * p))) := by ring
      _ ≤ CK * (N : ℝ) ^ (-D) := mul_le_mul_of_nonneg_left hkey (by positivity)
  -- (iii) exceptional times
  have hT3 : ENNReal.ofReal (T * Real.exp (-((3 * β / 4) * p))) ≤
      ENNReal.ofReal (T * (N : ℝ) ^ (-D)) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hT.le)
    have : Real.exp (-((3 * β / 4) * p)) = (N : ℝ) ^ (-D) * ((N : ℝ) ^ D *
        Real.exp (-((3 * β / 4) * p))) := by
      rw [← mul_assoc, hnd, one_mul]
    rw [this]
    calc _ ≤ (N : ℝ) ^ (-D) * 1 := mul_le_mul_of_nonneg_left h4.le hND0.le
      _ = _ := mul_one _
  have hCV0 : 0 ≤ CV' := le_max_right _ _
  have hCK0 : 0 ≤ CK := by positivity
  calc _ ≤ _ := hbound
    _ ≤ ENNReal.ofReal (CV' * (N : ℝ) ^ (-D)) + ENNReal.ofReal (CK * (N : ℝ) ^ (-D)) +
          ENNReal.ofReal (T * (N : ℝ) ^ (-D)) := add_le_add (add_le_add hV hmesh) hT3
    _ = ENNReal.ofReal ((CV' + CK + T) * (N : ℝ) ^ (-D)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hND0.le)
        exact le_max_left _ _

end CoulombCutoff
