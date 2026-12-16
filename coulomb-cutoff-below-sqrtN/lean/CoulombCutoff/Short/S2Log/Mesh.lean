module

public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Short.S2Log.FixedTime
public import CoulombCutoff.Short.S2Log.Stopping
public import CoulombCutoff.Infra.Flow.Density
public import CoulombCutoff.Infra.Flow.Dependence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The mesh argument (Theorem 1, step 5)

Realises step 5 of the proof of rev4 Theorem 1 (node A.S2.12): "test `P` also on a sufficiently
fine polynomial mesh starting at `s` and interpolate from the preceding mesh point to obtain
`sup |P| = o(p)` up to the stop".

Lean form: (i) `abs_le_of_mesh`, a deterministic interpolation lemma for a function whose increments are
integrals of an interval-integrable `Q̃` with `|Q̃| ≤ L` (F31: replaces "Lipschitz with derivative
at most `L` where it exists"); (ii) `sup_P_small_on_mesh`, the union bound
over the mesh `u_m = s + m h`, `h = δ p N^{-κ}`: on the event "initial velocities `≤ N`, not yet
stopped", `sup_{[s,T]} |P| > 2δ p` has `initialLaw` measure at most
`(⌈(T-s)/h⌉ + 1) e^{(2β - A) p}`, where the fixed-time smallness (`|P| > δ p` at time `u` lies in the slice `G_u` of a measurable
`G`, of mass `≤ e^{-Ap}`) at the mesh times is the hypothesis, transferred by `eq:transfer` at
level `2β`; the integral identity for `P` along the flow holds for a.e. `Z₀` (hypothesis `hint`,
with `initialLaw ≪ volume`).
The paper does not state the mesh size; the polynomial derivative bound `N^κ` of Proposition 3
(A.S4.23) fixes it.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Auxiliary: `maxCutoffKernel ω ε` is a cutoff kernel for every real `ω` (with constant `|ω|` times
the universal one); needed since the statement does not restrict `ω`. -/
theorem isCutoffKernel_maxCutoffKernel_of_pos {ω ε : ℝ} (hε : 0 < ε) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ IsCutoffKernel ω ε C₀ (maxCutoffKernel ω ε) := by
  obtain ⟨C, hC⟩ := maxCutoffKernel_isCutoffKernel
  have h1 := hC 1 (by simp) ε hε
  refine ⟨|ω| * max C 0, mul_nonneg (abs_nonneg _) (le_max_right _ _), ?_, ?_, ?_⟩
  · intro x; simp [maxCutoffKernel]
  · intro x hx; simp [maxCutoffKernel, coulombKernel, max_eq_left hx]
  · intro x y
    have e : ∀ z, maxCutoffKernel ω ε z = ω • maxCutoffKernel 1 ε z := by
      intro z; simp [maxCutoffKernel, smul_smul]
    rw [e x, e y, ← smul_sub, norm_smul, Real.norm_eq_abs]
    have := h1.lipschitz x y
    calc |ω| * ‖maxCutoffKernel 1 ε x - maxCutoffKernel 1 ε y‖ ≤ |ω| * (C * (ε ^ 3)⁻¹ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ ≤ |ω| * (max C 0 * (ε ^ 3)⁻¹ * ‖x - y‖) := by gcongr; exact le_max_left _ _
      _ = _ := by ring

/-- Auxiliary (A.I1.4): the particle flow maps `Φ u` are measurable (continuity of the flow, or
`Config 0` a singleton). -/
theorem measurable_particleFlow {N : ℕ} {ω : ℝ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (u : ℝ) : Measurable (Φ u) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.measurable
  have hε : 0 < shortCutoff N := by
    unfold shortCutoff; positivity
  obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  have hF := (isParticleFlow_iff_isFlow _ Φ).1 hΦ
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (shortCutoff N ^ 3)⁻¹)) (particleField (maxCutoffKernel ω (shortCutoff N)) : Config N → Config N) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z Z'
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact particleField_sub_le hε hC₀ hK Z Z'
  have hc := continuous_flow hL hF
  exact (hc.comp (Continuous.prodMk_right u)).measurable


/-- Interpolation (A.S2.12): if `g` has increments `g y - g x = ∫_x^y Q̃` on `[a,b]` with `Q̃`
interval integrable and `|Q̃| ≤ L` there, and `|g| ≤ δ'` on the mesh `a + m h ≤ b`, then
`|g| ≤ δ' + L h` on `[a,b]`. -/
theorem abs_le_of_mesh {g Qt : ℝ → ℝ} {a b h L δ' : ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hint : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc x b,
      IntervalIntegrable Qt volume x y ∧ g y - g x = ∫ r in x..y, Qt r)
    (hQ : ∀ u ∈ Set.Icc a b, |Qt u| ≤ L)
    (hmesh : ∀ m : ℕ, a + m * h ≤ b → |g (a + m * h)| ≤ δ') :
    ∀ u ∈ Set.Icc a b, |g u| ≤ δ' + L * h := by
  intro u hu
  set n : ℕ := ⌊(u - a) / h⌋₊ with hn
  have h0 : 0 ≤ (u - a) / h := div_nonneg (sub_nonneg.2 hu.1) hh.le
  have h1 : (n : ℝ) ≤ (u - a) / h := Nat.floor_le h0
  have h2 : (u - a) / h < n + 1 := Nat.lt_floor_add_one _
  have hm1 : (n : ℝ) * h ≤ u - a := by rwa [le_div_iff₀ hh] at h1
  have hm2 : u - a < (n + 1) * h := by rwa [div_lt_iff₀ hh] at h2
  have hmu : a + n * h ≤ u := by linarith
  have hmb : a + n * h ≤ b := hmu.trans hu.2
  have hma : a ≤ a + n * h := by
    have : (0 : ℝ) ≤ n * h := by positivity
    linarith
  obtain ⟨hI, hEq⟩ := hint (a + n * h) ⟨hma, hmb⟩ u ⟨hmu, hu.2⟩
  have hbd : ‖∫ r in (a + n * h)..u, Qt r‖ ≤ L * |u - (a + n * h)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [Set.uIoc_of_le hmu] at hr
    exact hQ r ⟨hma.trans hr.1.le, hr.2.trans hu.2⟩
  have hlen : |u - (a + n * h)| ≤ h := by
    rw [abs_of_nonneg (by linarith)]; nlinarith
  have hm := hmesh n hmb
  have : |g u| ≤ |g (a + n * h)| + |g u - g (a + n * h)| := by
    have := abs_add_le (g (a + n * h)) (g u - g (a + n * h))
    simpa using this
  rw [hEq] at this
  rw [Real.norm_eq_abs] at hbd
  nlinarith [mul_le_mul_of_nonneg_left hlen hL]


/-- Change of measure (A.S2.12, general level): the part of `{log F_N/f^{⊗N} < a, Z(t) ∈ G}`
has `initialLaw`-measure at most `e^a` times the `f_t^{⊗N}`-mass of the slice of `G`. -/
theorem change_of_measure_le {fin : Phase → ℝ} (hfin : ∃ c M B, IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N}
    {G : Set (ℝ × Config N)} {t a : ℝ} (hG : MeasurableSet G)
    (hΦm : ∀ u, Measurable (Φ u)) (hfm : Measurable (f t))
    (hpos : ∀ z, 0 < f t z)
    (hlaw : (initialLaw fin N).map (Φ t) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z))) :
    initialLaw fin N {Z₀ | logRatio Φ f fin t Z₀ < a ∧ (t, Φ t Z₀) ∈ G} ≤
      ENNReal.ofReal (Real.exp a) *
        Measure.pi (fun _ : Fin N => vlasovMeasure f t) (Prod.mk t ⁻¹' G) := by
  classical
  obtain ⟨c, M, B, hfin⟩ := hfin
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  have hFm : Measurable (jointDensity Φ fin t) :=
    Finset.measurable_prod _ fun i _ => hfinm.comp ((measurable_pi_apply i).comp (hΦm (-t)))
  have hfpm : Measurable (fun Z : Config N => ∏ i, f t (Z i)) :=
    Finset.measurable_prod _ fun i _ => hfm.comp (measurable_pi_apply i)
  have hGt : MeasurableSet (Prod.mk t ⁻¹' G) := measurable_prodMk_left hG
  set S : Set (Config N) := {Z | Real.log (jointDensity Φ fin t Z) - Real.log (∏ i, f t (Z i)) < a ∧
    (t, Z) ∈ G} with hS
  have hsub : {Z₀ | logRatio Φ f fin t Z₀ < a ∧ (t, Φ t Z₀) ∈ G} ⊆ Φ t ⁻¹' S :=
    fun Z₀ h => h
  have hpoint : ∀ Z ∈ S, ENNReal.ofReal (jointDensity Φ fin t Z) ≤
      ENNReal.ofReal (Real.exp a) * ∏ i, ENNReal.ofReal (f t (Z i)) := by
    intro Z hZ
    have hfp : 0 < ∏ i, f t (Z i) := Finset.prod_pos fun i _ => hpos _
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hpos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hF : jointDensity Φ fin t Z ≤ 0
    · exact hF.trans (by positivity)
    · push Not at hF
      have := hZ.1
      have h2 : Real.log (jointDensity Φ fin t Z) <
          Real.log (Real.exp a * ∏ i, f t (Z i)) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hfp.ne', Real.log_exp]; linarith
      rw [Real.log_lt_log_iff hF (by positivity)] at h2
      exact h2.le
  have hSm : MeasurableSet S :=
    (measurableSet_lt ((Real.measurable_log.comp hFm).sub (Real.measurable_log.comp hfpm))
      measurable_const).inter (hG.preimage measurable_prodMk_left)
  have hprod : Measure.pi (fun _ : Fin N => vlasovMeasure f t) =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    initialLaw_eq_withDensity hfm
  calc _ ≤ initialLaw fin N (Φ t ⁻¹' S) := measure_mono hsub
    _ ≤ ((initialLaw fin N).map (Φ t)) S := Measure.le_map_apply (hΦm t).aemeasurable S
    _ = ∫⁻ Z in S, ENNReal.ofReal (jointDensity Φ fin t Z) := by
        rw [hlaw, withDensity_apply _ hSm]
    _ ≤ ∫⁻ Z in Prod.mk t ⁻¹' G, ENNReal.ofReal (Real.exp a) *
          ∏ i, ENNReal.ofReal (f t (Z i)) := by
        refine (setLIntegral_mono ?_ hpoint).trans (lintegral_mono_set ?_)
        · exact measurable_const.mul (Finset.measurable_prod _ fun i _ =>
            ENNReal.measurable_ofReal.comp (hfm.comp (measurable_pi_apply i)))
        · exact fun Z hZ => hZ.2
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod,
          withDensity_apply _ hGt]

/-- rev4 Theorem 1, step 5 (A.S2.12): `sup_{[s,T]} |P| ≤ 2 δ p` up to the stop, except on an
event of `initialLaw`-measure at most `(⌈(T-s)/h⌉ + 1) e^{(2β - A) p}`. Measurability of `f u`
(implicit in the paper: `f` is a classical solution) is a hypothesis, as in `stopped_failure_prob_le`. -/
theorem sup_P_small_on_mesh {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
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
        (∀ u ∈ Set.Icc s T, logRatio Φ f fin u Z₀ < 2 * β * pScale N) ∧
        ∃ u ∈ Set.Icc s T, 2 * δ * pScale N < |P u (Φ u Z₀)|} ≤
      ((⌈(T - s) / h⌉₊ + 1 : ℕ) : ENNReal) *
        ENNReal.ofReal (Real.exp ((2 * β - A) * pScale N)) := by
  classical
  have hΦm := measurable_particleFlow hΦ
  set p := pScale N with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set E : Set (Config N) := {Z₀ | (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) ∧
        (∀ u ∈ Set.Icc s T, logRatio Φ f fin u Z₀ < 2 * β * pScale N) ∧
        ∃ u ∈ Set.Icc s T, 2 * δ * pScale N < |P u (Φ u Z₀)|} with hE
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
    · obtain ⟨Z₁, hZ₁1, hZ₁2, u₁, hu₁, hu₁'⟩ := hne
      have hsub : E ⊆ {Z₀ | logRatio Φ f fin u₁ Z₀ < 2 * β * p ∧ (u₁, Φ u₁ Z₀) ∈ G} := by
        intro Z₀ _
        have hZ : Z₀ = Z₁ := by subst hN0; exact Subsingleton.elim _ _
        subst hZ
        refine ⟨hZ₁2 u₁ hu₁, (hmesh u₁ hu₁).1 ?_⟩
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
    obtain ⟨h1, h2, u, hu, hbig⟩ := hE'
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
    · rw [hv]; exact h2 _ hvI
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

end CoulombCutoff
