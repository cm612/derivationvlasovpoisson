module

public import CoulombCutoff.Short.S5Consequences.Traversal
public import CoulombCutoff.Infra.Probability.Entropy
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Remark 6: how often does a particle enter the cutoff region?

Realises parts (a), (b), (c) of Remark 6 of rev4 (L768-794, R4.5.2; node A.S5.5). `A_r` is the
event that some other particle comes within distance `r` of particle `i` at some time of
`[0, T]` (`encounterEvent`), for the interacting system:
* (a) for `ε ≤ r ≤ 1`, `P(A_r) ≲_T N r²`;
* (b) `P(A_{r_N}) → 0` whenever `r_N = o(N^{-1/2})`;
* (c) at the cutoff, `P(A_ε) = O_T(N^{-1/50})`.
Proof: (a) from `neighbour_sum_le` (A.S5.6) and `visit_contributes_to_H` (A.S5.7) by Markov,
summation over partners and exchangeability (`P(A_r^{(1)}) ≤ (2/N) E ∑_{i<j}[H_ij(0) + r⁻¹ ∫ H_ij]`,
`≲ (N)(r³)(1 + T/r)`); (b) by monotonicity of `A_r` in `r` (`r_N ≤ max(r_N, ε)`) and (a), as
`N max(r_N, ε)² → 0`; (c) is (a) at `r = ε`, `N ε² = N^{-1/50}`.
Part (d) (the count limit) is delivered in Stage B (D13): see `CountLimit.lean`.
Differs from the paper: the label `i` is arbitrary (paper: particle 1; exchangeability); "within
`r`" is `|x_i - x_j| ≤ r` in position space; (b) is for a fixed datum and a sequence of flows
`Φ N`, `N ≥ 2`, with `r : ℕ → ℝ`, and is stated uniformly in the label (supremum over `i : Fin N`,
REVIEW_FINDINGS F18'; the earlier clause with an arbitrary label sequence `i N` was vacuous-prone); `N ≥ 2` with enlarged constants (D6).

Helpers: `pairH_symm`, `sum_erase_pairH`, `measurable_pairH`, `continuous_uncurry_particleFlow`,
`one_le_ofReal_pairH` (traversal with `∫⁻`), `encounter_le_of_perm` (exchangeability),
`natCast_mul_shortCutoff_sq`, `encounter_bound` (the core of (a)).

Main declarations: `encounterEvent`, `EncounterStatement`, `encounter_prob_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- `A_r`: some other particle comes within `r` of particle `i` at some `t ∈ [0, T]`
(rev4 L768-769; A.S5.5). -/
def encounterEvent {N : ℕ} (Φ : ℝ → Config N → Config N) (T r : ℝ) (i : Fin N) :
    Set (Config N) :=
  {Z₀ | ∃ j, j ≠ i ∧ ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ r}

/-- **Remark 6 (a), (b), (c)** (rev4 L768-791; R4.5.2; A.S5.5), clause by clause. -/
def EncounterStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ,
    -- (a) and (c): `P(A_r) ≤ C N r²` for `r ∈ [ε, 1]`, and `P(A_ε) ≤ C N^{-1/50}`
    (∃ C : ℝ, ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ → ∀ i : Fin N,
          (∀ r ∈ Set.Icc (shortCutoff N) 1,
            initialLaw fin N (encounterEvent Φ T r i) ≤ ENNReal.ofReal (C * (N : ℝ) * r ^ 2)) ∧
          initialLaw fin N (encounterEvent Φ T (shortCutoff N) i) ≤
            ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 50 : ℝ)))) ∧
    -- (b): `P(A_{r_N}) → 0` if `r_N = o(N^{-1/2})`
    (∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N,
        (∀ N : ℕ, 2 ≤ N → IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) (Φ N)) →
        ∀ r : ℕ → ℝ,
          Tendsto (fun N : ℕ => Real.sqrt N * r N) atTop (𝓝 0) →
          Tendsto (fun N : ℕ => ⨆ i : Fin N, initialLaw fin N (encounterEvent (Φ N) T (r N) i))
            atTop (𝓝 0))

/-- `H_ij = H_ji`. -/
lemma pairH_symm {N : ℕ} (r : ℝ) (Z : Config N) (i j : Fin N) :
    pairH r Z i j = pairH r Z j i := by
  unfold pairH; rw [norm_sub_rev]; ring

/-- `∑_i ∑_{j ≠ i} H_ij = 2 ∑_{i<j} H_ij`. -/
lemma sum_erase_pairH {N : ℕ} (r : ℝ) (Z : Config N) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, pairH r Z i j = 2 * pairSum r Z := by
  have hsplit : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, pairH r Z i j =
      ∑ j ∈ Finset.Ioi i, pairH r Z i j + ∑ j ∈ Finset.Iio i, pairH r Z i j := by
    intro i
    rw [← Finset.sum_union]
    · congr 1
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
    · exact Finset.disjoint_left.2 fun j h1 h2 => by
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at h1 h2; exact lt_asymm h1 h2
  have hswap : ∑ i : Fin N, ∑ j ∈ Finset.Iio i, pairH r Z i j = pairSum r Z := by
    unfold pairSum
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j)]
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => pairH_symm r Z i j
    · intro i j; simp
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, hswap]
  unfold pairSum; ring

/-- `H_ij` is measurable in the configuration. -/
lemma measurable_pairH {N : ℕ} (r : ℝ) (i j : Fin N) :
    Measurable (fun Z : Config N => pairH r Z i j) := by
  have hv : ∀ k : Fin N, Measurable (fun Z : Config N => ‖(Z k).2‖) := fun k =>
    (measurable_snd.comp (measurable_pi_apply k)).norm
  have hx : ∀ k : Fin N, Measurable (fun Z : Config N => (Z k).1) := fun k =>
    measurable_fst.comp (measurable_pi_apply k)
  unfold pairH
  refine ((measurable_const.add (hv i)).add (hv j)).mul ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le ((hx i).sub (hx j)).norm measurable_const

/-- Joint continuity of the particle flow for `ε = N^{-51/100}` (A.I1.4). -/
lemma continuous_uncurry_particleFlow {N : ℕ} {ω : ℝ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (hN : 1 ≤ N) :
    Continuous (Function.uncurry Φ) := by
  have hε : 0 < shortCutoff N := shortCutoff_pos hN
  obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  have hF := (isParticleFlow_iff_isFlow _ Φ).1 hΦ
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (shortCutoff N ^ 3)⁻¹))
      (particleField (maxCutoffKernel ω (shortCutoff N)) : Config N → Config N) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z Z'
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact particleField_sub_le hε hC₀ hK Z Z'
  exact continuous_flow hL hF

/-- Traversal (A.S5.7) with a lower Lebesgue integral:
`1 ≤ H_ij(0) + r⁻¹ ∫⁻_{[0,T]} H_ij(t) dt` for a visiting pair. -/
lemma one_le_ofReal_pairH {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N) (i j : Fin N) {T r : ℝ} (hT : 0 ≤ T)
    (hr : 0 < r) (hvisit : ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ r) :
    1 ≤ ENNReal.ofReal (pairH r Z₀ i j) + ENNReal.ofReal r⁻¹ *
      ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) i j) := by
  have h := visit_contributes_to_H hΦ Z₀ i j hT hr hvisit
  have hZc : ∀ k, Continuous fun s => Φ s Z₀ k := fun k =>
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_pi.1 (hΦ.deriv Z₀ t) k).continuousAt
  have hHm : Measurable fun t => pairH r (Φ t Z₀) i j :=
    (measurable_pairH r i j).comp (continuous_pi hZc).measurable
  have hnn : ∀ t, 0 ≤ pairH r (Φ t Z₀) i j := fun t => pairH_nonneg _ _ _ _
  have hint : IntegrableOn (fun t => pairH r (Φ t Z₀) i j) (Set.Icc 0 T) := by
    have hg : Continuous fun t => 1 + ‖(Φ t Z₀ i).2‖ + ‖(Φ t Z₀ j).2‖ :=
      (continuous_const.add (continuous_snd.comp (hZc i)).norm).add
        (continuous_snd.comp (hZc j)).norm
    refine Integrable.mono' (hg.continuousOn.integrableOn_compact isCompact_Icc)
      hHm.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    unfold pairH
    have h0 : 0 ≤ 1 + ‖(Φ t Z₀ i).2‖ + ‖(Φ t Z₀ j).2‖ := by positivity
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact h0
  have hI0 : 0 ≤ ∫ t in Set.Icc (0 : ℝ) T, pairH r (Φ t Z₀) i j := integral_nonneg hnn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hr.le),
    ← ENNReal.ofReal_add (pairH_nonneg _ _ _ _) (mul_nonneg (inv_nonneg.2 hr.le) hI0),
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal h

/-- Exchangeability of the encounter probability (A.I6.10): `P(A_r^{(i)}) ≤ P(A_r^{(i')})`. -/
lemma encounter_le_of_perm (fin : Phase → ℝ) {ω : ℝ} {N : ℕ} (hN : 1 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) (T r : ℝ) (i i' : Fin N) :
    initialLaw fin N (encounterEvent Φ T r i) ≤ initialLaw fin N (encounterEvent Φ T r i') := by
  have hε : 0 < shortCutoff N := shortCutoff_pos hN
  obtain ⟨C₀, _, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  set σ : Equiv.Perm (Fin N) := Equiv.swap i i' with hσ
  have hσm : Measurable (fun (Z : Config N) k => Z (σ k)) :=
    Measurable.of_eval (fun k => measurable_pi_apply (σ k))
  have hpre : encounterEvent Φ T r i =
      (fun (Z : Config N) k => Z (σ k)) ⁻¹' encounterEvent Φ T r i' := by
    ext Z₀
    simp only [encounterEvent, Set.mem_preimage, Set.mem_ofPred_eq,
      isParticleFlow_comp_perm hK hΦ σ]
    have hσi' : σ i' = i := by rw [hσ, Equiv.swap_apply_right]
    rw [hσi']
    constructor
    · rintro ⟨j, hj, t, ht, h⟩
      refine ⟨σ j, fun h' => hj ?_, t, ht, ?_⟩
      · have := congrArg σ h'
        rw [Equiv.swap_apply_self] at this
        rwa [hσi'] at this
      · rwa [Equiv.swap_apply_self]
    · rintro ⟨j, hj, t, ht, h⟩
      refine ⟨σ j, fun h' => hj ?_, t, ht, h⟩
      rw [← hσi'] at h'
      exact σ.injective h'
  have hsf : SigmaFinite (initialMeasure fin) := by
    unfold initialMeasure; infer_instance
  rw [hpre]
  calc initialLaw fin N ((fun (Z : Config N) k => Z (σ k)) ⁻¹' encounterEvent Φ T r i')
      ≤ (initialLaw fin N).map (fun (Z : Config N) k => Z (σ k)) (encounterEvent Φ T r i') :=
        Measure.le_map_apply hσm.aemeasurable _
    _ = initialLaw fin N (encounterEvent Φ T r i') := by
        unfold initialLaw; rw [pi_map_perm (initialMeasure fin) σ]

/-- `N ε² = N^{-1/50}` for `ε = N^{-51/100}`. -/
lemma natCast_mul_shortCutoff_sq {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * shortCutoff N ^ 2 = (N : ℝ) ^ (-(1 / 50 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold shortCutoff
  rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul hN0.le,
    ← Real.rpow_one_add' hN0.le (by norm_num)]
  norm_num

/-- Remark 6 (a), core bound (A.S5.5): `P(A_r^{(i)}) ≤ C N r²` for `r ∈ [ε, 1]`, from
`neighbour_sum_le` (A.S5.6), the traversal bound (A.S5.7) with Markov, summation over the pairs
and exchangeability. -/
theorem encounter_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ → ∀ i : Fin N,
          ∀ r ∈ Set.Icc (shortCutoff N) 1,
            initialLaw fin N (encounterEvent Φ T r i) ≤ ENNReal.ofReal (C * (N : ℝ) * r ^ 2) := by
  intro ω hω T hT c hc M B
  obtain ⟨C, hC⟩ := neighbour_sum_le ω hω T hT c hc M B
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C 0 := ⟨_, rfl⟩
  have hC'0 : 0 ≤ C' := by rw [hC']; exact le_max_right _ _
  refine ⟨2 * C' * (1 + T), by positivity, ?_⟩
  intro fin hfin f hf h0 N hN Φ hΦ i r hr
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε := shortCutoff_pos hN1
  have hr0 : 0 < r := hε.trans_le hr.1
  have hprob := isProbabilityMeasure_initialLaw hfin N
  have hcont := continuous_uncurry_particleFlow hΦ hN1
  -- the functions `G_ab = H_ab(0) + r⁻¹ ∫ H_ab(t) dt`
  have hjm : ∀ a b : Fin N, Measurable
      (fun p : Config N × ℝ => ENNReal.ofReal (pairH r (Φ p.2 p.1) a b)) := fun a b =>
    ((measurable_pairH r a b).comp (hcont.comp continuous_swap).measurable).ennreal_ofReal
  have hGm : ∀ a b : Fin N, Measurable (fun Z₀ : Config N => ENNReal.ofReal (pairH r Z₀ a b) +
      ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b)) :=
    fun a b => (measurable_pairH r a b).ennreal_ofReal.add
      ((hjm a b).lintegral_prod_right'.const_mul _)
  -- step 1: union bound over partners, Markov with traversal
  have hstep1 : ∀ a : Fin N, initialLaw fin N (encounterEvent Φ T r a) ≤
      ∑ b ∈ Finset.univ.erase a, ∫⁻ Z₀, (ENNReal.ofReal (pairH r Z₀ a b) +
        ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b))
        ∂initialLaw fin N := by
    intro a
    have hsub : encounterEvent Φ T r a ⊆ ⋃ b ∈ Finset.univ.erase a,
        {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(Φ t Z₀ a).1 - (Φ t Z₀ b).1‖ ≤ r} := by
      rintro Z₀ ⟨b, hb, hv⟩
      exact Set.mem_biUnion (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩) hv
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun b _ => ?_))
    have hVsub : {Z₀ : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(Φ t Z₀ a).1 - (Φ t Z₀ b).1‖ ≤ r} ⊆
        {Z₀ | 1 ≤ ENNReal.ofReal (pairH r Z₀ a b) + ENNReal.ofReal r⁻¹ *
          ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b)} :=
      fun Z₀ hv => one_le_ofReal_pairH hΦ Z₀ a b hT.le hr0 hv
    refine (measure_mono hVsub).trans ?_
    calc initialLaw fin N {Z₀ | 1 ≤ ENNReal.ofReal (pairH r Z₀ a b) +
            ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b)}
        = 1 * initialLaw fin N {Z₀ | 1 ≤ ENNReal.ofReal (pairH r Z₀ a b) +
            ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Icc (0 : ℝ) T,
              ENNReal.ofReal (pairH r (Φ t Z₀) a b)} := (one_mul _).symm
      _ ≤ _ := mul_meas_ge_le_lintegral₀ (hGm a b).aemeasurable 1
  -- step 2: the sum over ordered pairs is twice the pair sum
  have hsum0 : ∀ Z : Config N, ∑ a, ∑ b ∈ Finset.univ.erase a, ENNReal.ofReal (pairH r Z a b) =
      ENNReal.ofReal (2 * pairSum r Z) := by
    intro Z
    rw [← sum_erase_pairH, ENNReal.ofReal_sum_of_nonneg
      (fun a _ => Finset.sum_nonneg fun b _ => pairH_nonneg _ _ _ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => pairH_nonneg _ _ _ _)]
  have hsumG : ∀ Z₀ : Config N, ∑ a, ∑ b ∈ Finset.univ.erase a,
      (ENNReal.ofReal (pairH r Z₀ a b) + ENNReal.ofReal r⁻¹ *
        ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b)) =
      ENNReal.ofReal (2 * pairSum r Z₀) + ENNReal.ofReal r⁻¹ *
        ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (2 * pairSum r (Φ t Z₀)) := by
    intro Z₀
    have hmt : ∀ a b : Fin N, Measurable fun t => ENNReal.ofReal (pairH r (Φ t Z₀) a b) :=
      fun a b => ((measurable_pairH r a b).comp
        (hcont.comp (continuous_id.prodMk continuous_const)).measurable).ennreal_ofReal
    have hint : ∑ a, ∑ b ∈ Finset.univ.erase a,
        ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b) =
        ∫⁻ t in Set.Icc (0 : ℝ) T, ∑ a, ∑ b ∈ Finset.univ.erase a,
          ENNReal.ofReal (pairH r (Φ t Z₀) a b) := by
      rw [lintegral_finsetSum _ (fun a _ => Finset.measurable_sum _ fun b _ => hmt a b)]
      exact Finset.sum_congr rfl fun a _ => (lintegral_finsetSum _ fun b _ => hmt a b).symm
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum0, hint]
    simp_rw [hsum0]
  -- step 3: integrate, using `neighbour_sum_le` at each time
  have hP : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫⁻ Z₀, ENNReal.ofReal (2 * pairSum r (Φ t Z₀))
      ∂initialLaw fin N ≤ ENNReal.ofReal (2 * (C' * ((N : ℝ) ^ 2 * r ^ 3))) := by
    intro t ht
    calc ∫⁻ Z₀, ENNReal.ofReal (2 * pairSum r (Φ t Z₀)) ∂initialLaw fin N
        = ∫⁻ Z₀, ENNReal.ofReal 2 * ENNReal.ofReal (pairSum r (Φ t Z₀)) ∂initialLaw fin N :=
          lintegral_congr fun Z₀ => ENNReal.ofReal_mul zero_le_two
      _ = ENNReal.ofReal 2 * ∫⁻ Z₀, ENNReal.ofReal (pairSum r (Φ t Z₀)) ∂initialLaw fin N :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (C' * ((N : ℝ) ^ 2 * r ^ 3)) := by
          refine mul_le_mul' le_rfl ((hC fin hfin f hf h0 N hN Φ hΦ t ht r hr).trans
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))))
          rw [hC']; exact le_max_left _ _
      _ = _ := (ENNReal.ofReal_mul zero_le_two).symm
  have hP0 : ∫⁻ Z₀, ENNReal.ofReal (2 * pairSum r Z₀) ∂initialLaw fin N ≤
      ENNReal.ofReal (2 * (C' * ((N : ℝ) ^ 2 * r ^ 3))) := by
    have := hP 0 ⟨le_rfl, hT.le⟩
    simpa only [hΦ.zero] using this
  have hPj : Measurable (fun p : Config N × ℝ => ENNReal.ofReal (2 * pairSum r (Φ p.2 p.1))) :=
    (((measurable_pairSum r).comp (hcont.comp continuous_swap).measurable).const_mul 2).ennreal_ofReal
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 * (C' * ((N : ℝ) ^ 2 * r ^ 3)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have htot : ∑ a, initialLaw fin N (encounterEvent Φ T r a) ≤
      ENNReal.ofReal (X + r⁻¹ * (X * T)) := by
    calc ∑ a, initialLaw fin N (encounterEvent Φ T r a)
        ≤ ∑ a, ∑ b ∈ Finset.univ.erase a, ∫⁻ Z₀, (ENNReal.ofReal (pairH r Z₀ a b) +
          ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b))
          ∂initialLaw fin N := Finset.sum_le_sum fun a _ => hstep1 a
      _ = ∫⁻ Z₀, ∑ a, ∑ b ∈ Finset.univ.erase a, (ENNReal.ofReal (pairH r Z₀ a b) +
          ENNReal.ofReal r⁻¹ * ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (pairH r (Φ t Z₀) a b))
          ∂initialLaw fin N := by
          rw [lintegral_finsetSum _ (fun a _ => Finset.measurable_sum _ fun b _ => hGm a b)]
          exact Finset.sum_congr rfl fun a _ => (lintegral_finsetSum _ fun b _ => hGm a b).symm
      _ = ∫⁻ Z₀, (ENNReal.ofReal (2 * pairSum r Z₀) + ENNReal.ofReal r⁻¹ *
          ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal (2 * pairSum r (Φ t Z₀))) ∂initialLaw fin N :=
          lintegral_congr fun Z₀ => hsumG Z₀
      _ = ∫⁻ Z₀, ENNReal.ofReal (2 * pairSum r Z₀) ∂initialLaw fin N + ENNReal.ofReal r⁻¹ *
          ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ Z₀, ENNReal.ofReal (2 * pairSum r (Φ t Z₀))
            ∂initialLaw fin N := by
          rw [lintegral_add_left ((measurable_pairSum r).const_mul 2).ennreal_ofReal,
            lintegral_const_mul _ hPj.lintegral_prod_right',
            lintegral_lintegral_swap (f := fun Z₀ t => ENNReal.ofReal (2 * pairSum r (Φ t Z₀)))
              hPj.aemeasurable]
      _ ≤ ENNReal.ofReal X + ENNReal.ofReal r⁻¹ *
          ∫⁻ _t in Set.Icc (0 : ℝ) T, ENNReal.ofReal X := by
          rw [hX]
          exact add_le_add hP0 (mul_le_mul' le_rfl (setLIntegral_mono measurable_const hP))
      _ = ENNReal.ofReal (X + r⁻¹ * (X * T)) := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul hX0,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hr0.le),
            ← ENNReal.ofReal_add hX0 (by positivity)]
  -- step 4: exchangeability
  have hNmu : (N : ENNReal) * initialLaw fin N (encounterEvent Φ T r i) ≤
      ENNReal.ofReal (X + r⁻¹ * (X * T)) := by
    refine le_trans ?_ htot
    calc (N : ENNReal) * initialLaw fin N (encounterEvent Φ T r i)
        = ∑ _a : Fin N, initialLaw fin N (encounterEvent Φ T r i) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ => encounter_le_of_perm fin hN1 hΦ T r i a
  have hNne : (N : ENNReal) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hdiv : initialLaw fin N (encounterEvent Φ T r i) ≤
      ENNReal.ofReal ((X + r⁻¹ * (X * T)) / N) := by
    rw [ENNReal.ofReal_div_of_pos hN0, ENNReal.ofReal_natCast,
      ENNReal.le_div_iff_mul_le (Or.inl hNne) (Or.inl (ENNReal.natCast_ne_top N)), mul_comm]
    exact hNmu
  refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : (X + r⁻¹ * (X * T)) / N = 2 * C' * N * r ^ 3 + 2 * C' * N * r ^ 2 * T := by
    rw [hX]; field_simp
  rw [e]
  have h3 : r ^ 3 ≤ r ^ 2 := by
    have : r ^ 3 = r ^ 2 * r := by ring
    rw [this]; exact mul_le_of_le_one_right (by positivity) hr.2
  have h4 : 2 * C' * N * r ^ 3 ≤ 2 * C' * N * r ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e2 : 2 * C' * (1 + T) * N * r ^ 2 = 2 * C' * N * r ^ 2 + 2 * C' * N * r ^ 2 * T := by ring
  rw [e2]; linarith

/-- Remark 6 (a)-(c) hold (A.S5.5). -/
theorem encounter_prob_le : EncounterStatement := by
  intro ω hω T hT c hc M B
  obtain ⟨C, hC0, hC⟩ := encounter_bound ω hω T hT c hc M B
  refine ⟨⟨C, fun fin hfin f hf h0 N hN Φ hΦ i =>
    ⟨fun r hr => hC fin hfin f hf h0 N hN Φ hΦ i r hr, ?_⟩⟩, ?_⟩
  · -- (c): (a) at `r = ε`, `N ε² = N^{-1/50}`
    have hN1 : 1 ≤ N := by omega
    have hε1 : shortCutoff N ≤ 1 := by
      unfold shortCutoff
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by norm_num)
    refine (hC fin hfin f hf h0 N hN Φ hΦ i _ ⟨le_rfl, hε1⟩).trans (le_of_eq ?_)
    rw [mul_assoc, natCast_mul_shortCutoff_sq hN1]
  · -- (b): monotonicity in `r` and (a) at `ρ_N = max(r_N, ε)`
    intro fin hfin f hf h0 Φ hΦ r hr
    have hεt : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 50 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 50)).comp tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun N : ℕ => (Real.sqrt N * r N) ^ 2) atTop (𝓝 0) := by
      simpa using hr.pow 2
    have hu : Tendsto (fun N : ℕ => ENNReal.ofReal
        (C * ((Real.sqrt N * r N) ^ 2 + (N : ℝ) ^ (-(1 / 50 : ℝ))))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((hsq.add hεt).const_mul C)
      simpa using this
    have hev : ∀ᶠ N : ℕ in atTop, |Real.sqrt N * r N| < 1 := by
      filter_upwards [hr (Metric.ball_mem_nhds 0 one_pos)] with N hN
      simpa [Real.dist_eq] using hN
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev, eventually_ge_atTop 2] with N hN1 hN2
    refine iSup_le fun i => ?_
    have hN1' : 1 ≤ N := by omega
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hε := shortCutoff_pos hN1'
    have hε1 : shortCutoff N ≤ 1 := by
      unfold shortCutoff
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1') (by norm_num)
    have hsqrt1 : 1 ≤ Real.sqrt N := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN1')
    have hr1 : r N ≤ 1 := by
      have h1 : |r N| ≤ |Real.sqrt N * r N| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact le_mul_of_one_le_left (abs_nonneg _) hsqrt1
      linarith [le_abs_self (r N)]
    have hρ : max (r N) (shortCutoff N) ∈ Set.Icc (shortCutoff N) 1 :=
      ⟨le_max_right _ _, max_le hr1 hε1⟩
    have hmono : encounterEvent (Φ N) T (r N) i ⊆
        encounterEvent (Φ N) T (max (r N) (shortCutoff N)) i := by
      rintro Z₀ ⟨j, hj, t, ht, h⟩
      exact ⟨j, hj, t, ht, h.trans (le_max_left _ _)⟩
    refine (measure_mono hmono).trans ((hC fin hfin f hf h0 N hN2 (Φ N) (hΦ N hN2) i _ hρ).trans
      (ENNReal.ofReal_le_ofReal ?_))
    have hsqN : (Real.sqrt N * r N) ^ 2 = N * r N ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN0.le]
    have hρ2 : max (r N) (shortCutoff N) ^ 2 ≤ r N ^ 2 + shortCutoff N ^ 2 := by
      rcases le_total (r N) (shortCutoff N) with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg (r N)]
      · rw [max_eq_left h]; linarith [sq_nonneg (shortCutoff N)]
    rw [hsqN, ← natCast_mul_shortCutoff_sq hN1']
    have := mul_le_mul_of_nonneg_left hρ2 (by positivity : (0 : ℝ) ≤ C * N)
    have e : C * (↑N * r N ^ 2 + ↑N * shortCutoff N ^ 2) = C * N * (r N ^ 2 + shortCutoff N ^ 2) := by
      ring
    rw [e]; exact this


end CoulombCutoff
