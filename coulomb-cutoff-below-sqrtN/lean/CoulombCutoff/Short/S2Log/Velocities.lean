module

public import CoulombCutoff.Short.S2Log.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Velocity bounds (Theorem 1, step 4)

Realises step 4 of the proof of rev4 Theorem 1 (node A.S2.11): "with probability
`1 - O_D(N^{-D})` all initial velocities are bounded by `N`, hence all velocities by `N²` for
large `N` since the accelerations are `O(ε⁻²)`".

Lean form: three statements.  (i) `norm_particleForce_le`: `|F_i| ≤ ε⁻²` (since `|K_ε| ≤ ε⁻²`,
`(N-1)/N ≤ 1`).  (ii) `velocities_le_of_initial`: deterministic propagation `N → N²` on `[0,T]`
for `N ≥ N₀(T)`.  (iii) `initial_velocities_le`: Markov with the exponential moment of `f_in`,
`P(∃ i, |V_i(0)| > N) ≤ N M e^{-cN} ≤ C_D N^{-D}`.  The paper asserts all three without argument.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 §2.2 (A.S2.11): the particle force is at most `ε⁻² = N^{51/50}` for `K_ε`,
`ε = N^{-51/100}`. -/
theorem norm_particleForce_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) (i : Fin N) :
    ‖particleForce (maxCutoffKernel ω (shortCutoff N)) Z i‖ ≤ (shortCutoff N ^ 2)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε : 0 < shortCutoff N := by unfold shortCutoff; positivity
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  have hK : ∀ x : Pos, ‖maxCutoffKernel ω (shortCutoff N) x‖ ≤ (shortCutoff N ^ 2)⁻¹ := by
    intro x
    have hm : shortCutoff N ≤ max ‖x‖ (shortCutoff N) := le_max_right _ _
    have hm0 : 0 < max ‖x‖ (shortCutoff N) := hε.trans_le hm
    have hx : ‖x‖ ≤ max ‖x‖ (shortCutoff N) := le_max_left _ _
    unfold maxCutoffKernel
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_of_pos (by positivity)]
    calc ((max ‖x‖ (shortCutoff N)) ^ 3)⁻¹ * ‖x‖
        ≤ ((max ‖x‖ (shortCutoff N)) ^ 3)⁻¹ * max ‖x‖ (shortCutoff N) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = ((max ‖x‖ (shortCutoff N)) ^ 2)⁻¹ := by field_simp
      _ ≤ (shortCutoff N ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hm 2)
  unfold particleForce
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsum : ‖∑ j ∈ Finset.univ.erase i,
      maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖ ≤
      ((Finset.univ.erase i).card : ℝ) * (shortCutoff N ^ 2)⁻¹ := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hK _).trans ?_
    simp
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i,
      maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z j).1)‖
      ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * (shortCutoff N ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (shortCutoff N ^ 2)⁻¹) := by gcongr
    _ = (shortCutoff N ^ 2)⁻¹ := by field_simp

/-- rev4 Theorem 1, step 4 (A.S2.11): if all initial velocities are `≤ N` then all velocities
on `[0, T]` are `≤ N²`, for `N` large depending only on `T`. -/
theorem velocities_le_of_initial :
    ∀ T : ℝ, 0 < T → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ω ∈ ({1, -1} : Set ℝ),
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
      ∀ Z₀ : Config N, (∀ i, ‖(Z₀ i).2‖ ≤ (N : ℝ)) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ i, ‖(Φ t Z₀ i).2‖ ≤ (N : ℝ) ^ 2 := by
  intro T hT
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((2 * T) ^ ((50 : ℝ) / 49) + 2)
  refine ⟨N₀, fun N hN ω hω Φ hΦ Z₀ hZ₀ t ht i => ?_⟩
  have hNr : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (2 : ℝ) ≤ N := by
    have : (0 : ℝ) ≤ (2 * T) ^ ((50 : ℝ) / 49) := by positivity
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  have hε : 0 < shortCutoff N := by unfold shortCutoff; positivity
  -- velocity of particle `i` is Lipschitz in time with constant `ε⁻²`
  have hderiv : ∀ s, HasDerivAt (fun s => (Φ s Z₀ i).2)
      (particleForce (maxCutoffKernel ω (shortCutoff N)) (Φ s Z₀) i) s := by
    intro s
    have h1 := hΦ.deriv Z₀ s
    have h2 : HasDerivAt (fun s => Φ s Z₀ i) (particleField (maxCutoffKernel ω (shortCutoff N))
        (Φ s Z₀) i) s := (hasDerivAt_pi.1 h1) i
    exact (HasFDerivAt.comp_hasDerivAt s (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt h2 : _)
  have hlip : ‖(Φ t Z₀ i).2 - (Φ 0 Z₀ i).2‖ ≤ (shortCutoff N ^ 2)⁻¹ * ‖t - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => (Φ s Z₀ i).2)
      (f' := fun s => particleForce (maxCutoffKernel ω (shortCutoff N)) (Φ s Z₀) i)
      (C := (shortCutoff N ^ 2)⁻¹) (s := Set.Icc (0 : ℝ) t)
      (fun s _ => (hderiv s).hasDerivWithinAt)
      (fun s _ => norm_particleForce_le hω hN1 _ i) (convex_Icc _ _)
      ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  rw [hΦ.zero] at hlip
  have hv0 : ‖(Z₀ i).2‖ ≤ N := hZ₀ i
  have hε2 : (shortCutoff N ^ 2)⁻¹ = (N : ℝ) ^ ((51 : ℝ) / 50) := by
    unfold shortCutoff
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_neg (by positivity)]
    norm_num
  have hbound : ‖(Φ t Z₀ i).2‖ ≤ N + (N : ℝ) ^ ((51 : ℝ) / 50) * T := by
    have h3 : ‖(Φ t Z₀ i).2‖ ≤ ‖(Z₀ i).2‖ + ‖(Φ t Z₀ i).2 - (Z₀ i).2‖ := by
      have := norm_le_insert' ((Φ t Z₀ i).2) ((Z₀ i).2)
      simpa [add_comm] using this
    have h4 : ‖t - 0‖ ≤ T := by rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    rw [hε2] at hlip
    have h5 : (N : ℝ) ^ ((51 : ℝ) / 50) * ‖t - 0‖ ≤ (N : ℝ) ^ ((51 : ℝ) / 50) * T :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  refine hbound.trans ?_
  -- N + N^{51/50} T ≤ N²
  have hpow : (N : ℝ) ^ ((51 : ℝ) / 50) = N * (N : ℝ) ^ ((1 : ℝ) / 50) := by
    rw [← Real.rpow_one_add' hNpos.le (by norm_num)]; norm_num
  have h2T : (2 * T) ^ ((50 : ℝ) / 49) ≤ N - 2 := by linarith
  have hT49 : 2 * T ≤ (N : ℝ) ^ ((49 : ℝ) / 50) := by
    have h0 : 0 ≤ 2 * T := by linarith
    have : (2 * T) = ((2 * T) ^ ((50 : ℝ) / 49)) ^ ((49 : ℝ) / 50) := by
      rw [← Real.rpow_mul h0]; norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (h2T.trans (by linarith)) (by norm_num)
  have hkey : (N : ℝ) ^ ((51 : ℝ) / 50) * T ≤ (N : ℝ) ^ 2 / 2 := by
    have e : (N : ℝ) ^ ((51 : ℝ) / 50) * (N : ℝ) ^ ((49 : ℝ) / 50) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc (N : ℝ) ^ ((51 : ℝ) / 50) * T = (N : ℝ) ^ ((51 : ℝ) / 50) * (2 * T) / 2 := by ring
      _ ≤ (N : ℝ) ^ ((51 : ℝ) / 50) * (N : ℝ) ^ ((49 : ℝ) / 50) / 2 := by gcongr
      _ = (N : ℝ) ^ 2 / 2 := by rw [e]
  nlinarith

/-- Markov for the one-particle initial measure: `f_in{|v| > r} ≤ M e^{-c r}`. -/
theorem initialMeasure_velocity_tail_le {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin)
    (r : ℝ) :
    initialMeasure fin {z | r < ‖z.2‖} ≤ ENNReal.ofReal (Real.exp (-(c * r)) * M) := by
  have hmeas : Measurable fin := h.contDiff.continuous.measurable
  have hS : MeasurableSet {z : Phase | r < ‖z.2‖} :=
    measurableSet_lt measurable_const (measurable_snd.norm)
  unfold initialMeasure
  rw [withDensity_apply _ hS]
  have hnn : ∀ z, 0 ≤ Real.exp (c * ‖z.2‖) * fin z := fun z => by
    have := h.pos z; positivity
  calc ∫⁻ z in {z : Phase | r < ‖z.2‖}, ENNReal.ofReal (fin z)
      ≤ ∫⁻ z in {z : Phase | r < ‖z.2‖},
          ENNReal.ofReal (Real.exp (-(c * r))) *
            ENNReal.ofReal (Real.exp (c * ‖z.2‖) * fin z) := by
        refine setLIntegral_mono' hS fun z hz => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hz' : c * r ≤ c * ‖z.2‖ := mul_le_mul_of_nonneg_left (le_of_lt hz) h.c_pos.le
        have : Real.exp (-(c * r)) * Real.exp (c * ‖z.2‖) = Real.exp (c * ‖z.2‖ - c * r) := by
          rw [← Real.exp_add]; ring_nf
        have h1 : 1 ≤ Real.exp (-(c * r)) * Real.exp (c * ‖z.2‖) := by
          rw [this]; exact Real.one_le_exp (by linarith)
        have := h.pos z
        nlinarith [mul_le_mul_of_nonneg_right h1 this.le]
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-(c * r))) *
            ENNReal.ofReal (Real.exp (c * ‖z.2‖) * fin z) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (-(c * r))) *
          ENNReal.ofReal (∫ z, Real.exp (c * ‖z.2‖) * fin z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal h.exp_integrable (Filter.Eventually.of_forall hnn)]
    _ ≤ ENNReal.ofReal (Real.exp (-(c * r))) * ENNReal.ofReal M :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h.exp_moment_le)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- rev4 Theorem 1, step 4 (A.S2.11): with probability `1 - O_D(N^{-D})` all initial velocities
are `≤ N` (union bound and Markov with the exponential moment `∫ e^{c|v|} f_in ≤ M`). -/
theorem initial_velocities_le :
    ∀ c > 0, ∀ M : ℝ, ∀ D : ℝ, 0 < D → ∃ C_D : ℝ, ∀ B : ℝ, ∀ fin : Phase → ℝ,
      IsShortDatum c M B fin → ∀ N : ℕ, 2 ≤ N →
      initialLaw fin N {Z₀ | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} ≤
        ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) := by
  intro c hc M D hD
  set k : ℕ := ⌈D + 1⌉₊ with hk
  have hkD : D + 1 ≤ k := Nat.le_ceil _
  refine ⟨|M| * (k.factorial : ℝ) / c ^ k, ?_⟩
  intro B fin h N hN
  have : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable
        (Filter.Eventually.of_forall fun z => (h.pos z).le), h.integral_eq_one]
    simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hmeasS : MeasurableSet {z : Phase | (N : ℝ) < ‖z.2‖} :=
    measurableSet_lt measurable_const (measurable_snd.norm)
  -- union bound
  have hunion : initialLaw fin N {Z₀ | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} ≤
      ∑ i : Fin N, initialLaw fin N {Z₀ | (N : ℝ) < ‖(Z₀ i).2‖} := by
    have : {Z₀ : Config N | ∃ i, (N : ℝ) < ‖(Z₀ i).2‖} =
        ⋃ i : Fin N, {Z₀ | (N : ℝ) < ‖(Z₀ i).2‖} := by ext; simp
    rw [this]
    exact measure_iUnion_fintype_le _ _
  have hmarg : ∀ i : Fin N, initialLaw fin N {Z₀ | (N : ℝ) < ‖(Z₀ i).2‖} =
      initialMeasure fin {z | (N : ℝ) < ‖z.2‖} := by
    intro i
    have := (measurePreserving_eval (fun _ : Fin N => initialMeasure fin) i).measure_preimage
      hmeasS.nullMeasurableSet
    exact this
  have htail := initialMeasure_velocity_tail_le h (N : ℝ)
  rw [Finset.sum_congr rfl fun i _ => hmarg i] at hunion
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hunion
  refine hunion.trans ?_
  have h1 : (N : ENNReal) * initialMeasure fin {z | (N : ℝ) < ‖z.2‖} ≤
      (N : ENNReal) * ENNReal.ofReal (Real.exp (-(c * N)) * M) :=
    mul_le_mul' le_rfl htail
  refine h1.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- real inequality
  have hexp : (c * N) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * N) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have hexp0 : 0 < Real.exp (c * N) := Real.exp_pos _
  have hneg : Real.exp (-(c * N)) = (Real.exp (c * N))⁻¹ := Real.exp_neg _
  have hkfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hNk : (N : ℝ) ^ (D + 1) ≤ (N : ℝ) ^ k := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 hkD
    simpa using this
  have hND : (N : ℝ) ^ (-D) = ((N : ℝ) ^ D)⁻¹ := Real.rpow_neg hNpos.le D
  have hNpD : (N : ℝ) ^ (D + 1) = (N : ℝ) ^ D * N := by
    rw [Real.rpow_add hNpos, Real.rpow_one]
  have hND0 : 0 < (N : ℝ) ^ D := Real.rpow_pos_of_pos hNpos D
  -- N^k e^{-cN} ≤ k!/c^k
  have hkey : (N : ℝ) ^ k * Real.exp (-(c * N)) ≤ (k.factorial : ℝ) / c ^ k := by
    rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ hexp0 (by positivity)]
    have : (c * N) ^ k ≤ Real.exp (c * N) * (k.factorial : ℝ) := by
      rwa [div_le_iff₀ hkfac] at hexp
    rw [mul_pow] at this
    nlinarith [this]
  have hM : M ≤ |M| := le_abs_self M
  have hE : 0 ≤ Real.exp (-(c * N)) := (Real.exp_pos _).le
  calc (N : ℝ) * (Real.exp (-(c * N)) * M)
      ≤ (N : ℝ) * (Real.exp (-(c * N)) * |M|) := by gcongr
    _ = |M| * ((N : ℝ) * Real.exp (-(c * N))) := by ring
    _ ≤ |M| * ((N : ℝ) ^ (D + 1) / (N : ℝ) ^ D * Real.exp (-(c * N))) := by
        rw [hNpD]; field_simp; exact le_rfl
    _ ≤ |M| * ((N : ℝ) ^ k * Real.exp (-(c * N)) / (N : ℝ) ^ D) := by
        gcongr
        rw [div_mul_eq_mul_div]
        gcongr
    _ ≤ |M| * ((k.factorial : ℝ) / c ^ k / (N : ℝ) ^ D) := by gcongr
    _ = |M| * (k.factorial : ℝ) / c ^ k * (N : ℝ) ^ (-D) := by rw [hND]; field_simp

end CoulombCutoff
