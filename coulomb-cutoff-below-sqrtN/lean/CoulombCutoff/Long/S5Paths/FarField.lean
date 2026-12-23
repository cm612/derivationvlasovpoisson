module

public import CoulombCutoff.Long.S5Paths.Group
public import CoulombCutoff.Long.S5Paths.FarFieldAux
public import CoulombCutoff.Long.S5Paths.FarFieldProbAux
public import CoulombCutoff.Long.S2Law.LogDerivative
public import CoulombCutoff.Long.S3Shift.ShiftImageAux
public import CoulombCutoff.Long.S5Paths.Exponents
public import CoulombCutoff.Long.S2Law.Transfer
public import CoulombCutoff.Infra.Potential.CutoffError

/-!
# rev3 §5.2: the far field (node B.5.2)

Realises L1586-1603.  Split off `G = χ(2|·|/b) K_ε` (equal to `K_ε` up to `b/2`, zero beyond `b`),
`b = L^{-12.5}`.  At a fixed time, under the product law, Bernstein conditional on one label bounds
the error of the remaining field `(1/N)∑_{k≠i}(K_ε - G)(x_i - x_k)` relative to `E_t(x_i)` by
`C(√(𝒫/(Nb)) + 𝒫/(Nb²) + b + N⁻¹) ≲ L^{-11.98}` simultaneously in `i`, outside probability
`e^{-c𝒫}`; the force and its second moment are bounded by `C/b²` and `C/b`, the omitted field by
`C b`.  By comparison of laws, Fubini and Markov the exceptional times have total length
`O(e^{-c'𝒫})` outside probability `O_D(N^{-D})`.

Lean form: four claims for the parameter set `rangeOf β` (`eFar = 11.98` or `11.7`, §5.7):
`far_field_prob` (fixed time, product law `μ_t^{⊗N}`, `μ_t = g_t dz`); `far_field_numerics`;
`far_field_kernel` (the three kernel bounds, deterministic); `far_field_times` (the exceptional
times along the actual flow, up to the stops).
Differs from the paper: `E_t` is `selfField` of `f`; "second moment" is
`sup_x ∫ |K_ε - G|²(x - y) ρ_t(y) dy` with `ρ_t` the spatial density of `g_t`; the total length is
`≤ C' e^{-c'𝒫}` with `c', C'` chosen first; the integrated error on intervals of length `O(H)`
(L1597-1599) is a consequence and not restated.

Main declarations: `farKernelLong`, `far_field_prob`, `far_field_numerics`, `far_field_kernel`, `farBadFlow`, `far_field_times_fixed`, `far_field_bad_meas`,
`far_field_times`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The remaining kernel `K_ε - χ(2|·|/b) K_ε` (rev3 L1586-1589). -/
noncomputable def farKernelLong (χ : ℝ → ℝ) (Kε : Pos → Pos) (b : ℝ) (x : Pos) : Pos :=
  Kε x - χ (2 * ‖x‖ / b) • Kε x

/-- The error of the remaining field at label `i`: `|N⁻¹ ∑_{k≠i} (K_ε - G)(x_i - x_k) - E_t(x_i)|`. -/
noncomputable def farError {N : ℕ} (ω : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (Kε : Pos → Pos)
    (b : ℝ) (t : ℝ) (Z : Config N) (i : Fin N) : ℝ :=
  ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, farKernelLong χ Kε b ((Z i).1 - (Z k).1) -
    selfField ω f t (Z i).1‖

/-- **Far field, fixed time** (rev3 L1590-1598; B.5.2). -/
def FarFieldProbStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | ∃ i, C * (Real.sqrt ((rangeOf β).Pcal N / (N * (rangeOf β).bsc N)) +
            (rangeOf β).Pcal N / (N * (rangeOf β).bsc N ^ 2) + (rangeOf β).bsc N +
            (N : ℝ)⁻¹) < farError ω f χ Kε ((rangeOf β).bsc N) t Z i} ≤
        ENNReal.ofReal (Real.exp (-(c₀ * (rangeOf β).Pcal N)))

theorem far_numerics_gen (r : PathRange) {N : ℕ} (hN : 2 ≤ N)
    (h1 : (r.eP - 42 - r.eb) / 2 ≤ -r.eFar) (h2 : r.eP - 42 - 2 * r.eb ≤ -r.eFar)
    (h3 : r.eb ≤ -r.eFar) (h4 : -42 ≤ -r.eFar) :
    Real.sqrt (r.Pcal N / (N * r.bsc N)) +
        r.Pcal N / (N * r.bsc N ^ 2) + r.bsc N + (N : ℝ)⁻¹ ≤
      4 * lScale N ^ (-r.eFar) := by
  have hL : 1 < lScale N := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have mono : ∀ a b : ℝ, a ≤ b → lScale N ^ a ≤ lScale N ^ b :=
    fun a b h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have e1 : Real.sqrt (r.Pcal N / (N * r.bsc N)) ≤ lScale N ^ (-r.eFar) := by
    have : r.Pcal N / (N * r.bsc N) = lScale N ^ (r.eP - 42 - r.eb) := by
      unfold PathRange.Pcal PathRange.bsc
      rw [hNL, ← Real.rpow_add hL0, Real.rpow_sub hL0, Real.rpow_sub hL0, Real.rpow_add hL0]
      ring
    rw [this, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
    refine (mono _ _ ?_)
    linarith
  have e2 : r.Pcal N / (N * r.bsc N ^ 2) ≤ lScale N ^ (-r.eFar) := by
    have : r.Pcal N / (N * r.bsc N ^ 2) = lScale N ^ (r.eP - 42 - 2 * r.eb) := by
      unfold PathRange.Pcal PathRange.bsc
      rw [hNL, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0,
        Real.rpow_sub hL0, Real.rpow_sub hL0, Real.rpow_add hL0]
      ring_nf
    rw [this]; exact mono _ _ h2
  have e3 : r.bsc N ≤ lScale N ^ (-r.eFar) := mono _ _ h3
  have e4 : (N : ℝ)⁻¹ ≤ lScale N ^ (-r.eFar) := by
    rw [hNL, ← Real.rpow_neg hL0.le]; exact mono _ _ h4
  linarith

/-- `√(𝒫/(Nb)) + 𝒫/(Nb²) + b + N⁻¹ ≤ 4 L^{-eFar}` (rev3 L1595-1596; B.5.2). -/
theorem far_field_numerics (β : ℝ) (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt ((rangeOf β).Pcal N / (N * (rangeOf β).bsc N)) +
        (rangeOf β).Pcal N / (N * (rangeOf β).bsc N ^ 2) + (rangeOf β).bsc N + (N : ℝ)⁻¹ ≤
      4 * lScale N ^ (-(rangeOf β).eFar) := by
  unfold rangeOf
  split_ifs
  · exact far_numerics_gen _ hN (by norm_num [stdRange]) (by norm_num [stdRange])
      (by norm_num [stdRange]) (by norm_num [stdRange])
  · exact far_numerics_gen _ hN (by norm_num [extRange]) (by norm_num [extRange])
      (by norm_num [extRange]) (by norm_num [extRange])

/-- The kernel bounds: `|K_ε - G| ≤ C/b²`, `sup_x ∫ |K_ε - G|²(x-y) ρ_t(y) dy ≤ C/b`, and the
omitted field `sup_x ∫ |G|(x-y) ρ_t(y) dy ≤ C b` (rev3 L1597-1598; B.5.2). -/
def FarFieldKernelStatement : Prop :=
  PairDet fun N _ C e t =>
    (∀ x, ‖farKernelLong e.χ e.Kε ((rangeOf e.β).bsc N) x‖ ≤ C / (rangeOf e.β).bsc N ^ 2) ∧
    (∀ x, ∫ y, ‖farKernelLong e.χ e.Kε ((rangeOf e.β).bsc N) (x - y)‖ ^ 2 *
        spatialDensity e.g t y ≤ C / (rangeOf e.β).bsc N) ∧
    (∀ x, ∫ y, ‖e.Kε (x - y) - farKernelLong e.χ e.Kε ((rangeOf e.β).bsc N) (x - y)‖ *
        spatialDensity e.g t y ≤ C * (rangeOf e.β).bsc N)

/-- rev3 L1597-1598 (B.5.2). -/
theorem far_field_kernel : FarFieldKernelStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP σ _
  obtain ⟨R, hR0, hR⟩ := farAux_density_le hP
  set M : ℝ := 4 * max 1 |C₀| with hM
  have hM0 : 0 ≤ M := by positivity
  have hω1 : |ω| ≤ 1 := by
    have h := hP.ω_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  refine ⟨max (4 * M) (max (8 * Real.pi * R * M ^ 2) (4 * Real.pi * R * M)), 0, ?_⟩
  intro f φ N Kε _ hS _ t ht
  have hN2 := hS.two_le
  have hN1 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb : 0 < (rangeOf β).bsc N := by
    unfold PathRange.bsc lScale; positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  set b := (rangeOf β).bsc N with hbdef
  have hK := hS.kernel
  -- pointwise kernel bound
  have hKz : ∀ z : Pos, ‖Kε z‖ ≤ M * (‖z‖ ^ 2)⁻¹ := by
    intro z
    by_cases hz : z = 0
    · rw [hz, hK.apply_zero]; simp
    have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 := cutoffKernel_norm_le_s3 hK hω1 hε z
    rw [Real.rpow_neg (by positivity), Real.rpow_two] at h1
    have h2 : ((cutoffScale β N + ‖z‖) ^ 2)⁻¹ ≤ (‖z‖ ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hzp 2)
        (pow_le_pow_left₀ (norm_nonneg z) (show ‖z‖ ≤ cutoffScale β N + ‖z‖ by linarith) 2)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)
  have hχ := fun s => hP.profile.mem_Icc_fixedCore s
  have hF : ∀ z : Pos, ‖farKernelLong χ Kε b z‖ ≤ ‖Kε z‖ := by
    intro z
    unfold farKernelLong
    have : Kε z - χ (2 * ‖z‖ / b) • Kε z = (1 - χ (2 * ‖z‖ / b)) • Kε z := by
      rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hχ (2 * ‖z‖ / b)).2])]
    have := (hχ (2 * ‖z‖ / b)).1
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have hF0 : ∀ z : Pos, ‖z‖ < b / 2 → farKernelLong χ Kε b z = 0 := by
    intro z hz
    unfold farKernelLong
    rw [hP.profile.eq_one _ (by rw [div_le_one hb]; linarith), one_smul, sub_self]
  have hG : ∀ z : Pos, ‖Kε z - farKernelLong χ Kε b z‖ ≤ ‖Kε z‖ := by
    intro z
    unfold farKernelLong
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ _).2
  have hG0 : ∀ z : Pos, b ≤ ‖z‖ → Kε z - farKernelLong χ Kε b z = 0 := by
    intro z hz
    unfold farKernelLong
    rw [sub_sub_cancel, hP.profile.eq_zero _ (by rw [le_div_iff₀ hb]; linarith), zero_smul]
  have hρ := fun x => hR f φ N Kε hS.toPairSol t ht x
  have hCa : 4 * M ≤ max (4 * M) (max (8 * Real.pi * R * M ^ 2) (4 * Real.pi * R * M)) :=
    le_max_left _ _
  have hCb : 8 * Real.pi * R * M ^ 2 ≤
      max (4 * M) (max (8 * Real.pi * R * M ^ 2) (4 * Real.pi * R * M)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hCc : 4 * Real.pi * R * M ≤
      max (4 * M) (max (8 * Real.pi * R * M ^ 2) (4 * Real.pi * R * M)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro z
    by_cases hz : ‖z‖ < b / 2
    · rw [hF0 z hz]; simp only [norm_zero]; positivity
    · push Not at hz
      have h1 := (hF z).trans (hKz z)
      have h2 : (‖z‖ ^ 2)⁻¹ ≤ 4 / b ^ 2 := by
        have : (‖z‖ ^ 2)⁻¹ ≤ ((b / 2) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz 2)
        refine this.trans (le_of_eq ?_)
        field_simp
        norm_num
      calc ‖farKernelLong χ Kε b z‖ ≤ M * (4 / b ^ 2) := h1.trans (by gcongr)
        _ = 4 * M / b ^ 2 := by ring
        _ ≤ _ := by gcongr
  · intro x
    have hbp : 0 < b / 2 := by positivity
    have key := farAux_conv_le (h := fun z => M ^ 2 * tail4 (b / 2) z)
      (A := fun z => ‖farKernelLong χ Kε b z‖ ^ 2)
      ((integrable_tail4 hbp).const_mul _) (fun z => by positivity)
      (fun z => by
        by_cases hz : ‖z‖ < b / 2
        · simp only [hF0 z hz, norm_zero]
          have : 0 ≤ tail4 (b / 2) z := by
            unfold tail4; exact Set.indicator_nonneg (fun y hy => Real.rpow_nonneg (hbp.le.trans hy) _) _
          simpa using mul_nonneg (sq_nonneg M) this
        · push Not at hz
          have hzp : 0 < ‖z‖ := hbp.trans_le hz
          have h1 := (hF z).trans (hKz z)
          have e : tail4 (b / 2) z = ((‖z‖ ^ 2)⁻¹) ^ 2 := by
            unfold tail4
            rw [Set.indicator_of_mem (by exact hz), Real.rpow_neg hzp.le,
              show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [inv_pow, ← pow_mul]
          show ‖farKernelLong χ Kε b z‖ ^ 2 ≤ M ^ 2 * tail4 (b / 2) z
          rw [e, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (fun y => (hρ y).1) (fun y => (hρ y).2) x
    rw [integral_const_mul, integral_tail4 hbp] at key
    refine key.trans ?_
    have e : R * (M ^ 2 * (4 * Real.pi / (b / 2))) = 8 * Real.pi * R * M ^ 2 / b := by
      field_simp; ring
    rw [e]
    gcongr
  · intro x
    have key := farAux_conv_le
      (h := (Metric.ball (0 : Pos) b).indicator (fun z : Pos => M * ‖z‖ ^ (-(2 : ℝ))))
      (A := fun z => ‖Kε z - farKernelLong χ Kε b z‖)
      ((integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
        ((integrableOn_rpow_norm_ball (s := 2) (by norm_num) hb).const_mul M))
      (fun z => norm_nonneg _)
      (fun z => by
        by_cases hz : ‖z‖ < b
        · rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hz)]
          refine (hG z).trans ?_
          refine (hKz z).trans (le_of_eq ?_)
          by_cases hz0 : z = 0
          · simp [hz0]
          · rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
        · push Not at hz
          rw [hG0 z hz, norm_zero]
          exact Set.indicator_nonneg (fun y _ => by positivity) _)
      (fun y => (hρ y).1) (fun y => (hρ y).2) x
    rw [integral_indicator Metric.isOpen_ball.measurableSet, integral_const_mul,
      integral_rpow_norm_ball (s := 2) (by norm_num) hb] at key
    refine key.trans ?_
    have e : R * (M * (4 * Real.pi * b ^ ((3 : ℝ) - 2) / (3 - 2))) = 4 * Real.pi * R * M * b := by
      norm_num [Real.rpow_one]; ring
    rw [e]
    gcongr

/-- rev3 L1590-1598 (B.5.2). Route: conditional Bernstein (`row_bernstein_signed_vector`, union over
the labels at `t = 2𝒫`) for the centred rows `N⁻¹ (G(x_i - x_k) - m(x_i))`, `G = K_ε - χ K_ε`
(kernel bounds `far_field_kernel`), plus the deterministic bias
`|E_t - (1 - 1/N) E^{K_ε}| ≲ N⁻¹ + ε²` (`canonical_decomposition`) and the omitted field `≲ b`. -/
theorem far_field_prob : FarFieldProbStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem, hP.T_pos, hP.β_mem, hP.c_pos, hP.κ_mem, hP.datum, hP.mollifier, hP.moll_const⟩
  obtain ⟨Ck, Nk, hker⟩ := far_field_kernel ω T β c C₀ κ χ W n fin ϕ Cg hP 1 one_pos
  obtain ⟨Cc, Cσ, hcan⟩ := canonical_decomposition ω T β c κ W n fin ϕ Cg hLD C₀
  have hePpos : 0 < (rangeOf β).eP := by
    unfold rangeOf; split_ifs <;> simp [stdRange, extRange] <;> norm_num
  obtain ⟨N₁, hN₁⟩ := exists_union_numerics hePpos
  obtain ⟨R, hR0, hR⟩ := farAux_density_le hP
  obtain ⟨Cr, Cσ', Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos hP.datum hP.mollifier
    hP.moll_const
  set Ck' : ℝ := max Ck 0 + 1 with hCk'
  set Cc' : ℝ := max Cc 0 with hCc'
  have hCk0 : 1 ≤ Ck' := by have := le_max_right Ck 0; linarith
  have hCkle : Ck ≤ Ck' := by have := le_max_left Ck 0; linarith
  have hCc0 : 0 ≤ Cc' := le_max_right _ _
  have hCcle : Cc ≤ Cc' := le_max_left _ _
  set C₁ : ℝ := 2 * (4 * Real.sqrt Ck' + 3 * Ck') with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨1, max C₁ (max (2 * Cc') Ck'), by norm_num, max (max N₁ Nk) 2, ?_⟩
  intro f φ N Kε hS hN t ht
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNk : Nk ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hk1, hk2, hk3⟩ := hker f φ N Kε .score hS.toObs hNk t ht
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hN2
  obtain ⟨-, hpos, hint1, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set μ := vlasovMeasure g t with hμ
  have hprob : IsProbabilityMeasure μ := referenceDensity_isProbability hLD hLS hN2 ht
  have hgint : Integrable (g t) := by
    by_contra hni
    rw [integral_undef hni] at hint1
    exact zero_ne_one hint1
  have hρ := hR f φ N Kε hS t ht
  set ρ := spatialDensity g t with hρdef
  have hρint : Integrable ρ := by
    have : Integrable (g t) (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    exact this.integral_prod_left
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb : 0 < (rangeOf β).bsc N := by unfold PathRange.bsc lScale; positivity
  have hP0 : 0 < (rangeOf β).Pcal N := by unfold PathRange.Pcal lScale; positivity
  have hFc : Continuous (farKernelLong χ Kε ((rangeOf β).bsc N)) := by
    have := hP.profile.contDiff.continuous
    have hK := hS.kernel.continuous
    unfold farKernelLong
    fun_prop
  set b := (rangeOf β).bsc N with hbdef
  set P := (rangeOf β).Pcal N with hPdef
  set far' : Pos → Pos := farKernelLong χ Kε b with hfar'
  have hFb : ∀ x, ‖far' x‖ ≤ Ck' / b ^ 2 := fun x =>
    (hk1 x).trans (by gcongr)
  set A1 : ℝ := Ck' / b ^ 2 with hA1
  have hshift : ∀ x : Pos, Continuous (fun y : Pos => far' (x - y)) := fun x =>
    hFc.comp (continuous_const.sub continuous_id)
  have hm_eq : ∀ x : Pos, ∫ z' : Phase, far' (x - z'.1) ∂μ = ∫ y, ρ y • far' (x - y) := fun x =>
    integral_vlasov_fst (fun z => (hpos z).le) hgint (fun y => far' (x - y))
      (hshift x).stronglyMeasurable (B := A1) (fun y => hFb _)
  have hsec : ∀ x : Pos, ∫ z' : Phase, ‖far' (x - z'.1)‖ ^ 2 ∂μ ≤ Ck' / b := fun x => by
    have h2 : ∫ z' : Phase, ‖far' (x - z'.1)‖ ^ 2 ∂μ = ∫ y, ρ y • ‖far' (x - y)‖ ^ 2 :=
      integral_vlasov_fst (fun z => (hpos z).le) hgint (fun y => ‖far' (x - y)‖ ^ 2)
        (((hshift x).norm.pow 2).stronglyMeasurable) (B := A1 ^ 2) (fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hFb _) 2)
    rw [h2]
    have := hk2 x
    simp only [smul_eq_mul]
    calc ∫ y, ρ y * ‖far' (x - y)‖ ^ 2 = ∫ y, ‖far' (x - y)‖ ^ 2 * ρ y := by
          congr 1; funext y; ring
      _ ≤ Ck / b := this
      _ ≤ Ck' / b := by gcongr
  have hrow := far_row_union μ hFc (A1 := A1) (A2 := Ck' / b) (by positivity) (by positivity) hFb
    hsec (N := N) (by omega) (2 * P) (by positivity)
  have hω1 : |ω| ≤ 1 := by
    have h := hP.ω_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> simp [h]
  have hεpos : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hε2 : cutoffScale β N ^ 2 ≤ (N : ℝ)⁻¹ := by
    unfold cutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
      (by have := hP.β_mem.1; push_cast; linarith)
  obtain ⟨-, -, hfd, -⟩ := hcan f φ hLS N hN2 Kε hS.kernel t ht
  have hKc : Continuous Kε := hS.kernel.continuous
  set BK : ℝ := 4 * max 1 |C₀| * cutoffScale β N ^ (-2 : ℝ) with hBK
  have hKbd : ∀ z, ‖Kε z‖ ≤ BK := fun z =>
    (cutoffKernel_norm_le_s3 hS.kernel hω1 hεpos z).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hεpos
        (by linarith [norm_nonneg z]) (by norm_num)) (by positivity))
  have hKsh : ∀ x : Pos, Continuous (fun y : Pos => Kε (x - y)) := fun x =>
    hKc.comp (continuous_const.sub continuous_id)
  have hint_far : ∀ x : Pos, Integrable (fun y => ρ y • far' (x - y)) := fun x =>
    hρint.smul_of_top_left (memLp_top_of_bound (hshift x).aestronglyMeasurable A1
      (Filter.Eventually.of_forall fun y => hFb _))
  have hint_K : ∀ x : Pos, Integrable (fun y => ρ y • Kε (x - y)) := fun x =>
    hρint.smul_of_top_left (memLp_top_of_bound (hKsh x).aestronglyMeasurable BK
      (Filter.Eventually.of_forall fun y => hKbd _))
  have hD : ∀ x : Pos, ‖∫ y, ρ y • (Kε (x - y) - far' (x - y))‖ ≤ Ck' * b := fun x => by
    refine (norm_integral_le_integral_norm _).trans ?_
    have h3 := hk3 x
    calc ∫ y, ‖ρ y • (Kε (x - y) - far' (x - y))‖
        = ∫ y, ‖Kε (x - y) - far' (x - y)‖ * ρ y := by
          congr 1; funext y
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ y).1]
          ring
      _ ≤ Ck * b := h3
      _ ≤ Ck' * b := by gcongr
  have hdecomp : ∀ x : Pos, ∫ w : Phase, far' (x - w.1) ∂μ =
      kernelField Kε g t x - ∫ y, ρ y • (Kε (x - y) - far' (x - y)) := fun x => by
    rw [hm_eq]
    unfold kernelField
    simp only [smul_sub]
    rw [integral_sub (hint_K x) (hint_far x)]
    abel
  have hc1 : (((N - 1 : ℕ) : ℝ) / N) = 1 - (N : ℝ)⁻¹ := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp
  -- the pointwise error bound
  have herr : ∀ (Z : Config N) (i : Fin N), farError ω f χ Kε b t Z i ≤
      ‖∑ k ∈ Finset.univ.erase i, centredRow μ far' N (Z i) (Z k)‖ + 2 * Cc' * (N : ℝ)⁻¹ +
        Ck' * b := by
    intro Z i
    have hesum := sum_centredRow μ far' (by omega : 0 < N) Z i
    have hfdx := hfd (Z i).1
    have hDx := hD (Z i).1
    have hdx := hdecomp (Z i).1
    have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
    have hεN : Cc * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2) ≤ 2 * Cc' * (N : ℝ)⁻¹ := by
      have : Cc * ((N : ℝ)⁻¹ + cutoffScale β N ^ 2) ≤ Cc' * ((N : ℝ)⁻¹ + (N : ℝ)⁻¹) := by
        apply mul_le_mul hCcle (by linarith) (by positivity) hCc0
      linarith
    have hid : (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, far' ((Z i).1 - (Z k).1) -
        selfField ω f t (Z i).1 =
        ∑ k ∈ Finset.univ.erase i, centredRow μ far' N (Z i) (Z k) -
          (selfField ω f t (Z i).1 - (1 - (N : ℝ)⁻¹) • kernelField Kε g t (Z i).1) -
          (1 - (N : ℝ)⁻¹) • ∫ y, ρ y • (Kε ((Z i).1 - y) - far' ((Z i).1 - y)) := by
      rw [hesum, hdx, hc1]
      module
    unfold farError
    rw [hid]
    have h1 := norm_sub_le (∑ k ∈ Finset.univ.erase i, centredRow μ far' N (Z i) (Z k) -
          (selfField ω f t (Z i).1 - (1 - (N : ℝ)⁻¹) • kernelField Kε g t (Z i).1))
        ((1 - (N : ℝ)⁻¹) • ∫ y, ρ y • (Kε ((Z i).1 - y) - far' ((Z i).1 - y)))
    have h2 := norm_sub_le (∑ k ∈ Finset.univ.erase i, centredRow μ far' N (Z i) (Z k))
        (selfField ω f t (Z i).1 - (1 - (N : ℝ)⁻¹) • kernelField Kε g t (Z i).1)
    have hc1n : ‖(1 - (N : ℝ)⁻¹)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N))
        linarith)]
      linarith
    have h3 : ‖(1 - (N : ℝ)⁻¹) • ∫ y, ρ y • (Kε ((Z i).1 - y) - far' ((Z i).1 - y))‖ ≤ Ck' * b := by
      rw [norm_smul]
      calc _ ≤ 1 * ‖∫ y, ρ y • (Kε ((Z i).1 - y) - far' ((Z i).1 - y))‖ := by gcongr
        _ ≤ Ck' * b := by rw [one_mul]; exact hDx
    linarith
  set s1 : ℝ := Real.sqrt (P / (N * b)) with hs1
  set s2 : ℝ := P / (N * b ^ 2) with hs2
  have hs1n : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2n : 0 ≤ s2 := by positivity
  have hthr : Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * (4 * (Ck' / b) / (N : ℝ) ^ 2)) *
      (2 * P)) + 2 / 3 * (2 * A1 / N) * (2 * P)) ≤ C₁ * (s1 + s2) := by
    have hsq3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsK : 0 ≤ Real.sqrt Ck' := Real.sqrt_nonneg _
    have hsKsq : Real.sqrt Ck' ^ 2 = Ck' := Real.sq_sqrt (by linarith)
    have hs1sq : s1 ^ 2 = P / (N * b) := Real.sq_sqrt (by positivity)
    have hN1' : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have e1 : Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * (4 * (Ck' / b) / (N : ℝ) ^ 2)) * (2 * P)) ≤
        4 * Real.sqrt Ck' * s1 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (4 * Real.sqrt Ck' * s1) ^ 2 = 16 * Ck' * (P / (N * b)) := by
        rw [mul_pow, mul_pow, hsKsq, hs1sq]; ring
      rw [this]
      have h16 : 2 * (((N - 1 : ℕ) : ℝ) * (4 * (Ck' / b) / (N : ℝ) ^ 2)) * (2 * P) =
          16 * Ck' * (P / (N * b)) * (((N - 1 : ℕ) : ℝ) / N) := by
        field_simp; ring
      rw [h16]
      have : ((N - 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact hN1'
      have h0 : 0 ≤ 16 * Ck' * (P / (N * b)) := by positivity
      nlinarith
    have e2 : 2 / 3 * (2 * A1 / N) * (2 * P) = 8 / 3 * Ck' * s2 := by
      rw [hA1, hs2]; field_simp; ring
    rw [e2]
    have hmain : Real.sqrt 3 * (4 * Real.sqrt Ck' * s1 + 8 / 3 * Ck' * s2) ≤
        C₁ * (s1 + s2) := by
      have h1 : 0 ≤ 4 * Real.sqrt Ck' * s1 + 8 / 3 * Ck' * s2 := by positivity
      calc Real.sqrt 3 * (4 * Real.sqrt Ck' * s1 + 8 / 3 * Ck' * s2)
          ≤ 2 * (4 * Real.sqrt Ck' * s1 + 8 / 3 * Ck' * s2) := by gcongr
        _ ≤ C₁ * (s1 + s2) := by
          rw [hC₁]; nlinarith [mul_nonneg hsK hs1n, mul_nonneg (by linarith : (0 : ℝ) ≤ Ck') hs2n, hs1n, hs2n,
            mul_nonneg hsK hs2n, mul_nonneg (by linarith : (0 : ℝ) ≤ Ck') hs1n]
    refine le_trans ?_ hmain
    gcongr
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hCa : C₁ ≤ max C₁ (max (2 * Cc') Ck') := le_max_left _ _
  have hCb : 2 * Cc' ≤ max C₁ (max (2 * Cc') Ck') := (le_max_left _ _).trans (le_max_right _ _)
  have hCc : Ck' ≤ max C₁ (max (2 * Cc') Ck') := (le_max_right _ _).trans (le_max_right _ _)
  have hnum : ENNReal.ofReal (6 * N * Real.exp (-(2 * P))) ≤
      ENNReal.ofReal (Real.exp (-(1 * P))) := by
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul]
    exact hN₁ N hN1
  refine le_trans (measure_mono ?_) (hrow.trans hnum)
  intro Z hZ
  obtain ⟨i, hi⟩ := hZ
  refine ⟨i, ?_⟩
  have h1 := herr Z i
  refine hthr.trans ?_
  have hb0 : 0 ≤ b := hb.le
  nlinarith [mul_nonneg (sub_nonneg.2 hCa) (add_nonneg hs1n hs2n),
    mul_nonneg (sub_nonneg.2 hCb) hNinv0, mul_nonneg (sub_nonneg.2 hCc) hb0]


/-- The far-field exceptional event for the flow `Φ` together with the transfer constraint
`λ ≤ B p`, as a subset of `(s, Z₀) ∈ ℝ × Config N` (the set whose time slices are measured in
`far_field_times`). -/
def farBadFlow {N : ℕ} (ω : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (Kε : Pos → Pos) (β κ : ℝ)
    (g : ℝ → Phase → ℝ) (fin : Phase → ℝ) (Φ : ℝ → Config N → Config N) (B C : ℝ) :
    Set (ℝ × Config N) :=
  {p | (∃ i, C * lScale N ^ (-(rangeOf β).eFar) <
      farError ω f χ Kε ((rangeOf β).bsc N) p.1 (Φ p.1 p.2) i) ∧
    logRatio Φ g fin p.1 p.2 ≤ B * pLong β κ N}

/-- **Far field, one time, along the flow** (rev3 L1598-1600; B.5.2, sub-lemma of
`far_field_times`; risk L).  For every fixed `s ∈ [0, T]` the `initialLaw`-measure of
`{Z₀ | (s, Z₀) ∈ farBadFlow}` is `≤ C₁ e^{-c₁ 𝒫}`, for every threshold constant `C' ≥ C`.
Informal proof: `transfer_g` (`eq:transfer`) bounds the measure by `e^{Bp} μ_s^{⊗N}(bad_s)`;
`far_field_prob` with `far_field_numerics` bounds `μ_s^{⊗N}(bad_s) ≤ e^{-c₀ 𝒫}` for `N ≥ N₀`
(`C = 4 C_prob`); `B p ≤ (c₀/2) 𝒫` for `N ≥ N₁` since `p = L^{a}`, `a ≤ 5.0052 < 5.008`
(`aExp_le_std`, `aExp_le_ext`) so `p/𝒫 → 0`; for `N < max(N₀, N₁)` the measure is `≤ 1 ≤ C₁ e^{-c₁𝒫}`
by taking `C₁` large (`initialLaw` is a probability measure). -/
def FarFieldFixedStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B : ℝ, 0 < B → ∃ c₁ C C₁ : ℝ, 0 < c₁ ∧ 0 ≤ C₁ ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ C' : ℝ, C ≤ C' → ∀ s ∈ Set.Icc (0 : ℝ) T,
      initialLaw fin N {Z₀ | (s, Z₀) ∈
          farBadFlow ω f χ Kε β κ (referenceDensity ϕ Cg W fin φ N) fin Φ B C'} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(c₁ * (rangeOf β).Pcal N)))

/-- rev3 L1598-1600 (B.5.2), risk L; see `FarFieldFixedStatement`. -/
theorem far_field_times_fixed : FarFieldFixedStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B hB
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hP.ω_mem, hP.T_pos, hP.β_mem, hP.c_pos, hP.κ_mem, hP.datum, hP.mollifier, hP.moll_const⟩
  obtain ⟨c₀, Cp, hc₀, N₀, hprob⟩ := far_field_prob ω T β c C₀ κ χ W n fin ϕ Cg hP
  have hβ := hP.β_mem
  have hκ := hP.κ_mem
  set Cp' : ℝ := max Cp 0 with hCp'
  have hCp'0 : 0 ≤ Cp' := le_max_right _ _
  have hCpCp' : Cp ≤ Cp' := le_max_left _ _
  have hePnn : 0 ≤ (rangeOf β).eP := by
    unfold rangeOf; split_ifs <;> simp [stdRange, extRange] <;> norm_num
  -- the exponent gap `a ≤ eP - 1/1000`
  have hgap : aExp β κ ≤ (rangeOf β).eP - 1 / 1000 := by
    unfold rangeOf
    split_ifs with h
    · have := aExp_le_std h hκ.2
      simp only [stdRange]; norm_num at this ⊢; linarith
    · have := aExp_le_ext hβ.2 hκ.2
      simp only [extRange]; norm_num at this ⊢; linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N ∧ B * lScale N ^ (-(1 / 1000 : ℝ)) ≤ c₀ / 2 := by
    refine (Filter.eventually_ge_atTop 2).and ?_
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp
      (show Filter.Tendsto (fun N : ℕ => lScale N) Filter.atTop Filter.atTop from
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 42)).comp
          tendsto_natCast_atTop_atTop)).const_mul B
    rw [mul_zero] at h
    exact h.eventually (Iic_mem_nhds (by positivity))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hev
  set N₂ : ℕ := max (max N₀ N₁) 2 with hN₂
  set Pm : ℝ := lScale N₂ ^ (rangeOf β).eP with hPm
  refine ⟨c₀ / 2, 4 * Cp', max 1 (Real.exp (c₀ / 2 * Pm)), by positivity,
    le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro f φ N Kε hS Φ hΦ C' hC' s hs
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hN2 := hS.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hprobM : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hP.datum.integrable
        (Filter.Eventually.of_forall fun z => hP.datum.nonneg z), hP.datum.integral_eq_one]
    simp
  have hprob1 : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
  have hL0 : 0 ≤ lScale N := by unfold lScale; positivity
  have hL1 : 1 < lScale N := one_lt_lScale hN2
  by_cases hbig : N₂ ≤ N
  · have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hbig
    have hN1' : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hbig
    obtain ⟨-, hsmall⟩ := hN₁ N hN1'
    -- `B p ≤ (c₀/2) 𝒫`
    have hBp : B * pLong β κ N ≤ c₀ / 2 * (rangeOf β).Pcal N := by
      have h1 : pLong β κ N ≤ lScale N ^ (-(1 / 1000 : ℝ)) * (rangeOf β).Pcal N := by
        unfold pLong PathRange.Pcal
        rw [← Real.rpow_add (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
      calc B * pLong β κ N ≤ B * (lScale N ^ (-(1 / 1000 : ℝ)) * (rangeOf β).Pcal N) :=
            mul_le_mul_of_nonneg_left h1 hB.le
        _ = (B * lScale N ^ (-(1 / 1000 : ℝ))) * (rangeOf β).Pcal N := by ring
        _ ≤ c₀ / 2 * (rangeOf β).Pcal N :=
            mul_le_mul_of_nonneg_right hsmall (by unfold PathRange.Pcal; positivity)
    set S : Set (Config N) := {Z | ∃ i, Cp * (Real.sqrt ((rangeOf β).Pcal N / (N * (rangeOf β).bsc N)) +
            (rangeOf β).Pcal N / (N * (rangeOf β).bsc N ^ 2) + (rangeOf β).bsc N +
            (N : ℝ)⁻¹) < farError ω f χ Kε ((rangeOf β).bsc N) s Z i} with hSdef
    have hsub : {Z₀ | (s, Z₀) ∈ farBadFlow ω f χ Kε β κ (referenceDensity ϕ Cg W fin φ N) fin Φ B C'} ⊆
        {Z₀ | Φ s Z₀ ∈ S ∧ logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin s Z₀ ≤ B * pLong β κ N} := by
      rintro Z₀ ⟨⟨i, hi⟩, hl⟩
      refine ⟨⟨i, ?_⟩, hl⟩
      have hnum := far_field_numerics β hβ hN2
      have hnn : 0 ≤ Real.sqrt ((rangeOf β).Pcal N / (N * (rangeOf β).bsc N)) +
            (rangeOf β).Pcal N / (N * (rangeOf β).bsc N ^ 2) + (rangeOf β).bsc N + (N : ℝ)⁻¹ := by
        unfold PathRange.Pcal PathRange.bsc lScale; positivity
      have hLe : 0 ≤ lScale N ^ (-(rangeOf β).eFar) := by positivity
      calc Cp * _ ≤ Cp' * _ := mul_le_mul_of_nonneg_right hCpCp' hnn
        _ ≤ Cp' * (4 * lScale N ^ (-(rangeOf β).eFar)) := mul_le_mul_of_nonneg_left hnum hCp'0
        _ ≤ C' * lScale N ^ (-(rangeOf β).eFar) := by
            have : 4 * Cp' ≤ C' := hC'
            nlinarith
        _ < _ := hi
    have hμ := hprob f φ N Kε hS hN0 s hs
    have htr := transfer_g ω T β c κ W n fin ϕ Cg hLD C₀ f φ hLS N hN2 Kε hS.kernel Φ hΦ s hs B S
    refine (measure_mono hsub).trans (htr.trans ?_)
    refine (mul_le_mul_right hμ _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    have hC1 : 1 ≤ max 1 (Real.exp (c₀ / 2 * Pm)) := le_max_left _ _
    calc Real.exp (B * pLong β κ N + -(c₀ * (rangeOf β).Pcal N))
        ≤ Real.exp (-(c₀ / 2 * (rangeOf β).Pcal N)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 * Real.exp (-(c₀ / 2 * (rangeOf β).Pcal N)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC1 (Real.exp_pos _).le
  · push Not at hbig
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hP' : (rangeOf β).Pcal N ≤ Pm := by
      unfold PathRange.Pcal
      refine Real.rpow_le_rpow hL0 ?_ hePnn
      unfold lScale
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hbig.le) (by norm_num)
    have : Real.exp (c₀ / 2 * Pm) * Real.exp (-(c₀ / 2 * (rangeOf β).Pcal N)) ≥ 1 := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc (1 : ℝ) ≤ Real.exp (c₀ / 2 * Pm) * Real.exp (-(c₀ / 2 * (rangeOf β).Pcal N)) := this
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Joint measurability of the far-field bad set** (rev3 L1599, "Fubini"; B.5.2, sub-lemma of
`far_field_times`; risk M).  `farBadFlow` is a measurable subset of `ℝ × Config N`.  Informal proof:
`(s, Z₀) ↦ Φ s Z₀` is continuous (flow of a Lipschitz field, `IsParticleFlow`), `(s, x) ↦
selfField ω f s x`, `jointDensity` and the kernel sums are continuous resp. measurable in
`(s, Z)` (`f` is `C¹` in `(t, z)`, `vp_bounds_long`; `K_ε` continuous), `farError` and `logRatio` are
measurable compositions, the `∃ i` is a finite union. -/
def FarBadMeasStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
    ∀ B C : ℝ,
      MeasurableSet (farBadFlow ω f χ Kε β κ (referenceDensity ϕ Cg W fin φ N) fin Φ B C)

/-- rev3 L1599 (B.5.2), risk M; see `FarBadMeasStatement`. -/
theorem far_field_bad_meas : FarBadMeasStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP f φ N Kε hS Φ hΦ B C
  have hN2 := hS.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hK' : IsCutoffKernel ω (cutoffScale β N) (max C₀ 0) Kε :=
    ⟨hS.kernel.odd, hS.kernel.eq_outside,
      fun x y => (hS.kernel.lipschitz x y).trans (by gcongr; exact le_max_left _ _)⟩
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  -- joint continuity of the flow
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * max C₀ 0 * (cutoffScale β N ^ 3)⁻¹))
      (particleField Kε : Config N → Config N) := by
    apply LipschitzWith.of_dist_le_mul
    intro Z Z'
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact particleField_sub_le hε hC0 hK' Z Z'
  have hcΦ : Continuous (fun p : ℝ × Config N => Φ p.1 p.2) :=
    continuous_flow hL ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)
  have hΦm : Measurable (fun p : ℝ × Config N => Φ p.1 p.2) := hcΦ.measurable
  have hΦm' : Measurable (fun p : ℝ × Config N => Φ (-p.1) (p.2)) := by
    have hc' : Continuous (fun p : ℝ × Config N => Φ (-p.1) p.2) :=
      hcΦ.comp (continuous_neg.comp continuous_fst |>.prodMk continuous_snd)
    exact hc'.measurable
  have hKl : LipschitzWith (Real.toNNReal (max C₀ 0 * (cutoffScale β N ^ 3)⁻¹)) Kε := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hK'.lipschitz x y
  have hKm : Measurable Kε := hKl.continuous.measurable
  have hχm : Measurable χ := hP.profile.contDiff.continuous.measurable
  have hZm : ∀ i : Fin N, Measurable (fun p : ℝ × Config N => (Φ p.1 p.2) i) := fun i =>
    (measurable_pi_apply i).comp hΦm
  have hFK : Measurable (farKernelLong χ Kε ((rangeOf β).bsc N)) := by
    unfold farKernelLong
    have h1 : Measurable (fun x : Pos => χ (2 * ‖x‖ / (rangeOf β).bsc N)) :=
      hχm.comp ((measurable_norm.const_mul 2).div_const _)
    exact hKm.sub (h1.smul hKm)
  have hE : Measurable (fun p : ℝ × Pos => selfField ω f p.1 p.2) :=
    hS.sol.field_continuous.measurable
  have hbad : MeasurableSet {p : ℝ × Config N | ∃ i, C * lScale N ^ (-(rangeOf β).eFar) <
      farError ω f χ Kε ((rangeOf β).bsc N) p.1 (Φ p.1 p.2) i} := by
    simp only [Set.ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    refine measurableSet_lt measurable_const ?_
    unfold farError
    have hsum : Measurable (fun p : ℝ × Config N => ∑ k ∈ Finset.univ.erase i,
        farKernelLong χ Kε ((rangeOf β).bsc N) ((Φ p.1 p.2 i).1 - (Φ p.1 p.2 k).1)) := by
      refine Finset.measurable_sum _ fun k _ => hFK.comp ?_
      exact ((measurable_fst.comp (hZm i)).sub (measurable_fst.comp (hZm k)))
    have hsm : Measurable (fun p : ℝ × Config N => selfField ω f p.1 (Φ p.1 p.2 i).1) :=
      hE.comp (measurable_fst.prodMk (measurable_fst.comp (hZm i)))
    exact ((hsum.const_smul (N : ℝ)⁻¹).sub hsm).norm
  -- the logarithmic ratio
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem hP.T_pos hP.datum hP.mollifier
    hP.moll_const
  have hgm : Measurable (fun q : ℝ × Phase => referenceDensity ϕ Cg W fin φ N q.1 q.2) :=
    (hRD f hS.sol hS.init φ hS.char N hN2).1.continuous.measurable
  have hfinm : Measurable fin := hP.datum.measurable_fin
  generalize referenceDensity ϕ Cg W fin φ N = g at hgm ⊢
  have hΨ : Measurable (fun p : ℝ × Config N => (p.1, Φ p.1 p.2)) :=
    measurable_fst.prodMk hΦm
  have hlog : Measurable (fun p : ℝ × Config N =>
      logRatio Φ g fin p.1 p.2) := by
    unfold logRatio jointDensity
    refine Measurable.sub (Real.measurable_log.comp ?_) (Real.measurable_log.comp ?_)
    · refine Finset.measurable_prod _ fun i _ => ?_
      have h1 : Measurable (fun p : ℝ × Config N => Φ (-p.1) (Φ p.1 p.2) i) :=
        (measurable_pi_apply i).comp (hΦm'.comp hΨ)
      exact hfinm.comp h1
    · refine Finset.measurable_prod _ fun i _ => ?_
      have h1 : Measurable (fun p : ℝ × Config N => (p.1, Φ p.1 p.2 i)) :=
        measurable_fst.prodMk ((measurable_pi_apply i).comp hΦm)
      exact hgm.comp h1
  have hle : MeasurableSet {p : ℝ × Config N |
      logRatio Φ g fin p.1 p.2 ≤ B * pLong β κ N} :=
    measurableSet_le hlog measurable_const
  have hfin2 := hbad.inter hle
  unfold farBadFlow
  exact hfin2

/-- **Exceptional times of the far field** (rev3 L1598-1601; B.5.2): up to the stops, outside
probability `O_D(N^{-D})` the set of times at which the far-field error exceeds the bound has
length `≤ C' e^{-c'𝒫}`. -/
def FarFieldTimesStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D → ∃ c' C' C : ℝ, 0 < c' ∧
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ ts ∈ Set.Icc (0 : ℝ) T,
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
            PathData N).BeforeStop B Cs ts Z₀ ∧
          C' * Real.exp (-(c' * (rangeOf β).Pcal N)) <
            (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i,
              C * lScale N ^ (-(rangeOf β).eFar) <
                farError ω f χ Kε ((rangeOf β).bsc N) t (Φ t Z₀) i}).toReal} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D))

/-- rev3 L1598-1601 (B.5.2). Route: comparison of laws (`eq:transfer`), Fubini, Markov.
Assembled from `far_field_times_fixed` (transfer + `far_field_prob`), `far_field_bad_meas`
(joint measurability), `markov_time_set` (Fubini and Markov) and `exp_neg_rpow_le`
(`e^{-c' 𝒫} ≤ C N^{-D}`). -/
theorem far_field_times : FarFieldTimesStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP B Cs D hB hCs hD
  obtain ⟨c₁, Cth, C₁, hc₁, hC₁, hL1⟩ := far_field_times_fixed ω T β c C₀ κ χ W n fin ϕ Cg hP B hB
  have hePpos : 0 < (rangeOf β).eP := by
    unfold rangeOf; split_ifs <;> simp [stdRange, extRange] <;> norm_num
  obtain ⟨C₂, hC₂, hE⟩ := exp_neg_rpow_le (a := (rangeOf β).eP / 42) (c := c₁ / 2) (D := D)
    (by positivity) (by positivity) hD
  have hT := hP.T_pos
  set Cf : ℝ := max Cth (T * C₁ * C₂) with hCf
  refine ⟨c₁ / 2, 1, Cf, by positivity, ?_⟩
  intro f φ N Kε hS Φ hΦ
  have hN2 := hS.two_le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hprobM : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hP.datum.integrable
        (Filter.Eventually.of_forall fun z => hP.datum.nonneg z), hP.datum.integral_eq_one]
    simp
  have hprob : IsProbabilityMeasure (initialLaw fin N) := by unfold initialLaw; infer_instance
  set S := farBadFlow ω f χ Kε β κ (referenceDensity ϕ Cg W fin φ N) fin Φ B Cf with hSdef
  have hSmeas : MeasurableSet S := far_field_bad_meas ω T β c C₀ κ χ W n fin ϕ Cg hP f φ N Kε hS Φ hΦ B Cf
  have hq : ∀ s ∈ Set.Icc (0 : ℝ) T, initialLaw fin N {Z₀ | (s, Z₀) ∈ S} ≤
      ENNReal.ofReal (C₁ * Real.exp (-(c₁ * (rangeOf β).Pcal N))) :=
    fun s hs => hL1 f φ N Kε hS Φ hΦ Cf (le_max_left _ _) s hs
  have hM : 0 < 1 * Real.exp (-(c₁ / 2 * (rangeOf β).Pcal N)) := by positivity
  have mk := markov_time_set (initialLaw fin N) S hSmeas hT.le hq hM
  refine le_trans (measure_mono ?_) (mk.trans ?_)
  · rintro Z₀ ⟨ts, hts, hBS, hlen⟩
    refine lt_of_lt_of_le hlen ?_
    refine ENNReal.toReal_mono ?_ (measure_mono ?_)
    · refine ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) T) ≠ ⊤) (measure_mono ?_)
      intro t ht; exact ht.1
    · rintro t ⟨ht, hbad⟩
      refine ⟨⟨ht.1, ht.2.trans hts.2⟩, ?_, ?_⟩
      · obtain ⟨i, hi⟩ := hbad
        exact ⟨i, hi⟩
      · exact (hBS t ht).1
  · have hPc : (rangeOf β).Pcal N = (N : ℝ) ^ ((rangeOf β).eP / 42) := by
      unfold PathRange.Pcal lScale
      rw [← Real.rpow_mul hNpos.le]; congr 1; ring
    have h1 : T * (C₁ * Real.exp (-(c₁ * (rangeOf β).Pcal N))) /
        (1 * Real.exp (-(c₁ / 2 * (rangeOf β).Pcal N))) =
        T * C₁ * Real.exp (-(c₁ / 2 * (rangeOf β).Pcal N)) := by
      rw [one_mul, mul_div_assoc, mul_div_assoc]
      have : Real.exp (-(c₁ * (rangeOf β).Pcal N)) / Real.exp (-(c₁ / 2 * (rangeOf β).Pcal N)) =
          Real.exp (-(c₁ / 2 * (rangeOf β).Pcal N)) := by
        rw [div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [h1]
    apply ENNReal.ofReal_le_ofReal
    have h2 := hE N (by omega)
    rw [← hPc] at h2
    calc T * C₁ * Real.exp (-(c₁ / 2 * (rangeOf β).Pcal N)) ≤ T * C₁ * (C₂ * (N : ℝ) ^ (-D)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (T * C₁ * C₂) * (N : ℝ) ^ (-D) := by ring
      _ ≤ Cf * (N : ℝ) ^ (-D) := by
          gcongr
          exact le_max_right _ _

end CoulombCutoff
