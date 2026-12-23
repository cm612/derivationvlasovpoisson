module

public import CoulombCutoff.Long.S1Intro.Visits
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S6Visits.AssemblyAux
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Consequences of Theorem 3 (rev3 §1.3)

Realises the sentences after Theorem 3 (rev3 L280-284; node B.1.16, R3.1.4, Q35, D18): "In particular
the number of particles entering a core up to time `T` is `O_D(N² ε²)`, hence `o(N)` when `β > 1/2`.
At `β = 67/120` the number of visiting pairs on a fixed short interval of positive length is of
order `N^{53/60}`. This counts encounters of the regularised system only."

Lean form (hypotheses of Theorem 1 as in `LongMainStatement`; `C_I` is `pairEncounterCount`, the
number of unordered pairs with `|X_i - X_j| ≤ ε` at some `t ∈ I`; a particle entering a core is in
such a pair, so the number of such particles is `≤ 2 C_{[0,T]}`):
* `fewEntries_of_visits`: `ℙ(C_{[0,T]} > C N² ε²) ≤ C N^{-D}`;
* `fewEntries_o_N` (D18: only for `β > 1/2`): for `δ > 0` the probability that `C_{[0,T]} > δ N`
  tends to `0`, for any sequence of cutoff kernels and flows (as in `EncounterCountLimit`);
* `visits_order_at_67_120`: at `β = 67/120` (`N² ε² = N^{53/60}`), for `0 ≤ a < b ≤ T` with `b - a`
  at most the `h₀` of Theorem 3 there are `c₁, c₂ > 0` such that
  `c₁ N^{53/60} ≤ C_{[a,b]} ≤ c₂ N^{53/60}` with probability `≥ 1 - C N^{-D}` (the constants `c₁, c₂`
  depend on `f` and `[a,b]` through `𝒜([a,b]) > 0`, the lower bound needs `𝒜 > 0` and `N^{-δ_β+ν} → 0`).
The last sentence ("counts encounters of the regularised system only") is a remark.

Differs from the paper: the interval of "fixed short length" is any `[a,b]` of length `≤ h₀`;
the constants of the order of magnitude depend on `f`.

Main declarations: `fewEntries_of_visits`, `fewEntries_o_N`, `visits_order_at_67_120`.
The proofs go through the conditional forms `fewEntries_of_visits_of_visits`,
`fewEntries_o_N_of_visits`, `visits_order_at_67_120_of_visits` (hypothesis `h : VisitsStatement`),
whose axioms are the standard three; the unconditional theorems are obtained from `visits_holds`
(`CoulombCutoff/MainTheoremLong.lean`; no import cycle, nothing imports this file). The
ingredients: `collisionRate_le_flux` (uniform `𝒜`), `vpLong_grad_bound` (uniform `‖∇E‖` from
`vp_bounds_long`), `collisionRate_Icc_pos` (`𝒜 > 0`, via `vp_mass_eq_one_of_isLongDatum` and the
continuity of `f_t`), a uniform grid `grid_cover` of `[0,T]` and `pairEncounterCount_le_cover`.
Differs from the paper: `𝒜 > 0` is proved from mass one and continuity of `f_t` for every `t`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- A grid covering `[0, T]` by `M` intervals of length `T / M` (B.1.16 helper). -/
theorem grid_cover {T : ℝ} {M : ℕ} (hT : 0 ≤ T) (hM : 0 < M) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∃ i < M, (i : ℝ) * (T / M) ≤ t ∧ t ≤ ((i : ℝ) + 1) * (T / M) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hMh : (M : ℝ) * (T / M) = T := by field_simp
  have hh0 : 0 ≤ T / M := div_nonneg hT hMr.le
  rcases eq_or_lt_of_le hh0 with h0 | hpos
  · have hT0 : T = 0 := by rw [← hMh, ← h0, mul_zero]
    refine ⟨0, hM, ?_, ?_⟩
    · rw [Nat.cast_zero, zero_mul]; exact ht.1
    · have : t = 0 := le_antisymm (hT0 ▸ ht.2) ht.1
      rw [this, Nat.cast_zero, zero_add, one_mul]; exact hh0
  · set k := ⌊t / (T / M)⌋₊ with hk
    have hk1 : (k : ℝ) ≤ t / (T / M) := Nat.floor_le (div_nonneg ht.1 hh0)
    have hk2 : t / (T / M) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hkM : k < M
    · refine ⟨k, hkM, ?_, ?_⟩
      · have := (le_div_iff₀ hpos).1 hk1
        linarith
      · have := (div_lt_iff₀ hpos).1 hk2
        linarith
    · push_neg at hkM
      have hMk : (M : ℝ) ≤ k := by exact_mod_cast hkM
      have hMt : (M : ℝ) * (T / M) ≤ t := by
        have := (le_div_iff₀ hpos).1 (hMk.trans hk1)
        linarith
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (by omega)), Nat.cast_one]
      refine ⟨M - 1, by omega, ?_, ?_⟩
      · rw [hM1]; nlinarith [ht.1]
      · rw [hM1]; nlinarith [ht.2]

/-- Subadditivity of the pair count over a finite cover (B.1.16 helper). -/
theorem pairEncounterCount_le_cover {N : ℕ} (Φ : ℝ → Config N → Config N) (ε : ℝ)
    (J : Set ℝ) (I : ℕ → Set ℝ) (s : Finset ℕ) (hJ : ∀ t ∈ J, ∃ i ∈ s, t ∈ I i)
    (Z₀ : Config N) :
    pairEncounterCount Φ ε J Z₀ ≤ ∑ i ∈ s, pairEncounterCount Φ ε (I i) Z₀ := by
  unfold pairEncounterCount
  calc Set.ncard {p : Fin N × Fin N | p.1 < p.2 ∧ ∃ t ∈ J, ‖(Φ t Z₀ p.1).1 - (Φ t Z₀ p.2).1‖ ≤ ε}
      ≤ Set.ncard (⋃ i ∈ s, {p : Fin N × Fin N | p.1 < p.2 ∧
          ∃ t ∈ I i, ‖(Φ t Z₀ p.1).1 - (Φ t Z₀ p.2).1‖ ≤ ε}) := by
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        rintro p ⟨hp, t, ht, hd⟩
        obtain ⟨i, hi, hti⟩ := hJ t ht
        exact Set.mem_biUnion hi ⟨hp, t, hti, hd⟩
    _ ≤ ∑ i ∈ s, Set.ncard {p : Fin N × Fin N | p.1 < p.2 ∧
          ∃ t ∈ I i, ‖(Φ t Z₀ p.1).1 - (Φ t Z₀ p.2).1‖ ≤ ε} := Finset.set_ncard_biUnion_le s _

/-- The deterministic value of `(N^{2} ε^{2})` at `ε = N^{-β}` (B.1.16 helper). -/
theorem sq_cutoffScale_eq (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 * cutoffScale β N ^ 2 = (N : ℝ) ^ (2 - 2 * β) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : cutoffScale β N = (N : ℝ) ^ (-β) := rfl
  rw [hc, ← Real.rpow_natCast ((N : ℝ) ^ (-β)) 2, ← Real.rpow_mul hN0.le,
    ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0]
  congr 1
  push_cast
  ring

/-- `δ_β > 0` on the range of Theorem 3 (B.1.12 helper). -/
theorem deltaBeta_pos_of_mem {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    0 < deltaBeta β := by
  have h1 : alphaBeta β ≤ 1 / 8 := by
    unfold alphaBeta
    exact max_le (by linarith [hβ.2]) (by linarith [hβ.2])
  unfold deltaBeta
  have := hβ.2
  apply div_pos _ (by norm_num)
  linarith

/-- Positivity of `ℝ^{...}` cutoff factor (B.1.16 helper). -/
theorem cutoff_sq_pos {β : ℝ} {N : ℕ} (hN : 1 ≤ N) : 0 < (N : ℝ) ^ 2 * cutoffScale β N ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  positivity


/-- The collision density is positive at a time where the fibre integrand is integrable
(B.6.8 helper): the integrand is positive on a nonempty open set of `ℝ³ × ℝ³ × ℝ³`, as `f_t`
is continuous with mass one. -/
theorem collisionDensity_pos_of_fiber {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hD : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (t : ℝ)
    (hint : Integrable (fun q : Pos × Pos × Pos =>
      ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2))) :
    0 < collisionDensity f t := by
  have hmass : ∫ z, f t z = 1 := vp_mass_eq_one_of_isLongDatum hω hD hf hf0 t
  have hcont : Continuous (f t) :=
    hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hopen : IsOpen {z : Phase | 0 < f t z} := isOpen_lt continuous_const hcont
  obtain ⟨z0, hz0⟩ : ∃ z0 : Phase, 0 < f t z0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : f t = fun _ => 0 := funext fun z => le_antisymm (hcon z) (hf.nonneg t z)
    rw [h0] at hmass
    simp at hmass
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen z0 hz0
  set e : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he
  set z1 : Phase := (z0.1, z0.2 + (r / 2 : ℝ) • e) with hz1
  have hnorm : ‖e‖ = 1 := by rw [he]; simp
  have hz1B : z1 ∈ Metric.ball z0 r := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [hz1, dist_self, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact max_lt hr (by linarith)
  have he0 : e ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : Pos => x 0) h
    simp [he] at h1
  have hsm0 : (r / 2 : ℝ) • e ≠ 0 := smul_ne_zero (half_pos hr).ne' he0
  have hv : z0.2 ≠ z1.2 := by
    intro h
    apply hsm0
    simpa [hz1] using h.symm
  set O : Set (Pos × Pos × Pos) := {q | (q.1, q.2.1) ∈ Metric.ball z0 r ∧
    (q.1, q.2.2) ∈ Metric.ball z0 r ∧ q.2.1 ≠ q.2.2} with hO
  have hOopen : IsOpen O := by
    have h1 : Continuous fun q : Pos × Pos × Pos => (q.1, q.2.1) := by fun_prop
    have h2 : Continuous fun q : Pos × Pos × Pos => (q.1, q.2.2) := by fun_prop
    exact (Metric.isOpen_ball.preimage h1).inter ((Metric.isOpen_ball.preimage h2).inter
      (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
  have hq0 : ((z0.1, z0.2, z1.2) : Pos × Pos × Pos) ∈ O := by
    refine ⟨?_, ?_, hv⟩
    · simpa using (Metric.mem_ball_self hr : z0 ∈ Metric.ball z0 r)
    · simpa using hz1B
  have hsupp : ∀ q ∈ O, 0 < ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2) := by
    rintro q ⟨h1, h2, h3⟩
    have p1 : 0 < f t (q.1, q.2.1) := hball h1
    have p2 : 0 < f t (q.1, q.2.2) := hball h2
    have p3 : 0 < ‖q.2.1 - q.2.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h3)
    exact mul_pos (mul_pos p3 p1) p2
  have hnonneg : 0 ≤ᵐ[volume] (fun q : Pos × Pos × Pos =>
      ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2)) :=
    Filter.Eventually.of_forall fun q =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (hf.nonneg t _)) (hf.nonneg t _)
  have hvol : Measure.IsOpenPosMeasure (volume : Measure (Pos × Pos × Pos)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsOpenPosMeasure
  have hI : 0 < ∫ q : Pos × Pos × Pos, ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2) := by
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg hint]
    exact lt_of_lt_of_le (hOopen.measure_pos volume ⟨_, hq0⟩)
      (measure_mono fun q hq => Function.mem_support.2 (hsupp q hq).ne')
  unfold collisionDensity
  exact mul_pos (by positivity) hI

/-- The collision rate of an interval of positive length is positive (B.1.16 helper, used for
`β = 67/120`): `𝒜([a,b]) = ∫_a^b α > 0` since `α > 0` a.e. on `[a, b]`. -/
theorem collisionRate_Icc_pos {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    0 < collisionRate f (Set.Icc a b) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  rw [collisionRate_Icc_eq f hab.le, intervalIntegral.integral_of_le hab.le]
  have hint := collisionIntegrand_integrable ω hω T hT W n fin hD f hf hf0
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
      Integrable (fun q : Pos × Pos × Pos =>
        ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2)) :=
    hint.prod_right_ae
  have hae' : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)), 0 < collisionDensity f t := by
    filter_upwards [hae] with t ht
    exact collisionDensity_pos_of_fiber hω' hD hf hf0 t ht
  have hsub : Set.Ioc a b ⊆ Set.Icc (0 : ℝ) T := fun x hx =>
    ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have hae'' : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), 0 < collisionDensity f t :=
    ae_restrict_of_ae_restrict_of_subset hsub hae'
  have hIcc : IntegrableOn (collisionDensity f) (Set.Icc (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1
      (collisionDensity_intervalIntegrable hω hT hD hf hf0)
  have hIoc : IntegrableOn (collisionDensity f) (Set.Ioc a b) :=
    hIcc.mono_set hsub
  rw [setIntegral_pos_iff_support_of_nonneg_ae (hae''.mono fun t ht => ht.le) hIoc]
  have hall : ∀ᵐ t, t ∈ Set.Ioc a b → 0 < collisionDensity f t :=
    (ae_restrict_iff' measurableSet_Ioc).1 hae''
  have hsub2 : Set.Ioc a b ≤ᵐ[volume] (Function.support (collisionDensity f) ∩ Set.Ioc a b) := by
    filter_upwards [hall] with t ht
    exact fun hmem => ⟨(ht hmem).ne', hmem⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.2 (by linarith))
    (measure_mono_ae hsub2)

/-- The field gradient is bounded uniformly over the solutions with datum `fin` on `[0, T]`
(B.1.16 helper; from `vp_bounds_long`). -/
theorem vpLong_grad_bound {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) :
    ∃ G : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hD
  refine ⟨C, fun f hf hf0 t ht x => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  exact (hV f hf hf0 φ hφ).fderiv_field_le t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x


/-- **`fewEntries_of_visits` from Theorem 3** (rev3 L280-281; B.1.16): the conditional form, with
`C_{[0,T]} ≤ M(A + C_V) N²ε²` on the good event of `VisitsStatement`, where `M` cells of length
`≤ h₀` cover `[0,T]` and `A` bounds `𝒜` uniformly (`collisionRate_le_flux`). -/
theorem fewEntries_of_visits_of_visits (h : VisitsStatement) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ D : ℝ, 0 < D →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 <
            (pairEncounterCount Φ (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω hω T hT β hβ c hc C₀ D hD W n fin hW
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨G, hG⟩ := vpLong_grad_bound hω hT hW
  obtain ⟨h₀, hh₀, hV⟩ := h G
  obtain ⟨CV, hCV⟩ := hV ω hω T hT β hβ c hc C₀ D (deltaBeta β) hD (deltaBeta_pos_of_mem hβ)
    W n fin hW
  obtain ⟨A, hA⟩ := collisionRate_le_flux ω T W n fin hω hT hW
  set M : ℕ := ⌈T / h₀⌉₊ with hM
  have hMpos : 0 < M := Nat.ceil_pos.2 (div_pos hT hh₀)
  have hMh : T / h₀ ≤ M := Nat.le_ceil _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMT : (M : ℝ) * (T / M) = T := by field_simp
  have hlen : T / M ≤ h₀ := by
    rw [div_le_iff₀ hMr]
    have := (div_le_iff₀ hh₀).1 hMh
    linarith
  have hcov : ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ i ∈ Finset.range M,
      t ∈ Set.Icc ((i : ℝ) * (T / M)) (((i : ℝ) + 1) * (T / M)) := by
    intro t ht
    obtain ⟨i, hi, h1, h2⟩ := grid_cover hT.le hMpos ht
    exact ⟨i, Finset.mem_range.2 hi, h1, h2⟩
  refine ⟨max ((M : ℝ) * (A + CV)) CV, ?_⟩
  intro f hf hf0 hdisp N hN Kε hKε Φ hΦ
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ : 0 < (N : ℝ) ^ 2 * cutoffScale β N ^ 2 := cutoff_sq_pos hN1
  have hexp : (N : ℝ) ^ (-deltaBeta β + deltaBeta β) = 1 := by
    rw [neg_add_cancel, Real.rpow_zero]
  have hbad := hCV f hf hf0 hdisp (hG f hf hf0) N hN Kε hKε Φ hΦ
  rw [hexp] at hbad
  refine le_trans (measure_mono ?_) (hbad.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro Z₀ hZ
    by_contra hcon
    have hnot : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ h₀ →
        |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
            ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)| ≤ CV := by
      intro a b ha hab hb hlen'
      by_contra hlt
      exact hcon ⟨a, b, ha, hab, hb, hlen', by simpa using lt_of_not_ge hlt⟩
    have hint : ∀ i ∈ Finset.range M,
        (pairEncounterCount Φ (cutoffScale β N)
          (Set.Icc ((i : ℝ) * (T / M)) (((i : ℝ) + 1) * (T / M))) Z₀ : ℝ) ≤
          (A + CV) * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) := by
      intro i hi
      have hi' : i < M := Finset.mem_range.1 hi
      have hTM : (0 : ℝ) ≤ T / M := div_nonneg hT.le hMr.le
      have ha : 0 ≤ (i : ℝ) * (T / M) := mul_nonneg (Nat.cast_nonneg _) hTM
      have hab : (i : ℝ) * (T / M) ≤ ((i : ℝ) + 1) * (T / M) :=
        mul_le_mul_of_nonneg_right (by linarith) hTM
      have hb : ((i : ℝ) + 1) * (T / M) ≤ T := by
        have h1 : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi'
        calc ((i : ℝ) + 1) * (T / M) ≤ (M : ℝ) * (T / M) :=
              mul_le_mul_of_nonneg_right h1 hTM
          _ = T := hMT
      have hl : ((i : ℝ) + 1) * (T / M) - (i : ℝ) * (T / M) ≤ h₀ := by
        have e : ((i : ℝ) + 1) * (T / M) - (i : ℝ) * (T / M) = T / M := by ring
        rw [e]; exact hlen
      have hk := hnot _ _ ha hab hb hl
      have hAi := hA f hf hf0 _ _ ha hab hb
      have hx : (pairEncounterCount Φ (cutoffScale β N)
          (Set.Icc ((i : ℝ) * (T / M)) (((i : ℝ) + 1) * (T / M))) Z₀ : ℝ) /
            ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) ≤ A + CV := by
        have := (abs_le.1 hk).2
        linarith
      exact (div_le_iff₀ hQ).1 hx
    have hsum : (pairEncounterCount Φ (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ) ≤
        ∑ i ∈ Finset.range M, (pairEncounterCount Φ (cutoffScale β N)
          (Set.Icc ((i : ℝ) * (T / M)) (((i : ℝ) + 1) * (T / M))) Z₀ : ℝ) := by
      have := pairEncounterCount_le_cover Φ (cutoffScale β N) (Set.Icc 0 T)
        (fun i : ℕ => Set.Icc ((i : ℝ) * (T / M)) (((i : ℝ) + 1) * (T / M)))
        (Finset.range M) hcov Z₀
      exact_mod_cast this
    have htot : (pairEncounterCount Φ (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ) ≤
        (M : ℝ) * ((A + CV) * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2)) := by
      calc _ ≤ _ := hsum
        _ ≤ ∑ i ∈ Finset.range M, (A + CV) * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) :=
            Finset.sum_le_sum hint
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hMC : (M : ℝ) * (A + CV) ≤ max ((M : ℝ) * (A + CV)) CV := le_max_left _ _
    have hfin : (M : ℝ) * ((A + CV) * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2)) ≤
        max ((M : ℝ) * (A + CV)) CV * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMC hQ.le
    have hZ' : max ((M : ℝ) * (A + CV)) CV * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 =
        max ((M : ℝ) * (A + CV)) CV * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) := by ring
    simp only [Set.mem_setOf_eq] at hZ
    linarith
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNr.le _)

/-- **`o(N)` entries from Theorem 3** (rev3 L281-282; B.1.16, D18): conditional form. -/
theorem fewEntries_o_N_of_visits (h : VisitsStatement) :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Ioc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ Kε : ℕ → Pos → Pos, (∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale β N) C₀ (Kε N)) →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N, (∀ N : ℕ, 2 ≤ N → IsParticleFlow (Kε N) (Φ N)) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ => initialLaw fin N {Z₀ | δ * N <
            (pairEncounterCount (Φ N) (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)}) atTop (𝓝 0) := by
  intro ω hω T hT β hβ c hc C₀ W n fin hW f hf hf0 hdisp Kε hKε Φ hΦ δ hδ
  have hβ' : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) := ⟨hβ.1.le, hβ.2⟩
  obtain ⟨C, hC⟩ := fewEntries_of_visits_of_visits h ω hω T hT β hβ' c hc C₀ 1 one_pos W n fin hW
  -- the exponent `2 - 2β` is below `1`
  have hγ : 0 < 2 * β - 1 := by linarith [hβ.1]
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 * β - 1))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(2 * β - 1)) < δ / (|C| + 1) :=
    (tendsto_order.1 hlim).2 _ (div_pos hδ (by positivity))
  have hup : Tendsto (fun N : ℕ => ENNReal.ofReal (C * (N : ℝ) ^ (-(1 : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
      simpa using this.const_mul C
    have h2 := ENNReal.tendsto_ofReal h1
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev, eventually_ge_atTop 2] with N hN2 hN
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- `C N² ε² ≤ δ N` for `N` large
  have hkey : C * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) ≤ δ * N := by
    rw [sq_cutoffScale_eq β hN1]
    have e : (N : ℝ) ^ (2 - 2 * β) = N * (N : ℝ) ^ (-(2 * β - 1)) := by
      rw [show (2 - 2 * β) = 1 + (-(2 * β - 1)) by ring, Real.rpow_add hNr, Real.rpow_one]
    rw [e]
    have hx : 0 ≤ (N : ℝ) ^ (-(2 * β - 1)) := Real.rpow_nonneg hNr.le _
    have hC' : C ≤ |C| := le_abs_self C
    have h3 : (N : ℝ) ^ (-(2 * β - 1)) * (|C| + 1) < δ := (lt_div_iff₀ (by positivity)).1 hN2
    have h4 : C * (N : ℝ) ^ (-(2 * β - 1)) ≤ |C| * (N : ℝ) ^ (-(2 * β - 1)) :=
      mul_le_mul_of_nonneg_right hC' hx
    have hfin : C * (N : ℝ) ^ (-(2 * β - 1)) ≤ δ := by
      nlinarith [abs_nonneg C]
    calc C * ((N : ℝ) * (N : ℝ) ^ (-(2 * β - 1))) = (N : ℝ) * (C * (N : ℝ) ^ (-(2 * β - 1))) := by
          ring
      _ ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_left hfin hNr.le
      _ = δ * N := by ring
  calc initialLaw fin N {Z₀ | δ * N <
          (pairEncounterCount (Φ N) (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)}
      ≤ initialLaw fin N {Z₀ | C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 <
          (pairEncounterCount (Φ N) (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)} := by
        refine measure_mono fun Z₀ hZ => ?_
        simp only [Set.mem_setOf_eq] at hZ ⊢
        have : C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 = C * ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) := by
          ring
        linarith
    _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 : ℝ))) :=
        hC f hf hf0 hdisp N hN (Kε N) (hKε N hN) (Φ N) (hΦ N hN)

/-- `N² ε² = N^{53/60}` at `β = 67/120` (B.1.16 helper). -/
theorem cutoff_sq_at_67_120 {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 * cutoffScale (67 / 120) N ^ 2 = (N : ℝ) ^ (53 / 60 : ℝ) := by
  rw [sq_cutoffScale_eq (67 / 120) hN]
  norm_num

/-- **Order of magnitude at `β = 67/120` from Theorem 3** (rev3 L282-283; B.1.16): conditional
form. The lower bound uses `𝒜([a,b]) > 0` (`collisionRate_Icc_pos`). -/
theorem visits_order_at_67_120_of_visits (h : VisitsStatement) :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ c : ℝ, 0 < c → ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → b - a ≤ h₀ → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ D : ℝ, 0 < D → ∃ C : ℝ,
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale (67 / 120) N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ¬ (c₁ * (N : ℝ) ^ (53 / 60 : ℝ) ≤
              (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) ∧
            (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) ≤
              c₂ * (N : ℝ) ^ (53 / 60 : ℝ))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro G
  obtain ⟨h₀, hh₀, hV⟩ := h G
  refine ⟨h₀, hh₀, ?_⟩
  intro ω hω T hT c hc C₀ W n fin hW f hf hf0 hG a b ha hab hb hlen
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hβ : (67 / 120 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) := by norm_num [Set.mem_Icc]
  have hApos := collisionRate_Icc_pos hω hT hW hf hf0 ha hab hb
  set A := collisionRate f (Set.Icc a b) with hAdef
  refine ⟨A / 2, 2 * A, by linarith, by linarith, ?_⟩
  intro D hD
  have hδ := deltaBeta_pos_of_mem hβ
  set ν : ℝ := deltaBeta (67 / 120) / 2 with hνdef
  have hν : 0 < ν := by rw [hνdef]; linarith
  obtain ⟨CV, hCV⟩ := hV ω hω T hT (67 / 120) hβ c hc C₀ D ν hD hν W n fin hW
  -- the error term tends to zero
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ν)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hν).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-ν) < A / (2 * (|CV| + 1)) :=
    (tendsto_order.1 hlim).2 _ (div_pos hApos (by positivity))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  set M₀ : ℕ := max 2 N₀ with hM₀
  refine ⟨max CV ((M₀ : ℝ) ^ D), ?_⟩
  intro N hN Kε hKε Φ hΦ
  have := initialLaw_isProb_of_isLongDatum hW N
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hND : 0 ≤ (N : ℝ) ^ (-D) := Real.rpow_nonneg hNr.le _
  by_cases hNM : M₀ ≤ N
  · have hbad := hCV f hf hf0 (Or.inl le_rfl) hG N hN Kε hKε Φ hΦ
    have hexp : -deltaBeta (67 / 120) + ν = -ν := by rw [hνdef]; ring
    rw [hexp] at hbad
    have hx0 : 0 ≤ (N : ℝ) ^ (-ν) := Real.rpow_nonneg hNr.le _
    have hCVle : CV * (N : ℝ) ^ (-ν) ≤ (|CV| + 1) * (N : ℝ) ^ (-ν) := by
      nlinarith [le_abs_self CV, abs_nonneg CV]
    have hsmall : CV * (N : ℝ) ^ (-ν) < A / 2 := by
      have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|CV| + 1))).1
        (hN₀ N (le_trans (le_max_right _ _) hNM))
      have h3 : (|CV| + 1) * (N : ℝ) ^ (-ν) * 2 = (N : ℝ) ^ (-ν) * (2 * (|CV| + 1)) := by ring
      linarith
    have hPpos : (0 : ℝ) < (N : ℝ) ^ (53 / 60 : ℝ) := Real.rpow_pos_of_pos hNr _
    refine le_trans (measure_mono ?_) (hbad.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro Z₀ hZ
      by_contra hcon
      have hk : |(pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) /
          ((N : ℝ) ^ 2 * cutoffScale (67 / 120) N ^ 2) - A| ≤ CV * (N : ℝ) ^ (-ν) := by
        by_contra hlt
        exact hcon ⟨a, b, ha, hab.le, hb, hlen, lt_of_not_ge hlt⟩
      rw [cutoff_sq_at_67_120 hN1] at hk
      have hx := abs_le.1 hk
      have hlo : A / 2 ≤ (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) /
          (N : ℝ) ^ (53 / 60 : ℝ) := by linarith [hx.1, hsmall]
      have hhi : (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) /
          (N : ℝ) ^ (53 / 60 : ℝ) ≤ 2 * A := by linarith [hx.2, hsmall, hApos]
      rw [Set.mem_setOf_eq] at hZ
      exact hZ ⟨(le_div_iff₀ hPpos).1 hlo, (div_le_iff₀ hPpos).1 hhi⟩
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hND
  · -- small `N` is absorbed in the constant
    push_neg at hNM
    refine (prob_le_one).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM0 : (0 : ℝ) < M₀ := by exact_mod_cast (show 0 < M₀ by omega)
    have hNM' : (N : ℝ) ≤ M₀ := by exact_mod_cast hNM.le
    have h1 : (1 : ℝ) ≤ (M₀ : ℝ) ^ D * (N : ℝ) ^ (-D) := by
      rw [Real.rpow_neg hNr.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hNr _)]
      exact Real.rpow_le_rpow hNr.le hNM' hD.le
    calc (1 : ℝ) ≤ (M₀ : ℝ) ^ D * (N : ℝ) ^ (-D) := h1
      _ ≤ max CV ((M₀ : ℝ) ^ D) * (N : ℝ) ^ (-D) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hND


/-- **Few particles enter a core** (rev3 L280-281, R3.1.4; B.1.16): `C_{[0,T]} = O_D(N² ε²)`. -/
theorem fewEntries_of_visits :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ D : ℝ, 0 < D →
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 <
            (pairEncounterCount Φ (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := fewEntries_of_visits_of_visits visits_holds

/-- **`o(N)` entries when `β > 1/2`** (rev3 L281-282, R3.1.4; B.1.16, D18). -/
theorem fewEntries_o_N :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Ioc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ Kε : ℕ → Pos → Pos, (∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale β N) C₀ (Kε N)) →
      ∀ Φ : (N : ℕ) → ℝ → Config N → Config N, (∀ N : ℕ, 2 ≤ N → IsParticleFlow (Kε N) (Φ N)) →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun N : ℕ => initialLaw fin N {Z₀ | δ * N <
            (pairEncounterCount (Φ N) (cutoffScale β N) (Set.Icc 0 T) Z₀ : ℝ)})
          atTop (𝓝 0) :=
  fewEntries_o_N_of_visits visits_holds

/-- **Order of magnitude at `β = 67/120`** (rev3 L282-283, R3.1.4; B.1.16): on a short interval of
positive length the number of visiting pairs is of order `N² ε² = N^{53/60}`. -/
theorem visits_order_at_67_120 :
    ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ c : ℝ, 0 < c → ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
      ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T → b - a ≤ h₀ → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ D : ℝ, 0 < D → ∃ C : ℝ,
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale (67 / 120) N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
        initialLaw fin N {Z₀ | ¬ (c₁ * (N : ℝ) ^ (53 / 60 : ℝ) ≤
              (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) ∧
            (pairEncounterCount Φ (cutoffScale (67 / 120) N) (Set.Icc a b) Z₀ : ℝ) ≤
              c₂ * (N : ℝ) ^ (53 / 60 : ℝ))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := visits_order_at_67_120_of_visits visits_holds

end CoulombCutoff
