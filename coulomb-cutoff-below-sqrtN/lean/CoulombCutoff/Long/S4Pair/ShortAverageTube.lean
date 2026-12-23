module

public import CoulombCutoff.Long.S4Pair.Defs
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Block-start reference encounters for the short average (rev3 §4.7)

The symmetric indicator is measurable by compact projection of the closed visit condition.
The conditional mass in a deterministic block is bounded by a time mesh with spacing
`r / V`: each mesh point costs a spatial-ball mass of order `r^3`. For Vlasov
characteristics the spatial bound follows by transport of the reference measure and the
uniform integrable velocity profile; the speed of the relative position is bounded by
phase-space flow stability. The bound also covers the last block extending beyond `T`,
up to `T + 1`.

At block length at most `2 L^{-13}`, phase-distance cutoff `C_d L^{1.1}` and
visit radius `C_r L^{-20}`, the conditional mass is at most `C L^{-51.9}`.
This supplies the indicator input to Lemma 12, but does not estimate `Rlong`.

The reference-profile and relative-displacement arguments also appear in
`Long/S5Paths/PathtubeAux.lean`. They are kept independent of §5 here to avoid
a dependency through `ShortAverage`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

def shortAvgTubeRel (X : ℝ → Phase → Pos) (J D r : ℝ) : Set (Phase × Phase) :=
  {q | phaseDist q.1 q.2 ≤ D ∧ ∃ s ∈ Set.Icc (0 : ℝ) J, ‖X s q.1 - X s q.2‖ ≤ r}

theorem shortAvgTubeRel_closed {X : ℝ → Phase → Pos}
    (hX : Continuous (Function.uncurry X)) (J D r : ℝ) :
    IsClosed (shortAvgTubeRel X J D r) := by
  have h1 : Continuous (fun p : Set.Icc (0 : ℝ) J × (Phase × Phase) =>
      X p.1 p.2.1) :=
    hX.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) J × (Phase × Phase) =>
      ((p.1 : ℝ), p.2.1))
  have h2 : Continuous (fun p : Set.Icc (0 : ℝ) J × (Phase × Phase) =>
      X p.1 p.2.2) :=
    hX.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) J × (Phase × Phase) =>
      ((p.1 : ℝ), p.2.2))
  have hcl : IsClosed {p : Set.Icc (0 : ℝ) J × (Phase × Phase) |
      ‖X p.1 p.2.1 - X p.1 p.2.2‖ ≤ r} := isClosed_le (h1.sub h2).norm continuous_const
  have hex : IsClosed {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) J,
      ‖X s q.1 - X s q.2‖ ≤ r} := by
    have := (isClosedMap_snd_of_compactSpace (X := Set.Icc (0 : ℝ) J) (Y := Phase × Phase)) _ hcl
    convert this using 1
    ext q
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨(⟨s, hs⟩, q), h, rfl⟩
    · rintro ⟨⟨⟨s, hs⟩, q'⟩, h, rfl⟩
      exact ⟨s, hs, h⟩
  have hd : Continuous (fun q : Phase × Phase => phaseDist q.1 q.2) := by
    unfold phaseDist; fun_prop
  exact (isClosed_le hd continuous_const).inter hex

noncomputable def shortAvgBlockVisit (X : ℝ → Phase → Pos) (J D r : ℝ)
    (z z' : Phase) : ℝ :=
  (shortAvgTubeRel X J D r).indicator (fun _ => 1) (z, z')

theorem shortAvgBlockVisit_measurable {X : ℝ → Phase → Pos}
    (hX : Continuous (Function.uncurry X)) (J D r : ℝ) :
    Measurable (Function.uncurry (shortAvgBlockVisit X J D r)) :=
  measurable_const.indicator (shortAvgTubeRel_closed hX J D r).measurableSet

theorem shortAvgBlockVisit_symm (X : ℝ → Phase → Pos) (J D r : ℝ) (z z' : Phase) :
    shortAvgBlockVisit X J D r z z' = shortAvgBlockVisit X J D r z' z := by
  classical
  have he : (z, z') ∈ shortAvgTubeRel X J D r ↔ (z', z) ∈ shortAvgTubeRel X J D r := by
    unfold shortAvgTubeRel
    simp only [Set.mem_ofPred_eq]
    have hd : phaseDist z z' = phaseDist z' z := by
      unfold phaseDist
      rw [norm_sub_rev z.1 z'.1, norm_sub_rev z.2 z'.2]
    have hp : ∀ s : ℝ, ‖X s z - X s z'‖ = ‖X s z' - X s z‖ := fun s => norm_sub_rev _ _
    simp only [hd, hp]
  simp only [shortAvgBlockVisit, Set.indicator, he]

theorem shortAvgBlockVisit_bounds (X : ℝ → Phase → Pos) (J D r : ℝ) (z z' : Phase) :
    0 ≤ shortAvgBlockVisit X J D r z z' ∧ shortAvgBlockVisit X J D r z z' ≤ 2 := by
  classical
  unfold shortAvgBlockVisit Set.indicator
  split <;> norm_num

/-- Uniform conditional tube mass from fixed-time spatial mass and relative-speed bounds.
The mesh includes the last full step and does not go past the block end. -/
theorem shortAvgTubeRel_mass (μ : Measure Phase) (X : ℝ → Phase → Pos) {J D r V C : ℝ}
    (hJ : 0 ≤ J) (hr : 0 < r) (hV : 0 < V) (hC : 0 ≤ C)
    (hrel : ∀ z z', phaseDist z z' ≤ D → ∀ s ∈ Set.Icc (0 : ℝ) J,
      ∀ t ∈ Set.Icc (0 : ℝ) J,
        ‖(X s z - X s z') - (X t z - X t z')‖ ≤ V * |s - t|)
    (hball : ∀ s ∈ Set.Icc (0 : ℝ) J, ∀ x : Pos,
      μ {z' | ‖X s z' - x‖ ≤ 2 * r} ≤ ENNReal.ofReal (C * r ^ 3))
    (z : Phase) :
    μ {z' | (z, z') ∈ shortAvgTubeRel X J D r} ≤ ENNReal.ofReal (C * (r ^ 3 + J * V * r ^ 2)) := by
  let δ : ℝ := r / V
  have hδ : 0 < δ := div_pos hr hV
  let M := ⌊J / δ⌋₊ + 1
  let E : ℕ → Set Phase := fun k =>
    {z' | (k : ℝ) * δ ∈ Set.Icc 0 J ∧ ‖X ((k : ℝ) * δ) z' - X ((k : ℝ) * δ) z‖ ≤ 2 * r}
  have hcov : {z' | (z, z') ∈ shortAvgTubeRel X J D r} ⊆ ⋃ k ∈ Finset.range M, E k := by
    rintro z' ⟨hd, s, hs, hclose⟩
    let k : ℕ := ⌊s / δ⌋₊
    have hk : (k : ℝ) * δ ≤ s := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg hs.1 hδ.le))
    have hks : s < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (s / δ))
    have hkJ : (k : ℝ) * δ ∈ Set.Icc 0 J := ⟨by positivity, hk.trans hs.2⟩
    have hkM : k ∈ Finset.range M :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hs.2 hδ.le)))
    refine Set.mem_iUnion₂.2 ⟨k, hkM, hkJ, ?_⟩
    have hD := hrel z z' hd s hs ((k : ℝ) * δ) hkJ
    have hstep : V * |s - (k : ℝ) * δ| ≤ r := by
      rw [abs_of_nonneg (sub_nonneg.2 hk)]
      calc V * (s - (k : ℝ) * δ) ≤ V * δ := mul_le_mul_of_nonneg_left (by linarith) hV.le
        _ = r := by change V * (r / V) = r; field_simp
    rw [norm_sub_rev]
    calc ‖X ((k : ℝ) * δ) z - X ((k : ℝ) * δ) z'‖ =
        ‖(X s z - X s z') - ((X s z - X s z') -
          (X ((k : ℝ) * δ) z - X ((k : ℝ) * δ) z'))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith [hD.trans hstep]
  have hE (k : ℕ) : μ (E k) ≤ ENNReal.ofReal (C * r ^ 3) := by
    by_cases hkJ : (k : ℝ) * δ ∈ Set.Icc 0 J
    · apply le_trans ?_ (hball _ hkJ (X ((k : ℝ) * δ) z))
      apply measure_mono
      intro z' hz'
      exact hz'.2
    · have hEmpty : E k = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro z' hz'
        exact hkJ hz'.1
      rw [hEmpty, measure_empty]
      exact zero_le
  have hM : (M : ℝ) ≤ J / δ + 1 := by
    push_cast [M]
    linarith [Nat.floor_le (div_nonneg hJ hδ.le)]
  calc
    _ ≤ μ (⋃ k ∈ Finset.range M, E k) := measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range M, μ (E k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range M, ENNReal.ofReal (C * r ^ 3) := Finset.sum_le_sum fun k _ => hE k
    _ = ENNReal.ofReal ((M : ℝ) * (C * r ^ 3)) := by
      rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq ?_
      dsimp [δ]
      field_simp
      ring

theorem shortAvgBlockVisit_integral (μ : Measure Phase) {X : ℝ → Phase → Pos}
    (hX : Continuous (Function.uncurry X)) (J D r : ℝ) (z : Phase) :
    ∫ z', shortAvgBlockVisit X J D r z z' ∂μ =
      (μ {z' | (z, z') ∈ shortAvgTubeRel X J D r}).toReal := by
  let E : Set Phase := {z' | (z, z') ∈ shortAvgTubeRel X J D r}
  have hm : MeasurableSet E := (shortAvgTubeRel_closed hX J D r).measurableSet.preimage
    (measurable_const.prodMk measurable_id)
  change ∫ z', E.indicator (fun _ => (1 : ℝ)) z' ∂μ = _
  rw [integral_indicator hm, integral_const, smul_eq_mul, mul_one]
  simp [Measure.real, E]

theorem shortAvg_tube_scale {L J Cr Cv C : ℝ} (hL : 1 ≤ L) (hJ : J ≤ 2 * L ^ (-(13 : ℝ)))
    (hr : 0 ≤ Cr) (hv : 0 ≤ Cv) (hc : 0 ≤ C) :
    C * ((Cr * L ^ (-(20 : ℝ))) ^ 3 +
      J * (Cv * L ^ (11 / 10 : ℝ)) * (Cr * L ^ (-(20 : ℝ))) ^ 2) ≤
      C * (Cr ^ 3 + 2 * Cv * Cr ^ 2) * L ^ (-(519 / 10 : ℝ)) := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hpow3 : (L ^ (-(20 : ℝ))) ^ 3 = L ^ (-(60 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have hpow2 : (L ^ (-(20 : ℝ))) ^ 2 = L ^ (-(40 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have hprod : L ^ (-(13 : ℝ)) * L ^ (11 / 10 : ℝ) * L ^ (-(40 : ℝ)) =
      L ^ (-(519 / 10 : ℝ)) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    congr 1
    norm_num
  have h60 := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : -(60 : ℝ) ≤ -(519 / 10 : ℝ))
  have hs : C * ((Cr * L ^ (-(20 : ℝ))) ^ 3 +
      J * (Cv * L ^ (11 / 10 : ℝ)) * (Cr * L ^ (-(20 : ℝ))) ^ 2) ≤
      C * ((Cr * L ^ (-(20 : ℝ))) ^ 3 +
        (2 * L ^ (-(13 : ℝ))) * (Cv * L ^ (11 / 10 : ℝ)) * (Cr * L ^ (-(20 : ℝ))) ^ 2) := by
    gcongr
  refine hs.trans ?_
  rw [mul_pow, mul_pow, hpow2, hpow3]
  calc
    _ = C * (Cr ^ 3 * L ^ (-(60 : ℝ)) +
        (2 * Cv * Cr ^ 2) * (L ^ (-(13 : ℝ)) * L ^ (11 / 10 : ℝ) * L ^ (-(40 : ℝ)))) := by ring
    _ ≤ _ := by
      rw [hprod, mul_assoc C, add_mul]
      gcongr


open Metric

def shortAvgRefPos (φ : ℝ → ℝ → Phase → Phase) (a s : ℝ) (z : Phase) : Pos :=
  (φ (a + s) a z).1

def shortAvgRefVel (φ : ℝ → ℝ → Phase → Phase) (a s : ℝ) (z : Phase) : Pos :=
  (φ (a + s) a z).2

theorem shortAvg_angleBr_rpow_le {n : ℝ} (hn : 0 ≤ n) {D : ℝ} (v w : Pos) (h : ‖v - w‖ ≤ D) :
    angleBr w ^ (-n) ≤ Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans h
  set s := Real.sqrt (2 + 2 * D ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hw0 : 0 < angleBr w := Real.sqrt_pos.2 (by positivity)
  have hv0 : 0 < angleBr v := Real.sqrt_pos.2 (by positivity)
  have key : angleBr v ≤ s * angleBr w := by
    unfold angleBr
    rw [hs, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have h1 : ‖v‖ ≤ ‖w‖ + D := by
      have := norm_le_norm_add_norm_sub' v w
      linarith
    have h2 : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * D ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg v) h1 2
      nlinarith [sq_nonneg (‖w‖ - D)]
    nlinarith [sq_nonneg ‖w‖, sq_nonneg D, mul_nonneg (sq_nonneg D) (sq_nonneg ‖w‖)]
  have h3 : angleBr v / s ≤ angleBr w := by rw [div_le_iff₀ hs0]; linarith
  calc angleBr w ^ (-n) ≤ (angleBr v / s) ^ (-n) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
    _ = s ^ n * angleBr v ^ (-n) := by
        rw [Real.div_rpow hv0.le hs0.le, Real.rpow_neg hv0.le, Real.rpow_neg hs0.le]
        field_simp


/-- Uniform constants for the reference density and the flow: `g_t ≤ G` on `[0, T]`, the velocity
profile of `g_t(x, ·)` has lower integral `≤ R`, and the flows `φ_{s,t}` with `s, t ∈ [-1, T+1]` are
`Lip`-Lipschitz. -/
theorem shortAvgVp_consts {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ G R Lip : ℝ, 0 ≤ G ∧ 0 ≤ R ∧ 0 ≤ Lip ∧
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos) (ob : PairObs),
      PairSolObs ω T β c C₀ fin f φ N Kε ob →
        (∀ t ∈ Set.Icc (0 : ℝ) (T + 1), ∀ z, 0 ≤ referenceDensity ϕ Cg W fin φ N t z ∧
            referenceDensity ϕ Cg W fin φ N t z ≤ G) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (T + 1), ∀ x : Pos,
            ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v)) ≤
              ENNReal.ofReal R) ∧
        (∀ s ∈ Set.Icc (-1 : ℝ) (T + 1 + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1 + 1),
            ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) := by
  obtain ⟨Cb, α, hCb⟩ := vp_bounds_long ω hP.ω_mem (T + 1) (by linarith [hP.T_pos]) W n fin hP.datum
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hP.ω_mem (T := T + 1) (by linarith [hP.T_pos]) hP.datum hP.mollifier
    hP.moll_const
  obtain ⟨CW, hCW⟩ := hP.datum.W_decay
  have hn0 : 0 ≤ n := by linarith [hP.datum.n_gt]
  have hT : 0 < T + 1 := by linarith [hP.T_pos]
  set Cb' := |Cb| with hCb'
  set D : ℝ := Cb' * (T + 1 + 1 - -1) * (T + 1) with hD
  have hD0 : 0 ≤ D := mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hT.le
  set I : ℝ := ∫ v : Pos, angleBr v ^ (-n) with hI
  have hint := vpLong_integrable_angleBr_rpow_neg hP.datum.n_gt
  have hI0 : 0 ≤ I := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hAng : ∀ w : Pos, angleBr w ^ (-n) ≤ 1 := fun w => by
    have h1 : 1 ≤ angleBr w := by
      unfold angleBr
      exact Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w‖])
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
  refine ⟨|Cr| * |CW|, |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * I)),
    |Cb|, by positivity, by positivity, abs_nonneg _, ?_⟩
  intro f φ N Kε ob hS
  have hB := hCb f hS.sol hS.init φ hS.char
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  have hgpos : ∀ t ∈ Set.Icc (0 : ℝ) (T + 1), ∀ z, 0 < referenceDensity ϕ Cg W fin φ N t z := by
    intro t ht z
    obtain ⟨-, hpos, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hpos z
  have hgW : ∀ t ∈ Set.Icc (0 : ℝ) (T + 1), ∀ z, referenceDensity ϕ Cg W fin φ N t z ≤
      |Cr| * transportedWeight W φ t z := by
    intro t ht z
    obtain ⟨-, hpos, -, -, -, -, hb, -⟩ := hbt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1 := hb z
    have h2 : ‖fderiv ℝ (referenceDensity ϕ Cg W fin φ N t) z‖ +
        referenceDensity ϕ Cg W fin φ N t z *
          ‖score (referenceDensity ϕ Cg W fin φ N) t z‖ ^ 2 ≥ 0 := by
      have := hpos z; positivity
    have h3 : referenceDensity ϕ Cg W fin φ N t z ≤ Cr * transportedWeight W φ t z := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hP.datum.W_pos _).le)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht z
    refine ⟨(hgpos t ht z).le, (hgW t ht z).trans ?_⟩
    have hW := hCW (φ 0 t z)
    have : transportedWeight W φ t z ≤ |CW| := by
      unfold transportedWeight
      refine hW.trans ?_
      calc CW * Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n)
          ≤ |CW| * Real.sqrt (1 + ‖(φ 0 t z).2‖ ^ 2) ^ (-n) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        _ ≤ |CW| * 1 := mul_le_mul_of_nonneg_left (hAng _) (abs_nonneg _)
        _ = |CW| := mul_one _
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  · intro t ht x
    have hdisp : ∀ v : Pos, ‖v - (φ 0 t (x, v)).2‖ ≤ D := by
      intro v
      have hE : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1 + 1), ∀ y, ‖selfField ω f τ y‖ ≤ Cb' := fun τ hτ y =>
        (hB.field_le τ hτ y).trans (le_abs_self _)
      have h := vpLong_char_free_dist_le hS.char hE (abs_nonneg _) (by linarith)
        (a := -1) (b := T + 1 + 1) (t := t) ⟨by linarith, by linarith⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ (x, v)
      have h2 : ‖(φ 0 t (x, v)).2 - v‖ ≤ ‖φ 0 t (x, v) - (x - t • v, v)‖ := by
        have := norm_snd_le (φ 0 t (x, v) - (x - t • v, v))
        simpa using this
      rw [norm_sub_rev]
      refine h2.trans (h.trans ?_)
      rw [hD]
      have : |t| ≤ T + 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      exact mul_le_mul_of_nonneg_left this (mul_nonneg (abs_nonneg _) (by linarith))
    have hle : ∀ v : Pos, referenceDensity ϕ Cg W fin φ N t (x, v) ≤
        |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n))) := by
      intro v
      have hpe := shortAvg_angleBr_rpow_le hn0 v (φ 0 t (x, v)).2 (hdisp v)
      have hW := hCW (φ 0 t (x, v))
      have hWn : transportedWeight W φ t (x, v) ≤
          |CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)) := by
        unfold transportedWeight
        refine hW.trans ?_
        have : Real.sqrt (1 + ‖(φ 0 t (x, v)).2‖ ^ 2) ^ (-n) =
            angleBr (φ 0 t (x, v)).2 ^ (-n) := rfl
        rw [this]
        calc CW * angleBr (φ 0 t (x, v)).2 ^ (-n) ≤ |CW| * angleBr (φ 0 t (x, v)).2 ^ (-n) :=
              mul_le_mul_of_nonneg_right (le_abs_self _)
                (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
          _ ≤ _ := mul_le_mul_of_nonneg_left hpe (abs_nonneg _)
      exact (hgW t ht (x, v)).trans (mul_le_mul_of_nonneg_left hWn (abs_nonneg _))
    calc ∫⁻ v : Pos, ENNReal.ofReal (referenceDensity ϕ Cg W fin φ N t (x, v))
        ≤ ∫⁻ v : Pos, ENNReal.ofReal
            (|Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hle v)
      _ = ENNReal.ofReal (∫ v : Pos,
            |Cr| * (|CW| * (Real.sqrt (2 + 2 * D ^ 2) ^ n * angleBr v ^ (-n)))) := by
          rw [ofReal_integral_eq_lintegral_ofReal ((hint.const_mul _).const_mul _ |>.const_mul _)
            (Filter.Eventually.of_forall fun v => by
              have : 0 ≤ angleBr v ^ (-n) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
              positivity)]
      _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  · intro s hs t ht z z'
    have hfl := (hB.flow_bounds s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩)
    have hd : Differentiable ℝ (φ s t) := hfl.1.differentiable (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ s t) (s := Set.univ)
      (x := z') (y := z) (fun x _ => hd x) (fun x _ => (hfl.2 x).1) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    refine h.trans ?_
    rw [norm_sub_rev z z']
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

/-- The mass of a closed ball of `Pos`. -/
theorem shortAvgVp_vol_closedBall (x : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : Pos) 1) := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin]

/-- `d/ds x_s(z) = v_s(z)` (the characteristic equation `ẋ = v`, rev3 L1640). -/
theorem shortAvgVp_shortAvgRefPos_hasDerivAt {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) (a : ℝ) (z : Phase) (r : ℝ) :
    HasDerivAt (fun r => shortAvgRefPos φ a r z) (shortAvgRefVel φ a r z) r := by
  have h := (hφ.deriv a z (a + r)).comp_const_add a r
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := φ (a + r) a z)).comp_hasDerivAt r h
  exact h2

/-- Relative velocity bound: if the flow is `Lip`-Lipschitz and `phaseDist z z' ≤ D`, the relative
reference velocity at an elapsed time `r ∈ [0, L]` is at most `Lip D`. -/
theorem shortAvgVp_relvel_le {φ : ℝ → ℝ → Phase → Phase} {T Lip D : ℝ} {t₀ L : ℝ} (ht₀ : 0 ≤ t₀)
    (hL : t₀ + L ≤ T)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖)
    {z z' : Phase} (hz : phaseDist z z' ≤ D) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) L)
    (hLip0 : 0 ≤ Lip) : ‖shortAvgRefVel φ t₀ r z' - shortAvgRefVel φ t₀ r z‖ ≤ Lip * D := by
  have hLr := hLip (t₀ + r) ⟨by linarith [hr.1], by linarith [hr.2, hr.1]⟩ t₀
    ⟨by linarith, by linarith [hr.2, hr.1]⟩ z' z
  have hv : ‖shortAvgRefVel φ t₀ r z' - shortAvgRefVel φ t₀ r z‖ ≤ ‖φ (t₀ + r) t₀ z' - φ (t₀ + r) t₀ z‖ := by
    have := norm_snd_le (φ (t₀ + r) t₀ z' - φ (t₀ + r) t₀ z)
    simpa [shortAvgRefVel] using this
  have hn : ‖z' - z‖ ≤ D := by
    rw [norm_sub_rev]
    refine le_trans ?_ hz
    rw [Prod.norm_def, phaseDist, Prod.fst_sub, Prod.snd_sub]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hv.trans (hLr.trans (mul_le_mul_of_nonneg_left hn hLip0))

/-- Relative displacement over a time step: if the flow is `Lip`-Lipschitz and
`phaseDist z z' ≤ D`, the relative position `x_s(z') - x_s(z)` moves by at most `Lip D |s₂ - s₁|`
between elapsed times `s₁, s₂ ∈ [0, L]` (relative speeds `O(W)`, rev3 L1642-1655). -/
theorem shortAvgVp_relpos_le {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {T Lip D : ℝ} {t₀ L : ℝ} (ht₀ : 0 ≤ t₀) (hL : t₀ + L ≤ T)
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖)
    {z z' : Phase} (hz : phaseDist z z' ≤ D) {s₁ s₂ : ℝ} (h1 : s₁ ∈ Set.Icc (0 : ℝ) L)
    (h2 : s₂ ∈ Set.Icc (0 : ℝ) L) (hLip0 : 0 ≤ Lip) :
    ‖(shortAvgRefPos φ t₀ s₂ z' - shortAvgRefPos φ t₀ s₂ z) - (shortAvgRefPos φ t₀ s₁ z' - shortAvgRefPos φ t₀ s₁ z)‖ ≤
      Lip * D * ‖s₂ - s₁‖ := by
  have hd : ∀ r ∈ Set.Icc (0 : ℝ) L, HasDerivWithinAt
      (fun r => shortAvgRefPos φ t₀ r z' - shortAvgRefPos φ t₀ r z) (shortAvgRefVel φ t₀ r z' - shortAvgRefVel φ t₀ r z)
      (Set.Icc (0 : ℝ) L) r := fun r _ =>
    ((shortAvgVp_shortAvgRefPos_hasDerivAt hφ t₀ z' r).sub (shortAvgVp_shortAvgRefPos_hasDerivAt hφ t₀ z r)).hasDerivWithinAt
  have hb : ∀ r ∈ Set.Icc (0 : ℝ) L, ‖shortAvgRefVel φ t₀ r z' - shortAvgRefVel φ t₀ r z‖ ≤ Lip * D :=
    fun r hr => shortAvgVp_relvel_le ht₀ hL hLip hz hr hLip0
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _) h1 h2


theorem shortAvgVp_spatial_ball {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    {g : ℝ → Phase → ℝ} {ι : Phase → ℝ} (hg : ∀ t z, g t z = ι (φ 0 t z)) {b s R : ℝ}
    (hR : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (g (b+s) (x,v)) ≤ ENNReal.ofReal R)
    (y : Pos) {r : ℝ} (hr : 0 ≤ r) :
    vlasovMeasure g b {z' | ‖shortAvgRefPos φ b s z' - y‖ ≤ r} ≤
      ENNReal.ofReal (r ^ 3) * volume (ball (0 : Pos) 1) * ENNReal.ofReal R := by
  let ψ := φ (b + s) b
  have hmp : MeasurePreserving ψ volume volume := hφ.measurePreserving_of_classical hω hf (b + s) b
  have hemb : MeasurableEmbedding ψ := hφ.measurableEmbedding hω hf (b + s) b
  let B : Set Phase := closedBall y r ×ˢ Set.univ
  have hBm : MeasurableSet B := measurableSet_closedBall.prod MeasurableSet.univ
  have hset : {z' | ‖shortAvgRefPos φ b s z' - y‖ ≤ r} = ψ ⁻¹' B := by
    ext z
    simp [shortAvgRefPos, B, ψ, mem_closedBall, dist_eq_norm]
  unfold vlasovMeasure
  rw [hset, withDensity_apply _ (hemb.measurable hBm)]
  have hcomp (z : Phase) : φ b (b + s) (ψ z) = z := by
    dsimp [ψ]
    rw [IsVlasovCharacteristic.comp hω hf hφ, hφ.self]
  have h1 : ∫⁻ z in ψ ⁻¹' B, ENNReal.ofReal (g b z) =
      ∫⁻ w in B, ENNReal.ofReal (g (b + s) w) := by
    have := hmp.setLIntegral_comp_preimage_emb hemb
      (fun w => ENNReal.ofReal (g b (φ b (b + s) w))) B
    simp only [hcomp] at this
    rw [this]
    refine setLIntegral_congr_fun hBm fun w _ => ?_
    rw [hg b, hg (b + s) w, IsVlasovCharacteristic.comp hω hf hφ]
  rw [h1]
  dsimp [B]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  refine (lintegral_prod_le _).trans ?_
  calc ∫⁻ x in closedBall y r, ∫⁻ v : Pos, ENNReal.ofReal (g (b + s) (x, v)) ≤
      ∫⁻ x in closedBall y r, ENNReal.ofReal R := lintegral_mono hR
    _ = _ := by rw [setLIntegral_const, shortAvgVp_vol_closedBall y hr, mul_comm]

theorem shortAvgVp_block_mass {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {Cr Cd : ℝ} (hr : 0 < Cr) (hd : 0 < Cd) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
      {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}, PairSolObs ω T β c C₀ fin f φ N Kε ob →
      ∀ {b J : ℝ}, 0 ≤ b → 0 ≤ J → b + J ≤ T + 1 → J ≤ 2 * lScale N ^ (-(13 : ℝ)) →
      ∀ z : Phase,
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b
          {z' | (z, z') ∈ shortAvgTubeRel (shortAvgRefPos φ b) J
            (Cd * lScale N ^ (11 / 10 : ℝ)) (Cr * lScale N ^ (-(20 : ℝ)))} ≤
        ENNReal.ofReal (C * lScale N ^ (-(519 / 10 : ℝ))) := by
  obtain ⟨G, R, Lip, _, hR₀, hLip₀, haux⟩ := shortAvgVp_consts hP
  let cball : ℝ := 8 * (volume (ball (0 : Pos) 1)).toReal * R
  let cv : ℝ := (1 + Lip) * Cd
  have hcball : 0 ≤ cball := by dsimp [cball]; positivity
  have hcv : 0 < cv := by dsimp [cv]; positivity
  refine ⟨cball * (Cr ^ 3 + 2 * cv * Cr ^ 2), by positivity, ?_⟩
  intro f φ N Kε ob hS b J hb hJ hJT hJscale z
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  have hL : 1 ≤ lScale N := Real.one_le_rpow
    (by exact_mod_cast (show 1 ≤ N from (le_trans (by decide : 1 ≤ 2) hS.two_le))) (by norm_num)
  have hLpos : 0 < lScale N := zero_lt_one.trans_le hL
  let d := Cd * lScale N ^ (11 / 10 : ℝ)
  let r := Cr * lScale N ^ (-(20 : ℝ))
  let v := cv * lScale N ^ (11 / 10 : ℝ)
  have hrp : 0 < r := by dsimp [r]; positivity
  have hvp : 0 < v := by dsimp [v]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  obtain ⟨_, hR, hLip⟩ := haux f φ N Kε ob hS
  have hrel z z' (hzz' : phaseDist z z' ≤ d) s (hs : s ∈ Set.Icc (0 : ℝ) J)
      t (ht : t ∈ Set.Icc (0 : ℝ) J) :
      ‖(shortAvgRefPos φ b s z - shortAvgRefPos φ b s z') -
        (shortAvgRefPos φ b t z - shortAvgRefPos φ b t z')‖ ≤ v * |s - t| := by
    have hh := shortAvgVp_relpos_le hS.char hb hJT hLip hzz' ht hs hLip₀
    rw [← neg_sub (shortAvgRefPos φ b s z) (shortAvgRefPos φ b s z'),
      ← neg_sub (shortAvgRefPos φ b t z) (shortAvgRefPos φ b t z'), neg_sub_neg, norm_sub_rev,
      Real.norm_eq_abs] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    dsimp [v, cv, d]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hd0
  have hvball : ENNReal.ofReal (volume (ball (0 : Pos) 1)).toReal =
      volume (ball (0 : Pos) 1) := ENNReal.ofReal_toReal measure_ball_lt_top.ne
  have hball s (hs : s ∈ Set.Icc (0 : ℝ) J) (x : Pos) :
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) b
        {z' | ‖shortAvgRefPos φ b s z' - x‖ ≤ 2 * r} ≤ ENNReal.ofReal (cball * r ^ 3) := by
    refine (shortAvgVp_spatial_ball hω hS.sol hS.char
      (ι := initialReference ϕ Cg W fin N) (fun _ _ => rfl)
      (hR _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) x (by positivity)).trans_eq ?_
    rw [← hvball, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [cball]
    ring
  exact (shortAvgTubeRel_mass _ _ hJ hrp hvp hcball hrel hball z).trans
    (ENNReal.ofReal_le_ofReal (shortAvg_tube_scale hL hJscale hr.le hcv.le hcball))

end CoulombCutoff
