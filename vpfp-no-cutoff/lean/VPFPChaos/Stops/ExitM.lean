module

public import VPFPChaos.Stops.StarIntegral
public import VPFPChaos.Stops.ExitMass
public import VPFPChaos.Stops.Mesh
public import VPFPChaos.Stops.Potential
public import VPFPChaos.Stops.Initial
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Matching exit (`exit_M`)

The exit by a *matching* event `BadM` (three distinct labels `i, j, j'` with `r_ij, r_ij' ≤ R`).
At a mesh point the exit event gives `r_ij, r_ij' ≤ 2R` (`exitM_mesh`), and for each triple the
expectation is bounded by the dual bound with `k = 3` (`dual_free_bound`), the potential bound
`potential_on_Aset`, and the star integral `freeW_star_integral` with `l = 2` and the cut-off
`φ = 1_{r ≤ 2R}`. The star integral gives `∫ 1_{r_01 ≤ 2R} 1_{r_02 ≤ 2R} freeW ≲ R^6`, so each
triple term is `≲ N^{9/512} R^{6·255/256}`. Summing over `N³` triples and `K + 1 ≲ √L N^{13/20}`
mesh points gives `≲ √L N^{-139/640}`, and `√L ≲ N^{11/640}` gives `N^{-1/5}`. The time-zero term
is `ν(BadM) ≤ C N³ R⁶ = C N^{-9/10}` (`initial_matching`). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- The cut-off `1_{r ≤ 2R}` on the real line. -/
noncomputable def phi2 (R r : ℝ) : ℝ≥0∞ := if r ≤ 2 * R then 1 else 0

theorem measurable_phi2 (R : ℝ) : Measurable (phi2 R) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

/-- The triple indicator `1{r_01 ≤ 2R, r_02 ≤ 2R}` on a triple of phase points. -/
noncomputable def triInd (G : Geometry) (R : ℝ) (w : Fin 3 → Phase) : ℝ≥0∞ :=
  if rd G (w 0).1 (w 1).1 ≤ 2 * R ∧ rd G (w 0).1 (w 2).1 ≤ 2 * R then 1 else 0

/-- The triple indicator is the star product with `φ = phi2 R`. -/
theorem triInd_eq_prod (G : Geometry) (R : ℝ) (w : Fin 3 → Phase) :
    triInd G R w = ∏ s : Fin 2, phi2 R (rd G (w 0).1 (w s.succ).1) := by
  unfold triInd phi2
  simp only [Fin.prod_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  split_ifs <;> simp_all

theorem measurable_triInd (G : Geometry) (R : ℝ) : Measurable (triInd G R) := by
  have h : triInd G R = fun w => ∏ s : Fin 2, phi2 R (rd G (w 0).1 (w s.succ).1) :=
    funext (triInd_eq_prod G R)
  rw [h]
  exact Finset.measurable_prod _ fun s _ => (measurable_phi2 R).comp (measurable_rdW G 0 s.succ)

theorem triInd_translate (G : Geometry) (R : ℝ) (a : Pos) (w : Fin 3 → Phase) :
    triInd G R (translate a w) = triInd G R w := by
  unfold triInd
  simp only [translate, rd_add_common]

theorem triInd_rpow (G : Geometry) (R : ℝ) (w : Fin 3 → Phase) :
    triInd G R w ^ (256 / 255 : ℝ) = triInd G R w := by
  unfold triInd
  split_ifs
  · exact ENNReal.one_rpow _
  · exact ENNReal.zero_rpow_of_pos (by norm_num)

/-- The star integral of the triple indicator (`freeW_star_integral` with `l = 2`). -/
theorem triInd_star (G : Geometry) (l0 : ℝ) (hl0 : 0 < l0) (R : ℝ) :
    ∫⁻ w : Fin 3 → Phase, triInd G R w * ENNReal.ofReal (freeW G l0 (by norm_num) w) ≤
      ((∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u) *
        ((latticeC * ∫⁻ z : Pos, phi2 R ‖z‖) * ∫⁻ u : Pos, qv l0 u) ^ 2 := by
  have h := freeW_star_integral G l0 hl0 2 (measurable_phi2 R)
  have hfun : ∀ w : Fin 3 → Phase, triInd G R w * ENNReal.ofReal (freeW G l0 (by norm_num) w) =
      (∏ s : Fin 2, phi2 R (rd G (w 0).1 (w s.succ).1)) * ENNReal.ofReal (freeW G l0 (Nat.succ_pos 2) w) :=
    fun w => by rw [triInd_eq_prod]
  rw [lintegral_congr hfun]
  exact h

/-- The volume of the cut-off set `{‖z‖ ≤ 2R}`. -/
theorem lintegral_phi2 (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ z : Pos, phi2 R ‖z‖ = ENNReal.ofReal ((2 * R) ^ 3) * volume (Metric.closedBall (0 : Pos) 1) := by
  have h1 : (fun z : Pos => phi2 R ‖z‖) = (Metric.closedBall (0 : Pos) (2 * R)).indicator 1 := by
    funext z
    unfold phi2
    by_cases hz : ‖z‖ ≤ 2 * R
    · simp [Set.indicator, hz, Metric.mem_closedBall, dist_zero_right]
    · simp [Set.indicator, hz, Metric.mem_closedBall, dist_zero_right]
  rw [h1, lintegral_indicator_one measurableSet_closedBall,
    Measure.addHaar_closedBall' _ _ (by linarith)]
  simp [finrank_euclideanSpace_fin]

/-- The potential factor of the triple dual bound: `exp(l0 B/256) ≤ exp(9 l0 C_g/256) N^{9/512}`
for `B = max(9(cL + C_g/N), 0)` (`2 c l0 ≤ 1` from `ExitData`). -/
theorem exp_triple_bound (D : ExitData I) (Cg : ℝ) (hCg : 0 ≤ Cg) :
    Real.exp (D.l0 * max (9 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 / 256) ≤
      Real.exp (9 * D.l0 * Cg / 256) * (D.N : ℝ) ^ (9 / 512 : ℝ) := by
  have hNpos : 0 < D.N := Nat.pos_of_ne_zero (NeZero.ne D.N)
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast hNpos
  have hN0 : (0 : ℝ) < D.N := by linarith
  have hL : 0 ≤ Lg D.N := Real.log_nonneg hN1
  have hl0 := D.hl0
  have hc : D.l0 * I.c ≤ 1 / 2 := by
    have e : 2 * I.c * D.l0 = 2 * (D.l0 * I.c) := by ring
    linarith [D.h2c]
  have hcg : Cg / D.N ≤ Cg := div_le_self hCg hN1
  have key : D.l0 * max (9 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 ≤
      9 * D.l0 * Cg + 9 * Lg D.N / 2 := by
    split_ifs with hε
    · have hm : max (9 * ((0 : ℝ) + Cg / D.N)) 0 ≤ 9 * Cg :=
        max_le (by linarith) (by linarith)
      have := mul_le_mul_of_nonneg_left hm hl0.le
      nlinarith
    · have hm : max (9 * (I.c * Lg D.N + Cg / D.N)) 0 ≤ max (9 * (I.c * Lg D.N)) 0 + 9 * Cg := by
        refine max_le ?_ (by linarith [le_max_right (9 * (I.c * Lg D.N)) 0])
        linarith [le_max_left (9 * (I.c * Lg D.N)) 0]
      have hm2 : D.l0 * max (9 * (I.c * Lg D.N)) 0 ≤ 9 * Lg D.N / 2 := by
        rcases le_total (9 * (I.c * Lg D.N)) 0 with h | h
        · rw [max_eq_right h]
          nlinarith
        · rw [max_eq_left h]
          nlinarith [mul_nonneg (sub_nonneg.2 hc) hL]
      have := mul_le_mul_of_nonneg_left hm hl0.le
      nlinarith
  have hexp : D.l0 * max (9 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 / 256 ≤
      9 * D.l0 * Cg / 256 + 9 / 512 * Real.log D.N := by
    have h1 := div_le_div_of_nonneg_right key (by norm_num : (0 : ℝ) ≤ 256)
    have h2 : (9 * D.l0 * Cg + 9 * Lg D.N / 2) / 256 = 9 * D.l0 * Cg / 256 + 9 / 512 * Real.log D.N := by
      unfold Lg; ring
    linarith
  calc Real.exp (D.l0 * max (9 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 / 256)
      ≤ Real.exp (9 * D.l0 * Cg / 256 + 9 / 512 * Real.log D.N) := Real.exp_le_exp.2 hexp
    _ = Real.exp (9 * D.l0 * Cg / 256) * (D.N : ℝ) ^ (9 / 512 : ℝ) := by
      rw [Real.exp_add, Real.rpow_def_of_pos hN0]
      congr 2
      ring

/-- The real power of the mesh radius: `(64 R^6)^{255/256} = 64^{255/256} N^{-(13/20)·6·255/256}`. -/
theorem real_R_pow (N : ℕ) (hN : 0 < N) :
    (64 * Rr N ^ 6) ^ (255 / 256 : ℝ) =
      (64 : ℝ) ^ (255 / 256 : ℝ) * (N : ℝ) ^ (-(13 / 20 : ℝ) * (6 * (255 / 256))) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hR : Rr N = (N : ℝ) ^ (-(13 / 20 : ℝ)) := rfl
  rw [Real.mul_rpow (by norm_num) (by positivity), hR, ← Real.rpow_natCast, ← Real.rpow_mul hN0,
    ← Real.rpow_mul hN0]
  congr 1
  push_cast
  ring_nf

/-- **Triple term.** For three distinct labels and `t ≤ T`, the expectation of the triple indicator
`1{r_ij ≤ 2R, r_ij' ≤ 2R}` (with `R = Rr N`) is at most `K N^{9/512 - (13/20)·6·255/256}`, with a
constant `K` independent of `N`, `t` and the labels. -/
theorem triple_term (C0 l0 Cg : ℝ) (hl0 : 0 < l0) (hCg : 0 ≤ Cg)
    (hpot : ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (A : ℝ) (k : ℕ) (z : Fin k → Phase),
      z ∈ Aset I.ε I.geom N A k →
        -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
          (k : ℝ) ^ 2 * ((if I.ε = 1 then 0 else I.c * Lg N) + Cg / N)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (D : ExitData I), D.l0 = l0 → D.C0 = C0 → ∀ (i j j' : Fin D.N), 2 ≤ D.N →
      j ≠ i → j' ≠ i → j ≠ j' → ∀ {t : ℝ≥0}, t ≤ D.T →
      D.E t (fun z => if rd I.geom (z i).1 (z j).1 ≤ 2 * Rr D.N ∧
          rd I.geom (z i).1 (z j').1 ≤ 2 * Rr D.N then 1 else 0) ≤
        ENNReal.ofReal (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) := by
  set A : ℝ≥0∞ := (∫⁻ x : Pos, omegaWt x) * ∫⁻ u : Pos, qv l0 u with hA
  set V1 : ℝ≥0∞ := volume (Metric.closedBall (0 : Pos) 1) with hV1
  set Wc : ℝ≥0∞ := A * ((latticeC * V1) * ∫⁻ u : Pos, qv l0 u) ^ 2 with hWc
  have hLC : latticeC ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top lattice_exp_tsum_lt_top.ne
  have hQ : (∫⁻ u : Pos, qv l0 u) ≠ ⊤ := (qv_lintegral_lt_top hl0).ne
  have hWc_ne : Wc ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top omegaWt_lintegral_lt_top.ne hQ) ?_
    refine ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hLC measure_closedBall_lt_top.ne) hQ)
  refine ⟨(|C0| ^ 3) ^ (1 / 256 : ℝ) * Real.exp (9 * l0 * Cg / 256) *
      (Wc ^ (255 / 256 : ℝ)).toReal * (64 : ℝ) ^ (255 / 256 : ℝ), ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.exp_pos _).le) ENNReal.toReal_nonneg) (Real.rpow_nonneg (by norm_num) _)
  intro D hl hC0 i j j' hN hji hj'i hjj' t ht
  haveI : NeZero D.N := ⟨by omega⟩
  have hNpos : 0 < D.N := by omega
  have hN0 : (0 : ℝ) < D.N := by exact_mod_cast hNpos
  have hC0one : (1 : ℝ) ≤ C0 := by rw [← hC0]; exact D.hC0
  have hRpos : 0 < Rr D.N := by
    unfold Rr
    exact Real.rpow_pos_of_pos hN0 _
  set ι : Fin 3 → Fin D.N := ![i, j, j'] with hι_def
  have hι : Function.Injective ι := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [ι]
  have hfun : (fun z : Config D.N => if rd I.geom (z i).1 (z j).1 ≤ 2 * Rr D.N ∧
      rd I.geom (z i).1 (z j').1 ≤ 2 * Rr D.N then (1 : ℝ≥0∞) else 0) =
      fun z => triInd I.geom (Rr D.N) (fun l => z (ι l)) := by
    funext z
    unfold triInd
    rfl
  rw [hfun, E_indicator_Aset D (by norm_num : 0 < 3) ι hι ht (measurable_triInd I.geom (Rr D.N))
    (fun a z => triInd_translate I.geom (Rr D.N) a z)]
  set B : ℝ := max (9 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hBz : ∀ z ∈ Aset I.ε I.geom D.N D.A 3,
      -(2 / (D.N : ℝ)) * ∑ a, ∑ b, (if a < b then I.g ((z a).1 - (z b).1) else 0) ≤ B := by
    intro z hz
    have h := hpot D.N (by omega) D.A 3 z hz
    have h9 : ((3 : ℕ) : ℝ) ^ 2 = 9 := by norm_num
    rw [h9] at h
    exact h.trans (le_max_left _ _)
  have hmI : Measurable ((Aset I.ε I.geom D.N D.A 3).indicator (triInd I.geom (Rr D.N))) :=
    (measurable_triInd I.geom (Rr D.N)).indicator (measurableSet_Aset _ _ _ _ _)
  have hinvI : ∀ a z, (Aset I.ε I.geom D.N D.A 3).indicator (triInd I.geom (Rr D.N)) (translate a z) =
      (Aset I.ε I.geom D.N D.A 3).indicator (triInd I.geom (Rr D.N)) z :=
    fun a z => indicator_Aset_translate I.ε I.geom D.N D.A 3 (fun a z => triInd_translate I.geom (Rr D.N) a z) a z
  have hS0 : ∀ z, z ∉ Aset I.ε I.geom D.N D.A 3 →
      (Aset I.ε I.geom D.N D.A 3).indicator (triInd I.geom (Rr D.N)) z = 0 :=
    fun z hz => Set.indicator_of_notMem hz _
  have hd := dual_free_bound D (by norm_num : 0 < 3) ι hι ht hmI hinvI
    (Aset I.ε I.geom D.N D.A 3) subset_rfl B hB0 hBz hS0
  refine hd.trans ?_
  -- pointwise domination of the dual integrand by the triple integrand
  have hpw : ∀ z, (Aset I.ε I.geom D.N D.A 3).indicator (triInd I.geom (Rr D.N)) z ^ (256 / 255 : ℝ) *
      ENNReal.ofReal (freeW I.geom D.l0 (by norm_num) z) ≤
      triInd I.geom (Rr D.N) z * ENNReal.ofReal (freeW I.geom D.l0 (by norm_num) z) := by
    intro z
    by_cases hz : z ∈ Aset I.ε I.geom D.N D.A 3
    · rw [Set.indicator_of_mem hz, triInd_rpow]
    · rw [Set.indicator_of_notMem hz, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul]
      exact zero_le
  have hint1 := lintegral_mono (μ := (volume : Measure (Fin 3 → Phase))) hpw
  have hint2 := triInd_star I.geom D.l0 D.hl0 (Rr D.N)
  rw [lintegral_phi2 (Rr D.N) hRpos.le] at hint2
  have hx : ENNReal.ofReal ((2 * Rr D.N) ^ 3) ^ 2 = ENNReal.ofReal (64 * Rr D.N ^ 6) := by
    rw [← ENNReal.ofReal_pow (pow_nonneg (by linarith) 3)]
    congr 1
    ring
  have hP : (∫⁻ z : Fin 3 → Phase, triInd I.geom (Rr D.N) z *
      ENNReal.ofReal (freeW I.geom D.l0 (by norm_num) z)) ≤ Wc * ENNReal.ofReal (64 * Rr D.N ^ 6) := by
    refine hint2.trans (le_of_eq ?_)
    rw [hWc, hA, hV1, ← hx, hl]
    ring
  have hS : (∫⁻ z : Fin 3 → Phase, (Aset I.ε I.geom D.N D.A 3).indicator (triInd I.geom (Rr D.N)) z ^
      (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 (by norm_num) z)) ^ (255 / 256 : ℝ) ≤
      Wc ^ (255 / 256 : ℝ) * ENNReal.ofReal ((64 : ℝ) ^ (255 / 256 : ℝ) *
        (D.N : ℝ) ^ (-(13 / 20 : ℝ) * (6 * (255 / 256)))) := by
    refine (ENNReal.rpow_le_rpow (hint1.trans hP) (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 255 / 256),
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg hRpos.le 6)) (by norm_num),
      real_R_pow D.N hNpos]
  have hE : ENNReal.ofReal (Real.exp (D.l0 * max (9 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 / 256))
      ≤ ENNReal.ofReal (Real.exp (9 * l0 * Cg / 256)) * ENNReal.ofReal ((D.N : ℝ) ^ (9 / 512 : ℝ)) := by
    have hE' := exp_triple_bound D Cg hCg
    rw [show 9 * D.l0 * Cg / 256 = 9 * l0 * Cg / 256 by rw [hl]] at hE'
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hE'
  have hcab : |C0| ^ 3 = C0 ^ 3 := by rw [abs_of_nonneg (by linarith)]
  have hC0pow : ENNReal.ofReal (D.C0 ^ 3) ^ (1 / 256 : ℝ) = ENNReal.ofReal ((|C0| ^ 3) ^ (1 / 256 : ℝ)) := by
    rw [hC0, hcab, ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by linarith) 3) (by norm_num)]
  have hWtoR : Wc ^ (255 / 256 : ℝ) = ENNReal.ofReal ((Wc ^ (255 / 256 : ℝ)).toReal) :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hWc_ne)).symm
  rw [hC0pow, hWtoR]
  calc ENNReal.ofReal ((|C0| ^ 3) ^ (1 / 256 : ℝ)) * ENNReal.ofReal (Real.exp (D.l0 * max (9 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 / 256)) *
        (∫⁻ z : Fin 3 → Phase, (Aset I.ε I.geom D.N D.A 3).indicator (triInd I.geom (Rr D.N)) z ^
          (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 (by norm_num) z)) ^ (255 / 256 : ℝ)
      ≤ ENNReal.ofReal ((|C0| ^ 3) ^ (1 / 256 : ℝ)) *
          (ENNReal.ofReal (Real.exp (9 * l0 * Cg / 256)) * ENNReal.ofReal ((D.N : ℝ) ^ (9 / 512 : ℝ))) *
          (ENNReal.ofReal ((Wc ^ (255 / 256 : ℝ)).toReal) *
            ENNReal.ofReal ((64 : ℝ) ^ (255 / 256 : ℝ) * (D.N : ℝ) ^ (-(13 / 20 : ℝ) * (6 * (255 / 256))))) := by
        rw [← hWtoR]
        gcongr
    _ = ENNReal.ofReal ((|C0| ^ 3) ^ (1 / 256 : ℝ) * Real.exp (9 * l0 * Cg / 256) *
          (Wc ^ (255 / 256 : ℝ)).toReal * (64 : ℝ) ^ (255 / 256 : ℝ) *
          (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) := by
        have hN9 : (0 : ℝ) ≤ (D.N : ℝ) ^ (9 / 512 : ℝ) := Real.rpow_nonneg hN0.le _
        have hNE : (0 : ℝ) ≤ (D.N : ℝ) ^ (-(13 / 20 : ℝ) * (6 * (255 / 256))) := Real.rpow_nonneg hN0.le _
        rw [Real.rpow_add hN0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring_nf
  simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg, le_refl]

/-- `√(log N) ≤ 6 N^{11/640}`. -/
theorem sqrtL_le (N : ℕ) (hN : 2 ≤ N) : Real.sqrt (Lg N) ≤ 6 * (N : ℝ) ^ (11 / 640 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 11 / 320) hN0.le (by norm_num)
  have hpow : (0 : ℝ) ≤ (N : ℝ) ^ (11 / 320 : ℝ) := Real.rpow_nonneg hN0.le _
  have hq : (N : ℝ) ^ (11 / 320 : ℝ) / (11 / 320) ≤ 36 * (N : ℝ) ^ (11 / 320 : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hsq : ((6 : ℝ) * (N : ℝ) ^ (11 / 640 : ℝ)) ^ 2 = 36 * (N : ℝ) ^ (11 / 320 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (11 / 640 : ℝ)) 2, ← Real.rpow_mul hN0.le]
    norm_num
  have hLle : Lg N ≤ ((6 : ℝ) * (N : ℝ) ^ (11 / 640 : ℝ)) ^ 2 := by
    rw [hsq]
    exact hlog.trans hq
  calc Real.sqrt (Lg N) ≤ Real.sqrt (((6 : ℝ) * (N : ℝ) ^ (11 / 640 : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt hLle
    _ = 6 * (N : ℝ) ^ (11 / 640 : ℝ) := Real.sqrt_sq (by positivity)

/-- The exponent identity `11/640 + 13/20 + 3 + (9/512 - (13/20)·6·255/256) = -1/5`. -/
theorem exponent_identity (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ (11 / 640 : ℝ) * (N : ℝ) ^ (13 / 20 : ℝ) * (N : ℝ) ^ (3 : ℕ) *
      (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ) = (N : ℝ) ^ (-(1 / 5) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_natCast, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
  congr 1
  norm_num

/-- **Counting and arithmetic of the matching exit.** With `K+1 ≤ (10TM+1)√L N^{13/20}` (mesh
count) and `√L ≤ 6N^{11/640}`, the mesh sum is at most `(10T_0M+1)·6·K·N^{-1/5}`. -/
theorem exitM_count (N : ℕ) (hN : 3 ≤ N) (T T0 M K : ℝ) (hT : 0 ≤ T) (hTT0 : T ≤ T0) (hM : 1 ≤ M)
    (hK : 0 ≤ K) (KN : ℕ) (hKN : (KN : ℝ) ≤ T / (Rr N / (10 * M * Real.sqrt (Lg N)))) :
    ((KN : ℝ) + 1) * (N : ℝ) ^ (3 : ℕ) * (K * (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) ≤
      (10 * T0 * M + 1) * 6 * K * (N : ℝ) ^ (-(1 / 5) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL1 : 1 ≤ Lg N := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    exact (Real.le_log_iff_exp_le hN0).2 ((le_of_lt Real.exp_one_lt_three).trans h3)
  set s := Real.sqrt (Lg N) with hs
  have hs1 : 1 ≤ s := by
    rw [hs, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hL1
  have hs6 : s ≤ 6 * (N : ℝ) ^ (11 / 640 : ℝ) := sqrtL_le N (by omega)
  set P : ℝ := (N : ℝ) ^ (13 / 20 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by norm_num)
  have hRinv : 1 / Rr N = P := by
    unfold Rr
    rw [hP, one_div, ← Real.rpow_neg hN0.le]
    norm_num
  have hTd : T / (Rr N / (10 * M * s)) = 10 * T * M * s * P := by
    have hR0 : Rr N ≠ 0 := by unfold Rr; exact (Real.rpow_pos_of_pos hN0 _).ne'
    have hM0 : M ≠ 0 := by intro h; linarith
    have hs0 : s ≠ 0 := by intro h; linarith
    rw [← hRinv]
    field_simp
  have hKle : (KN : ℝ) ≤ 10 * T * M * s * P := hTd ▸ hKN
  have hsP : 1 ≤ s * P := by nlinarith
  have hcount : (KN : ℝ) + 1 ≤ (10 * T0 * M + 1) * (s * P) := by
    have hT0 : 0 ≤ T0 := hT.trans hTT0
    have h1 : 10 * T * M ≤ 10 * T0 * M := by nlinarith
    nlinarith
  have hexp := exponent_identity N (by omega)
  have hmain : ((KN : ℝ) + 1) * (N : ℝ) ^ (3 : ℕ) * (K * (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ))
      ≤ (10 * T0 * M + 1) * (s * P) * (N : ℝ) ^ (3 : ℕ) * (K * (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK (Real.rpow_nonneg hN0.le _))
    exact mul_le_mul_of_nonneg_right hcount (by positivity)
  have hfin : (10 * T0 * M + 1) * (s * P) * (N : ℝ) ^ (3 : ℕ) * (K * (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ))
      ≤ (10 * T0 * M + 1) * 6 * K * (N : ℝ) ^ (-(1 / 5) : ℝ) := by
    have key : (N : ℝ) ^ (11 / 640 : ℝ) * P * (N : ℝ) ^ (3 : ℕ) *
        (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ) = (N : ℝ) ^ (-(1 / 5) : ℝ) := exponent_identity N (by omega)
    have hT1 : 0 ≤ 10 * T0 * M + 1 := by nlinarith [hT.trans hTT0]
    have hsP' : s * P ≤ 6 * ((N : ℝ) ^ (11 / 640 : ℝ) * P) := by
      have := mul_le_mul_of_nonneg_right hs6 (by linarith : (0 : ℝ) ≤ P)
      linarith
    have hNE : (0 : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) * (K * (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) :=
      mul_nonneg (by positivity) (mul_nonneg hK (Real.rpow_nonneg hN0.le _))
    calc (10 * T0 * M + 1) * (s * P) * (N : ℝ) ^ (3 : ℕ) * (K * (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ))
        ≤ (10 * T0 * M + 1) * (6 * ((N : ℝ) ^ (11 / 640 : ℝ) * P)) * (N : ℝ) ^ (3 : ℕ) *
          (K * (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hK (Real.rpow_nonneg hN0.le _))
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hsP' hT1
      _ = (10 * T0 * M + 1) * 6 * K * ((N : ℝ) ^ (11 / 640 : ℝ) * P * (N : ℝ) ^ (3 : ℕ) *
          (N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) := by ring
      _ = (10 * T0 * M + 1) * 6 * K * (N : ℝ) ^ (-(1 / 5) : ℝ) := by rw [key]
  exact hmain.trans hfin

/-- The triple event of the mesh: distinct labels `j.1, j.2.1, j.2.2` with two distances `≤ 2R`. -/
def FM (G : Geometry) (R : ℝ) (N : ℕ) (j : Fin N × Fin N × Fin N) (z : Config N) : Prop :=
  j.2.1 ≠ j.1 ∧ j.2.2 ≠ j.1 ∧ j.2.1 ≠ j.2.2 ∧
    rd G (z j.1).1 (z j.2.1).1 ≤ 2 * R ∧ rd G (z j.1).1 (z j.2.2).1 ≤ 2 * R

theorem measurableSet_FM (G : Geometry) (R : ℝ) (N : ℕ) (j : Fin N × Fin N × Fin N) :
    MeasurableSet {z : Config N | FM G R N j z} := by
  have hc : ∀ p : Prop, MeasurableSet {_z : Config N | p} := fun p => MeasurableSet.const p
  have hle1 : MeasurableSet {z : Config N | rd G (z j.1).1 (z j.2.1).1 ≤ 2 * R} :=
    measurableSet_le (measurable_rdW G j.1 j.2.1) measurable_const
  have hle2 : MeasurableSet {z : Config N | rd G (z j.1).1 (z j.2.2).1 ≤ 2 * R} :=
    measurableSet_le (measurable_rdW G j.1 j.2.2) measurable_const
  unfold FM
  simp only [Set.setOf_and]
  exact (hc _).inter ((hc _).inter ((hc _).inter (hle1.inter hle2)))

/-- `N^3 · Rr N^6 ≤ N^{-1/5}` (the time-zero matching term). -/
theorem rr_pow_le (N : ℕ) (hN : 1 ≤ N) : (N : ℝ) ^ (3 : ℕ) * Rr N ^ 6 ≤ (N : ℝ) ^ (-(1 / 5) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h6 : Rr N ^ 6 = (N : ℝ) ^ (-(13 / 20 : ℝ) * 6) := by
    unfold Rr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  rw [h6, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hN0]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-- **Matching exit (`exit_M`).** -/
theorem exit_M (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) : ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → N0 ≤ D.N →
      D.exitMass (fun _ z => BadM I.geom D.N z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) := by
  by_cases hl0 : 0 < l0
  swap
  · exact fun M _ T0 => ⟨0, 0, fun D _ _ _ hl _ _ _ _ => absurd (hl ▸ D.hl0) hl0⟩
  obtain ⟨Cm, N0m, hinit⟩ := initial_matching (I := I) α Mα Λ hα
  obtain ⟨Cg, hCg, hpot⟩ := potential_on_Aset (I := I)
  obtain ⟨K, hK0, hterm⟩ := triple_term (I := I) C0 l0 Cg hl0 hCg hpot
  intro M hM T0
  refine ⟨max Cm 0 + (10 * (T0 : ℝ) * M + 1) * 6 * K, max N0m 3,
    fun D hα' hMα' hΛ' hl hC0' hD hT hN => ?_⟩
  have hNm : N0m ≤ D.N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ D.N := (le_max_right _ _).trans hN
  haveI : NeZero D.N := ⟨by omega⟩
  have hN0 : (0 : ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast (show 1 ≤ D.N by omega)
  have hMpos : 0 < D.M := by rw [hD]; linarith
  have hT0 : (D.T : ℝ) ≤ T0 := NNReal.coe_le_coe.2 hT
  have hLge : 1 ≤ Lg D.N := by
    have h3 : (3 : ℝ) ≤ D.N := by exact_mod_cast hN3
    exact (Real.le_log_iff_exp_le hN0).2 ((le_of_lt Real.exp_one_lt_three).trans h3)
  have hsL : 0 < Real.sqrt (Lg D.N) := Real.sqrt_pos.2 (by linarith)
  have hRpos : 0 < Rr D.N := by
    unfold Rr
    exact Real.rpow_pos_of_pos hN0 _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    exact div_pos hRpos (mul_pos (mul_pos (by norm_num) hMpos) hsL)
  have hFm : ∀ j : Fin D.N × Fin D.N × Fin D.N, MeasurableSet {z : Config D.N | FM I.geom (Rr D.N) D.N j z} :=
    fun j => measurableSet_FM I.geom (Rr D.N) D.N j
  have hEx0 : MeasurableSet {u : UH D.N | BadM I.geom D.N u.1} :=
    measurable_fst (measurableSet_BadM I.geom D.N)
  have hmesh : ∀ᵐ p ∂D.P, p ∉ (∅ : Set (Samp (UH D.N) D.N)) → 0 < D.z1 p → D.z1 p ≤ (D.T : ℝ≥0∞) →
      BadM I.geom D.N (D.Zr (D.z1 p).toNNReal p) →
      ∃ m : ℕ, m ≤ ⌊(D.T : ℝ) / δ⌋₊ ∧ ((((m : ℝ) * δ).toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p ∧
        ∃ j : Fin D.N × Fin D.N × Fin D.N, FM I.geom (Rr D.N) D.N j (D.Zr ((m : ℝ) * δ).toNNReal p) := by
    filter_upwards [exitM_mesh D] with p hp _ hpos hle hbad
    obtain ⟨m, hm, hlt, i, j, j', hji, hj'i, hjj', h1, h2⟩ := hp hpos hle hbad
    rw [← hδ] at hm hlt h1 h2
    exact ⟨m, Nat.le_floor hm, hlt, (i, j, j'), hji, hj'i, hjj', h1, h2⟩
  have hE := exitMass_mesh D (fun _ z => BadM I.geom D.N z) hEx0 (FM I.geom (Rr D.N) D.N) hFm
    (∅ : Set (Samp (UH D.N) D.N)) MeasurableSet.empty δ ⌊(D.T : ℝ) / δ⌋₊ hmesh
  rw [measure_empty, add_zero] at hE
  -- the triple terms
  have hterm_le : ∀ m ∈ Finset.range (⌊(D.T : ℝ) / δ⌋₊ + 1), ∀ j : Fin D.N × Fin D.N × Fin D.N,
      D.E ((m : ℝ) * δ).toNNReal (fun z => if FM I.geom (Rr D.N) D.N j z then 1 else 0) ≤
        ENNReal.ofReal (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) := by
    intro m hm j
    have hmK : (m : ℝ) ≤ (D.T : ℝ) / δ :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans (Nat.floor_le (by positivity))
    have ht : ((m : ℝ) * δ).toNNReal ≤ D.T := by
      rw [Real.toNNReal_le_iff_le_coe]
      have := mul_le_mul_of_nonneg_right hmK hδpos.le
      rw [div_mul_cancel₀ _ hδpos.ne'] at this
      exact this
    by_cases hd : j.2.1 ≠ j.1 ∧ j.2.2 ≠ j.1 ∧ j.2.1 ≠ j.2.2
    · have hfun : (fun z : Config D.N => if FM I.geom (Rr D.N) D.N j z then (1 : ℝ≥0∞) else 0) =
          fun z => if rd I.geom (z j.1).1 (z j.2.1).1 ≤ 2 * Rr D.N ∧
            rd I.geom (z j.1).1 (z j.2.2).1 ≤ 2 * Rr D.N then 1 else 0 := by
        funext z
        simp only [FM, hd.1, hd.2.1, hd.2.2, ne_eq, not_false_eq_true, true_and]
      rw [hfun]
      exact hterm D hl hC0' j.1 j.2.1 j.2.2 (by omega) hd.1 hd.2.1 hd.2.2 ht
    · have hfun : (fun z : Config D.N => if FM I.geom (Rr D.N) D.N j z then (1 : ℝ≥0∞) else 0) =
          fun _ => 0 := by
        funext z
        rw [if_neg (fun h => hd ⟨h.1, h.2.1, h.2.2.1⟩)]
      rw [hfun]
      have h0 : D.E ((m : ℝ) * δ).toNNReal (fun _ => (0 : ℝ≥0∞)) = 0 := by
        simp [ExitData.E]
      rw [h0]
      exact zero_le
  have hT0nn : (0 : ℝ) ≤ (T0 : ℝ) := T0.2
  have hsum_le : ∑ m ∈ Finset.range (⌊(D.T : ℝ) / δ⌋₊ + 1), ∑ j : Fin D.N × Fin D.N × Fin D.N,
      D.E ((m : ℝ) * δ).toNNReal (fun z => if FM I.geom (Rr D.N) D.N j z then 1 else 0) ≤
      ∑ m ∈ Finset.range (⌊(D.T : ℝ) / δ⌋₊ + 1), ∑ j : Fin D.N × Fin D.N × Fin D.N,
        ENNReal.ofReal (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) :=
    Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun j _ => hterm_le m hm j
  have hconst : ∑ m ∈ Finset.range (⌊(D.T : ℝ) / δ⌋₊ + 1), ∑ j : Fin D.N × Fin D.N × Fin D.N,
      ENNReal.ofReal (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) =
      ENNReal.ofReal (((⌊(D.T : ℝ) / δ⌋₊ : ℝ) + 1) * (D.N : ℝ) ^ (3 : ℕ) *
        (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ))) := by
    simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    have key : ((⌊(D.T : ℝ) / δ⌋₊ : ℝ) + 1) * (D.N : ℝ) ^ (3 : ℕ) *
        (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) =
        ((⌊(D.T : ℝ) / δ⌋₊ + 1 : ℕ) : ℝ) * ((D.N * (D.N * D.N) : ℕ) : ℝ) *
        (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ)) := by
      push_cast
      ring
    rw [key, ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    ring
  have hcount := exitM_count D.N hN3 (D.T : ℝ) (T0 : ℝ) D.M K (NNReal.coe_nonneg _) hT0 (by rw [hD]; exact hM)
    hK0 ⌊(D.T : ℝ) / δ⌋₊ (by
      rw [← hδ]
      exact Nat.floor_le (div_nonneg (NNReal.coe_nonneg _) hδpos.le))
  rw [hD] at hcount
  have hnu : D.ν {u | BadM I.geom D.N u.1} ≤ ENNReal.ofReal (max Cm 0 * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) := by
    refine (hinit D hα' hMα' hΛ' hNm).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnn : 0 ≤ (D.N : ℝ) ^ (3 : ℕ) * Rr D.N ^ 6 := by positivity
    calc Cm * (D.N : ℝ) ^ 3 * Rr D.N ^ 6 = Cm * ((D.N : ℝ) ^ (3 : ℕ) * Rr D.N ^ 6) := by ring
      _ ≤ max Cm 0 * ((D.N : ℝ) ^ (3 : ℕ) * Rr D.N ^ 6) := mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
      _ ≤ max Cm 0 * (D.N : ℝ) ^ (-(1 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_left (rr_pow_le D.N (by omega)) (le_max_right _ _)
  have h1 : 0 ≤ 10 * (T0 : ℝ) * M + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hT0nn) (by linarith : (0 : ℝ) ≤ M)
    linarith
  have hKterm : 0 ≤ (10 * (T0 : ℝ) * M + 1) * 6 * K * (D.N : ℝ) ^ (-(1 / 5 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg h1 (by norm_num)) hK0) (Real.rpow_nonneg hN0.le _)
  have hA : 0 ≤ max Cm 0 * (D.N : ℝ) ^ (-(1 / 5 : ℝ)) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hN0.le _)
  calc D.exitMass (fun _ z => BadM I.geom D.N z)
      ≤ D.ν {u | BadM I.geom D.N u.1} + ∑ m ∈ Finset.range (⌊(D.T : ℝ) / δ⌋₊ + 1), ∑ j : Fin D.N × Fin D.N × Fin D.N,
          D.E ((m : ℝ) * δ).toNNReal (fun z => if FM I.geom (Rr D.N) D.N j z then 1 else 0) := hE
    _ ≤ ENNReal.ofReal (max Cm 0 * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) +
          ENNReal.ofReal (((⌊(D.T : ℝ) / δ⌋₊ : ℝ) + 1) * (D.N : ℝ) ^ (3 : ℕ) *
            (K * (D.N : ℝ) ^ (9 / 512 + -(13 / 20) * (6 * (255 / 256)) : ℝ))) :=
          add_le_add hnu (hsum_le.trans hconst.le)
    _ ≤ ENNReal.ofReal (max Cm 0 * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) +
          ENNReal.ofReal ((10 * (T0 : ℝ) * M + 1) * 6 * K * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hcount)
    _ = ENNReal.ofReal (max Cm 0 * (D.N : ℝ) ^ (-(1 / 5 : ℝ)) +
          (10 * (T0 : ℝ) * M + 1) * 6 * K * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) :=
          (ENNReal.ofReal_add hA hKterm).symm
    _ ≤ ENNReal.ofReal ((max Cm 0 + (10 * (T0 : ℝ) * M + 1) * 6 * K) * (D.N : ℝ) ^ (-(1 / 5 : ℝ))) :=
          ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end VPFPChaos.Stops

end
