module

public import VPFPChaos.Endgame.DefsForce
public import VPFPChaos.Endgame.Arith
public import VPFPChaos.Stops.Defs
import VPFPChaos.Stops.Potential
import VPFPChaos.Hierarchy.FluxKernel

/-! Deterministic integrals of the cutoff kernel against the dual hierarchy weight. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Hierarchy VPFPChaos.Stops
open scoped ENNReal NNReal

/-- The shell crossed by a pair of relative speed `‖v₀-v₁‖`. -/
noncomputable def shellH (I : Interaction) (b : ℝ) (z : Fin 2 → Phase) : ℝ≥0∞ :=
  ENNReal.ofReal ‖(z 0).2 - (z 1).2‖ *
    (if b ≤ rd I.geom (z 0).1 (z 1).1 ∧ rd I.geom (z 0).1 (z 1).1 ≤ 2 * b then 1 else 0)

private noncomputable def decayW (x : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖x‖ / 255))

private theorem decayW_fin : (∫⁻ x, decayW x) ≠ ⊤ := exp_integrable_lt_top.ne

private theorem tile_decay_le (F : Pos → ℝ≥0∞) (hF : Measurable F)
    (hper : ∀ n : latticeSub, ∀ y, F (y + n) = F y) :
    (∫⁻ y, F y * decayW y) ≤
      (ENNReal.ofReal (Real.exp (2 / 255)) *
        ∑' n : latticeSub, decayW n) * ∫⁻ y in Geometry.cell .torus, F y := by
  rw [tile_lintegral (fun y => F y * decayW y)]
  calc
    _ ≤ ∑' n : latticeSub, (ENNReal.ofReal (Real.exp (2 / 255)) * decayW n) *
          ∫⁻ y in Geometry.cell .torus, F y := by
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← lintegral_const_mul _ hF]
      apply setLIntegral_mono' measurableSet_cell_torus
      intro y hy
      rw [hper]
      have hn : ‖(n : Pos)‖ ≤ ‖y + n‖ + ‖y‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (y + (n : Pos)) y
      have hd : decayW (y + n) ≤ ENNReal.ofReal (Real.exp (2 / 255)) * decayW n := by
        unfold decayW
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [cell_norm_le y hy]))
      exact (mul_le_mul_of_nonneg_left hd zero_le).trans_eq (mul_comm _ _)
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

/-- A radial test of the periodic distance costs only the Euclidean radial integral
on one cell. A nearest translate contributes one term of the nonnegative sum. -/
private theorem radial_cell_le (h : ℝ → ℝ≥0∞) (hh : Measurable h) (x : Pos) :
    (∫⁻ y in Geometry.cell .torus, h (rd .torus x y)) ≤ ∫⁻ y : Pos, h ‖y‖ := by
  have hpt (y : Pos) : h (rd .torus x y) ≤ ∑' n : latticeSub, h ‖x - y - n‖ := by
    obtain ⟨n, hn, hdist⟩ := (isClosed_periods Geometry.torus).exists_infDist_eq_dist
      ⟨0, Geometry.zero_mem_periods _⟩ (x - y)
    have e : rd .torus x y = ‖x - y - n‖ := by simpa [rd, dist_eq_norm] using hdist
    rw [e]
    exact ENNReal.le_tsum (f := fun n : latticeSub => h ‖x - y - n‖) (⟨n, hn⟩ : latticeSub)
  calc
    _ ≤ ∫⁻ y in Geometry.cell .torus, ∑' n : latticeSub, h ‖x - y - n‖ :=
      lintegral_mono hpt
    _ = ∑' n : latticeSub, ∫⁻ y in Geometry.cell .torus, h ‖x - y - n‖ := by
      apply lintegral_tsum
      intro n
      exact (hh.comp (measurable_norm.comp
        ((measurable_const.sub measurable_id).sub_const (n : Pos)))).aemeasurable
    _ = ∫⁻ y : Pos, h ‖x - y‖ := by
      rw [tile_lintegral (fun y => h ‖x-y‖)]
      congr 1
      ext n
      congr 1
      ext y
      rw [sub_sub]
    _ = _ := (Measure.measurePreserving_sub_left volume x).lintegral_comp (hh.comp measurable_norm)

private noncomputable def tileConst : ℝ≥0∞ :=
  max 1 (ENNReal.ofReal (Real.exp (2 / 255)) * ∑' n : latticeSub, decayW n)

private theorem tileConst_fin : tileConst ≠ ⊤ :=
  (max_lt (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top lattice_exp_tsum_lt_top)).ne

private theorem radial_weighted_le (G : Geometry) (h : ℝ → ℝ≥0∞) (hh : Measurable h) (x : Pos) :
    (∫⁻ y, h (rd G x y) * Wt G y) ≤ tileConst * (∫⁻ y : Pos, h ‖y‖) := by
  cases G
  · have he (y : Pos) : rd .whole x y = ‖x-y‖ := dper_whole _
    simp_rw [he, Wt_whole, mul_one]
    have heq := (Measure.measurePreserving_sub_left (volume : Measure Pos) x).lintegral_comp
      (hh.comp measurable_norm)
    change (∫⁻ y : Pos, h ‖x - y‖) = ∫⁻ y : Pos, h ‖y‖ at heq
    rw [heq]
    exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
  · simp_rw [Wt_torus]
    have hmap : Measurable (fun y : Pos => (x,y)) := measurable_const.prodMk measurable_id
    have hf : Measurable (fun y : Pos => h (rd .torus x y)) :=
      hh.comp (f := fun y : Pos => rd .torus x y)
        ((rd_continuous .torus).measurable.comp (f := fun y : Pos => (x,y)) hmap)
    refine (tile_decay_le _ hf (fun n y => ?_)).trans ?_
    · rw [rd_add_lattice x y n.2]
    exact mul_le_mul' (le_max_right _ _) (radial_cell_le h hh x)

private noncomputable def radialProfile (inside : Bool) (q s r : ℝ) : ℝ≥0∞ :=
  if (if inside then r < s else s ≤ r) then ENNReal.ofReal (r ^ (-q)) else 0

private theorem measurable_radialProfile (inside : Bool) (q s : ℝ) :
    Measurable (radialProfile inside q s) := by
  cases inside <;> unfold radialProfile
  · exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)) measurable_const

private theorem radial_scale (inside : Bool) (q : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫⁻ y : Pos, radialProfile inside q s ‖y‖) =
      ENNReal.ofReal (s ^ (3-q)) * ∫⁻ y : Pos, radialProfile inside q 1 ‖y‖ := by
  let F (y : Pos) := radialProfile inside q 1 ‖y‖
  have hFm : Measurable F := (measurable_radialProfile inside q 1).comp measurable_norm
  have hcomp (y : Pos) : radialProfile inside q s ‖y‖ =
      ENNReal.ofReal (s ^ (-q)) * F (s⁻¹ • y) := by
    have hs' : 0 < s⁻¹ := inv_pos.mpr hs
    have hn : ‖s⁻¹ • y‖ = ‖y‖ / s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs', div_eq_mul_inv, mul_comm]
    have hr (h : s ≤ ‖y‖ ∨ ‖y‖ < s) :
        ENNReal.ofReal (‖y‖ ^ (-q)) =
          ENNReal.ofReal (s ^ (-q)) * ENNReal.ofReal ((‖y‖ / s) ^ (-q)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.mul_rpow hs.le (by positivity),
        mul_div_cancel₀ (norm_nonneg y |> fun _ => (‖y‖ : ℝ)) hs.ne']
    cases inside
    · have e : (1 : ℝ) ≤ ‖y‖ / s ↔ s ≤ ‖y‖ := by rw [le_div_iff₀ hs, one_mul]
      simp only [F, radialProfile, Bool.false_eq_true, if_false, hn, e]
      split_ifs with h
      · exact hr (Or.inl h)
      · rw [mul_zero]
    · have e : ‖y‖ / s < (1 : ℝ) ↔ ‖y‖ < s := by rw [div_lt_iff₀ hs, one_mul]
      simp only [F, radialProfile, if_true, hn, e]
      split_ifs with h
      · exact hr (Or.inr h)
      · rw [mul_zero]
  simp_rw [hcomp]
  have hsmul : Measurable (fun y : Pos => s⁻¹ • y) := by fun_prop
  have hf : Measurable (fun y : Pos => F (s⁻¹ • y)) := hFm.comp hsmul
  rw [lintegral_const_mul _ hf, ← lintegral_map hFm hsmul,
    Measure.map_addHaar_smul _ (inv_ne_zero hs.ne'), finrank_pos_eq,
    lintegral_smul_measure]
  simp only [Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_pow, inv_inv, smul_eq_mul]
  rw [abs_of_nonneg (pow_nonneg hs.le 3), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _), ← Real.rpow_natCast, ← Real.rpow_add hs]
  congr 2
  push_cast
  ring


private theorem radial_inside_fin {q : ℝ} (hq : q < 3) :
    (∫⁻ y : Pos, radialProfile true q 1 ‖y‖) ≠ ⊤ := by
  have hint : IntegrableOn (fun y : Pos => ‖y‖ ^ (-q)) (Metric.ball 0 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := q)
      (by rw [finrank_pos_eq]; norm_num)
    · simpa [finrank_pos_eq] using hq
    · exact Filter.Eventually.of_forall fun z => by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have hind := hint.integrable_indicator measurableSet_ball
  have h (y : Pos) : radialProfile true q 1 ‖y‖ =
      ENNReal.ofReal ((Metric.ball (0 : Pos) 1).indicator (fun y => ‖y‖ ^ (-q)) y) := by
    by_cases h : ‖y‖ < 1
    · have hm : y ∈ Metric.ball (0 : Pos) 1 := by simpa [Metric.mem_ball] using h
      simp [radialProfile, h, indicator_of_mem hm]
    · have hm : y ∉ Metric.ball (0 : Pos) 1 := by simpa [Metric.mem_ball] using h
      simp [radialProfile, h, indicator_of_notMem hm]
  simp_rw [h]
  exact hind.lintegral_lt_top.ne

private theorem radial_outside_fin {q : ℝ} (hq : 3 < q) :
    (∫⁻ y : Pos, radialProfile false q 1 ‖y‖) ≠ ⊤ := by
  have hi : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-q)) volume :=
    integrable_one_add_norm (by simpa [finrank_pos_eq] using hq)
  have hpt (y : Pos) : radialProfile false q 1 ‖y‖ ≤
      ENNReal.ofReal (2 ^ q) * ENNReal.ofReal ((1 + ‖y‖) ^ (-q)) := by
    unfold radialProfile
    simp only [Bool.false_eq_true, if_false]
    split_ifs with hy
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      apply ENNReal.ofReal_le_ofReal
      have hc := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + ‖y‖) / 2)
        (by linarith : (1 + ‖y‖) / 2 ≤ ‖y‖) (by linarith : -q ≤ 0)
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
        div_inv_eq_mul, mul_comm] at hc
      exact hc
    · exact zero_le
  refine ((lintegral_mono hpt).trans_lt ?_).ne
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi.lintegral_lt_top

private theorem lam_lower (l0 κ T t : ℝ) (hl0 : 0 ≤ l0) (hκ : 0 ≤ κ)
    (hT : κ * T ≤ Real.log 2) (ht : t ≤ T) : l0 / 2 ≤ lam l0 κ t := by
  unfold lam
  have h : Real.exp (-(Real.log 2)) ≤ Real.exp (-κ * t) :=
    Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left ht hκ])
  rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))] at h
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h hl0

private noncomputable def velocityW (l0 : ℝ) (v : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(l0 / 1020) * ‖v‖ ^ 2))

private theorem velocityW_fin (l0 : ℝ) (hl0 : 0 < l0) :
    (∫⁻ v, velocityW l0 v) ≠ ⊤ :=
  (gauss_lintegral_lt_top _ (by positivity)).ne

private theorem velocityW_measurable (l0 : ℝ) : Measurable (velocityW l0) := by
  unfold velocityW; fun_prop

private theorem exp_rpow (a b : ℝ) : Real.exp a ^ b = Real.exp (a * b) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

private theorem ofReal_prod_nonneg {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self _ _))]
    exact congrArg _ (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem wk_dual_majorant (I : Interaction) {k : ℕ} (hk : 0 < k) {N : ℕ}
    (l0 κ t P : ℝ) (hl0 : 0 < l0) (hu : lam l0 κ t ≤ l0)
    (hl : l0 / 2 ≤ lam l0 κ t) (hP : 0 ≤ P) {z : Fin k → Phase}
    (hpot : -(2 / (N : ℝ)) * ∑ i, ∑ j,
      (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ P) :
    ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ)) ≤
      ENNReal.ofReal (Real.exp (l0 * P / 255)) * decayW (z ⟨0,hk⟩).1 *
        (∏ i ∈ Finset.univ.erase (⟨0,hk⟩ : Fin k), Wt I.geom (z i).1) *
        (∏ i, velocityW l0 (z i).2) ^ (2 : ℕ) := by
  have hw : 0 < omegaFac I.geom hk z := omegaFac_pos _ _ _
  have hl' : 0 ≤ lam l0 κ t := by linarith
  have hex : -(lam l0 κ t * Hk I N z) / 255 ≤ l0 * P / 255 +
      -(l0 / 510) * ∑ i, ‖(z i).2‖ ^ 2 := by
    unfold Hk
    have hkin : 0 ≤ ∑ i : Fin k, ‖(z i).2‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hpot hl',
      mul_le_mul_of_nonneg_right hu hP, mul_le_mul_of_nonneg_right hl hkin]
  have hex' := Real.exp_le_exp.2 hex
  rw [Real.exp_add] at hex'
  have hv :
      ENNReal.ofReal (Real.exp (-(l0 / 510) * ∑ i : Fin k, ‖(z i).2‖ ^ 2)) =
        (∏ i, velocityW l0 (z i).2) ^ (2 : ℕ) := by
    rw [Finset.mul_sum, Real.exp_sum, ofReal_prod_nonneg (fun i _ => (Real.exp_pos _).le)]
    dsimp [velocityW]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hω :
      ENNReal.ofReal (omegaFac I.geom hk z ^ (-(1 / 255 : ℝ))) ≤
        decayW (z ⟨0,hk⟩).1 * (∏ i ∈ Finset.univ.erase (⟨0,hk⟩ : Fin k), Wt I.geom (z i).1) := by
    have hp (x : Pos) :
        ENNReal.ofReal (omegaW x ^ (-(1 / 255 : ℝ))) ≤ decayW x := by
      unfold omegaW decayW
      rw [exp_rpow]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have hs : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
        rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
        linarith
      linarith
    cases h : I.geom
    · simp only [omegaFac, h, if_pos rfl, Wt_whole, Finset.prod_const_one, mul_one]
      exact hp _
    · simp only [omegaFac, h, show Geometry.torus ≠ Geometry.whole from by decide, if_false, Wt_torus]
      have hprod : (∏ i : Fin k, omegaW (z i).1) ^ (-(1 / 255 : ℝ)) =
          ∏ i : Fin k, omegaW (z i).1 ^ (-(1 / 255 : ℝ)) := by
        simp_rw [omegaW, ← Real.exp_sum, exp_rpow, Finset.sum_mul, Real.exp_sum]
      have hnon (i : Fin k) (_ : i ∈ Finset.univ) : 0 ≤ omegaW (z i).1 ^ (-(1/255 : ℝ)) :=
        Real.rpow_nonneg (Real.exp_pos _).le _
      rw [hprod, ofReal_prod_nonneg hnon,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0,hk⟩ : Fin k))]
      apply mul_le_mul' (hp _)
      exact Finset.prod_le_prod' (fun i _ => hp _)
  rw [wk, ENNReal.ofReal_rpow_of_pos (mul_pos hw (Real.exp_pos _)),
    Real.mul_rpow hw.le (Real.exp_pos _).le, exp_rpow,
    ENNReal.ofReal_mul (Real.rpow_nonneg hw.le _)]
  have he : lam l0 κ t * Hk I N z * -(1 / 255 : ℝ) = -(lam l0 κ t * Hk I N z) / 255 := by ring
  rw [he]
  refine (mul_le_mul' hω (ENNReal.ofReal_le_ofReal hex')).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hv]
  ac_rfl


private theorem nbR_ge_one (N : ℕ) (hN : 1 ≤ N) : 1 ≤ (N : ℝ) * bR N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  unfold bR
  conv_rhs => lhs; rw [← Real.rpow_one (N : ℝ)]
  rw [← Real.rpow_add hp]
  exact Real.one_le_rpow hn (by norm_num)

private theorem pair_potential_b (I : Interaction) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x : Pos, x ∉ I.geom.periods →
      -(I.c / Metric.infDist x I.geom.periods) - C ≤ I.g x)
    (N : ℕ) (hN : 1 ≤ N) {x y : Pos} (hr : bR N ≤ rd I.geom x y) :
    -(2 / (N : ℝ)) * I.g (x-y) ≤ 2 * (I.c + C) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hnp : (0 : ℝ) < N := by linarith
  have hb : 0 < bR N := Real.rpow_pos_of_pos hnp _
  have hd := hb.trans_le hr
  have hper : x-y ∉ I.geom.periods := by
    intro h
    rw [rd, Metric.infDist_zero_of_mem h] at hd
    exact (lt_irrefl _ hd)
  have h := hg _ hper
  change -(I.c / rd I.geom x y) - C ≤ _ at h
  have hh : 1 ≤ (N : ℝ) * rd I.geom x y :=
    (nbR_ge_one N hN).trans (mul_le_mul_of_nonneg_left hr hnp.le)
  have hc := I.c_pos
  have hdiv : I.c / rd I.geom x y ≤ I.c * N := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_le_mul_of_nonneg_left hh hc.le]
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hnp]
  nlinarith [mul_le_mul_of_nonneg_left hn hC]

private theorem pair_potential_star (I : Interaction) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x : Pos, x ∉ I.geom.periods →
      -(I.c / Metric.infDist x I.geom.periods) - C ≤ I.g x ∧ (I.ε = 1 → -C ≤ I.g x))
    (N : ℕ) (hN : 2 ≤ N) {x y : Pos} (hr : rStarE N I.ε < rd I.geom x y) :
    -(2 / (N : ℝ)) * I.g (x-y) ≤ 2 * C + 2 * I.c * Lg N := by
  haveI : NeZero N := ⟨by omega⟩
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := by linarith
  have hL : 0 < Lg N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hd := (rStarE_nonneg N I.ε).trans_lt hr
  have hper : x-y ∉ I.geom.periods := by
    intro h
    rw [rd, Metric.infDist_zero_of_mem h] at hd
    exact (lt_irrefl _ hd)
  have hc := I.c_pos
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hn]
  by_cases hsign : I.ε = 1
  · have h := (hg _ hper).2 hsign
    have h1 := mul_le_mul_of_nonneg_left hn1 hC
    nlinarith [mul_nonneg (mul_nonneg hc.le hL.le) hn.le]
  · have h' : ((N : ℝ) * Lg N)⁻¹ < rd I.geom x y := by
      simpa [rStarE, hsign, rStar, Lg] using hr
    have hInv : (rd I.geom x y)⁻¹ ≤ (N : ℝ) * Lg N := by
      simpa using (inv_anti₀ (inv_pos.mpr (mul_pos hn hL)) h'.le)
    have h := (hg _ hper).1
    change -(I.c / rd I.geom x y) - C ≤ _ at h
    rw [div_eq_mul_inv] at h
    nlinarith [mul_le_mul_of_nonneg_left hInv hc.le, mul_le_mul_of_nonneg_left hn1 hC]

private theorem pair_sum_two (I : Interaction) (z : Fin 2 → Phase) :
    (∑ i, ∑ j, if i < j then I.g ((z i).1 - (z j).1) else 0) =
      I.g ((z 0).1 - (z 1).1) := by simp [Fin.sum_univ_two]

private theorem pair_sum_three (I : Interaction) (z : Fin 3 → Phase) :
    (∑ i, ∑ j, if i < j then I.g ((z i).1 - (z j).1) else 0) =
      I.g ((z 0).1 - (z 1).1) + I.g ((z 0).1 - (z 2).1) + I.g ((z 1).1 - (z 2).1) := by
  simp [Fin.sum_univ_three]

private theorem shell_velocity (l0 : ℝ) (hl0 : 0 < l0) (v w : Pos) :
    ENNReal.ofReal ‖v-w‖ ^ (256 / 255 : ℝ) * (velocityW l0 v * velocityW l0 w) ≤
      ENNReal.ofReal (1 + 2040 / l0) := by
  let S := ‖v‖^2 + ‖w‖^2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hpow : ‖v-w‖ ^ (256 / 255 : ℝ) ≤ 1 + 2 * S := by
    have hnorm : ‖v-w‖ ^ 2 ≤ 2 * S := by
      have h := norm_sub_le v w
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
      dsimp [S]
      nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
    by_cases hu : 1 ≤ ‖v-w‖
    · refine (Real.rpow_le_rpow_of_exponent_le hu (by norm_num : (256 / 255 : ℝ) ≤ 2)).trans ?_
      rw [Real.rpow_two]
      linarith
    · have hu' : ‖v-w‖ ^ (256 / 255 : ℝ) ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (le_of_not_ge hu) (by norm_num)
      linarith
  have hE : 1 + 2 * S ≤ (1 + 2040 / l0) * Real.exp ((l0 / 1020) * S) := by
    have h := Real.add_one_le_exp ((l0 / 1020) * S)
    have hh : 0 ≤ 1 + 2040 / l0 := by positivity
    have he : (2040 / l0) * (l0 / 1020) = 2 := by field_simp; norm_num
    nlinarith [mul_le_mul_of_nonneg_left h hh,
      mul_nonneg (div_nonneg hl0.le (by norm_num : (0:ℝ) ≤ 1020)) hS,
      congrArg (fun c : ℝ => c * S) he]
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  unfold velocityW
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [show -(l0 / 1020) * ‖v‖ ^ 2 + -(l0 / 1020) * ‖w‖ ^ 2 = -((l0 / 1020) * S) by dsimp [S]; ring]
  calc
    _ ≤ ((1 + 2040 / l0) * Real.exp ((l0 / 1020) * S)) * Real.exp (-((l0 / 1020) * S)) :=
      mul_le_mul_of_nonneg_right (hpow.trans hE) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]


private theorem phase_factor_integral (P : Pos → ℝ≥0∞) (hP : Measurable P) (l0 : ℝ) :
    (∫⁻ y : Phase, P y.1 * velocityW l0 y.2) =
      (∫⁻ x, P x) * ∫⁻ v, velocityW l0 v := by
  rw [Measure.volume_eq_prod]
  exact lintegral_prod_mul hP.aemeasurable (velocityW_measurable _).aemeasurable

private theorem radial_product_integral (G : Geometry) (n : ℕ) (l0 : ℝ)
    {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    (∫⁻ z : Fin (n + 1) → Phase, (decayW (z 0).1 * velocityW l0 (z 0).2) *
      ∏ j : Fin n, ((h (rd G (z 0).1 (z j.succ).1) * Wt G (z j.succ).1) *
        velocityW l0 (z j.succ).2)) ≤
      ((∫⁻ x, decayW x) * (∫⁻ v, velocityW l0 v)) *
        ((tileConst * ∫⁻ x : Pos, h ‖x‖) * (∫⁻ v, velocityW l0 v)) ^ n := by
  let F (z : Fin (n + 1) → Phase) := (decayW (z 0).1 * velocityW l0 (z 0).2) *
    ∏ j : Fin n, ((h (rd G (z 0).1 (z j.succ).1) * Wt G (z j.succ).1) *
      velocityW l0 (z j.succ).2)
  have hmP (x : Pos) : Measurable (fun y : Pos => h (rd G x y) * Wt G y) :=
    (hh.comp (f := fun y : Pos => rd G x y)
      ((rd_continuous G).measurable.comp (f := fun y : Pos => (x,y))
        (measurable_const.prodMk measurable_id))).mul (measurable_Wt G)
  have hF : Measurable F := by
    apply Measurable.mul
      ((measurable_expW.comp (measurable_fst.comp (measurable_pi_apply _))).mul
        ((velocityW_measurable l0).comp (measurable_snd.comp (measurable_pi_apply _))))
    apply Finset.measurable_prod
    intro j _
    have hm (i : Fin (n + 1)) : Measurable (fun z : Fin (n+1) → Phase => (z i).1) :=
      measurable_fst.comp (measurable_pi_apply _)
    have hd : Measurable (fun z : Fin (n+1) → Phase => rd G (z 0).1 (z j.succ).1) :=
      (rd_continuous G).measurable.comp (f := fun z : Fin (n+1) → Phase => ((z 0).1,(z j.succ).1))
        ((hm 0).prodMk (hm j.succ))
    exact ((hh.comp hd).mul ((measurable_Wt G).comp (hm _))).mul
      ((velocityW_measurable _).comp (measurable_snd.comp (measurable_pi_apply _)))
  let C := (tileConst * ∫⁻ x : Pos, h ‖x‖) * (∫⁻ v, velocityW l0 v)
  change (∫⁻ z, F z) ≤ _
  rw [volume_pi, lintegral_pi_cons_phase (volume : Measure Phase) F hF]
  calc
    _ ≤ ∫⁻ p : Phase, (decayW p.1 * velocityW l0 p.2) * C^n := by
      apply lintegral_mono
      intro p
      let K (y : Phase) := (h (rd G p.1 y.1) * Wt G y.1) * velocityW l0 y.2
      have hK : Measurable K := ((hmP p.1).comp measurable_fst).mul
        ((velocityW_measurable _).comp measurable_snd)
      change (∫⁻ z, (decayW p.1 * velocityW l0 p.2) * ∏ j : Fin n, K (z j)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure Phase))) ≤ _
      have hprod : Measurable (fun z : Fin n → Phase => ∏ j, K (z j)) :=
        Finset.measurable_prod _ fun j _ => hK.comp (measurable_pi_apply j)
      rw [lintegral_const_mul _ hprod,
        lintegral_pi_prod_const _ _ hK]
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply pow_le_pow_left'
      unfold K
      rw [phase_factor_integral _ (hmP p.1)]
      exact mul_le_mul_of_nonneg_right (radial_weighted_le G h hh p.1) zero_le
    _ = _ := by
      have hp : Measurable (fun p : Phase => decayW p.1 * velocityW l0 p.2) :=
        (measurable_expW.comp measurable_fst).mul ((velocityW_measurable l0).comp measurable_snd)
      rw [lintegral_mul_const _ hp, phase_factor_integral decayW measurable_expW]

private theorem shell_profile (b r : ℝ) (hb : 0 < b) (h : b ≤ r ∧ r ≤ 2 * b) :
    radialProfile true 0 (3 * b) r = 1 := by
  have hr : r < 3 * b := by linarith [h.2]
  simp [radialProfile, hr]

private theorem erase_zero_two {X : Type*} [CommMonoid X] (f : Fin 2 → X) :
    (∏ i ∈ Finset.univ.erase 0, f i) = f 1 := by
  have h : Finset.univ.erase 0 = ({1} : Finset (Fin 2)) := by decide
  rw [h, Finset.prod_singleton]

private theorem erase_zero_three {X : Type*} [CommMonoid X] (f : Fin 3 → X) :
    (∏ i ∈ Finset.univ.erase 0, f i) = f 1 * f 2 := by
  have h : Finset.univ.erase 0 = ({1,2} : Finset (Fin 3)) := by decide
  rw [h, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]

/-- Deterministic shell estimate. The cutoff sizes, constants and their
quantifier order are those of the blueprint; no process data enter. -/
theorem shell_integral (I : Interaction) (A l0 : ℝ) (hl0 : 0 < l0) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N →
      ∀ (κ : ℝ) (T t : ℝ≥0), 0 ≤ κ → κ * (T : ℝ) ≤ Real.log 2 → t ≤ T →
        ∫⁻ z in Aset I.ε I.geom N A 2,
          shellH I (bR N) z ^ (256 / 255 : ℝ) *
            ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z) ^ (-(1 / 255 : ℝ)) ≤
          ENNReal.ofReal (C * bR N ^ 3) := by
  obtain ⟨Cg,hCg,hg⟩ := g_lower_bound (I := I)
  let P := 2 * (I.c + Cg)
  have hP : 0 ≤ P := by dsimp [P]; linarith [I.c_pos]
  let V := ∫⁻ v, velocityW l0 v
  let W := ∫⁻ x, decayW x
  let J := ∫⁻ x : Pos, radialProfile true 0 1 ‖x‖
  let B := ENNReal.ofReal (Real.exp (l0 * P / 255)) * ENNReal.ofReal (1 + 2040 / l0) *
    ((W * V) * (tileConst * J * V)) * 27
  have hB : B ≠ ⊤ := by
    have hV := (velocityW_fin l0 hl0).lt_top
    have hW := decayW_fin.lt_top
    have hJ := (radial_inside_fin (by norm_num : (0 : ℝ) < 3)).lt_top
    have htc := tileConst_fin.lt_top
    dsimp only [B]
    finiteness
  refine ⟨B.toReal, 1, fun N hN κ T t hκ hT ht => ?_⟩
  let b := bR N
  let h := radialProfile true 0 (3 * b)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < b := Real.rpow_pos_of_pos hn _
  have hLu := lam_le_l0 l0 κ t hl0.le hκ t.coe_nonneg
  have hLl := lam_lower l0 κ T t hl0.le hκ hT (by exact_mod_cast ht)
  let E := ENNReal.ofReal (Real.exp (l0 * P / 255)) * ENNReal.ofReal (1 + 2040 / l0)
  let F (z : Fin 2 → Phase) :=
    (decayW (z 0).1 * velocityW l0 (z 0).2) *
    ((h (rd I.geom (z 0).1 (z 1).1) * Wt I.geom (z 1).1) * velocityW l0 (z 1).2)
  have hp (z : Fin 2 → Phase) :
      shellH I b z ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z) ^ (-(1 / 255 : ℝ)) ≤ E * F z := by
    by_cases hz : b ≤ rd I.geom (z 0).1 (z 1).1 ∧ rd I.geom (z 0).1 (z 1).1 ≤ 2 * b
    · have p := pair_potential_b I hCg (fun x hx => (hg x hx).1) N hN hz.1
      have hh := wk_dual_majorant I (by norm_num : 0 < 2) l0 κ t P hl0 hLu hLl hP (z := z)
        (by rwa [pair_sum_two])
      have hvel := shell_velocity l0 hl0 (z 0).2 (z 1).2
      have hF := shell_profile b _ hb hz
      simp only [shellH, if_pos hz, mul_one]
      refine (mul_le_mul_of_nonneg_left hh zero_le).trans ?_
      simp only [Fin.sum_univ_two, Fin.prod_univ_two] at ⊢
      have hzero : (⟨0, by norm_num⟩ : Fin 2) = 0 := rfl
      rw [hzero, erase_zero_two, pow_two]
      dsimp only [F, E, h] at *
      rw [hF, one_mul]
      calc
        _ = (ENNReal.ofReal ‖(z 0).2 - (z 1).2‖ ^ (256 / 255 : ℝ) *
          (velocityW l0 (z 0).2 * velocityW l0 (z 1).2)) *
          (ENNReal.ofReal (Real.exp (l0 * P / 255)) *
            ((decayW (z 0).1 * velocityW l0 (z 0).2) *
              (Wt I.geom (z 1).1 * velocityW l0 (z 1).2))) := by ac_rfl
        _ ≤ _ := (mul_le_mul_of_nonneg_right hvel zero_le).trans_eq (by ac_rfl)
    · simp [shellH, hz, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 256 / 255)]
  have hInt := radial_product_integral I.geom 1 l0 (measurable_radialProfile true 0 (3*b))
  simp only [Fin.prod_univ_one, pow_one] at hInt
  change (∫⁻ z : Fin 2 → Phase, F z) ≤ (W * V) *
    (tileConst * (∫⁻ x : Pos, h ‖x‖) * V) at hInt
  calc
    _ ≤ ∫⁻ z in Aset I.ε I.geom N A 2, E * F z := lintegral_mono hp
    _ ≤ ∫⁻ z : Fin 2 → Phase, E * F z := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      have hE : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' _ _ hE]
      refine (mul_le_mul_of_nonneg_left hInt zero_le).trans_eq ?_
      have hscale := radial_scale true 0 (show 0 < 3 * b by positivity)
      change (∫⁻ x : Pos, h ‖x‖) = ENNReal.ofReal ((3*b)^(3-(0:ℝ))) * J at hscale
      rw [hscale, sub_zero, show (3*b) ^ (3 : ℝ) = (3*b) ^ (3 : ℕ) by norm_num [Real.rpow_natCast], mul_pow,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ)^3)]
      norm_num only [Nat.reducePow, ENNReal.ofReal_ofNat]
      have hB' : B.toReal ≥ 0 := ENNReal.toReal_nonneg
      rw [ENNReal.ofReal_mul hB', ENNReal.ofReal_toReal hB]
      change _ = B * ENNReal.ofReal (b^3)
      dsimp [B, E]
      ac_rfl


private theorem kernel_cut_profile (I : Interaction) {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ x ∉ I.geom.periods, ‖I.K x‖ ≤ C * (dper I.geom x) ^ (-(2 : ℝ)))
    {a b D : ℝ} (ha : 0 < a) (hb : 0 < b) (x : Pos) (inside : Bool) :
    ENNReal.ofReal ‖KbD I b D x‖ ^ a ≤
      ENNReal.ofReal (C ^ a) * radialProfile inside (2*a) (if inside then D else b) (dper I.geom x) := by
  by_cases hx : b ≤ dper I.geom x ∧ dper I.geom x < D
  · have hpos : 0 < dper I.geom x := hb.trans_le hx.1
    have hper : x ∉ I.geom.periods := by
      intro h
      have h0 : dper I.geom x = 0 := Metric.infDist_zero_of_mem h
      linarith
    rw [KbD, if_pos hx, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le]
    have h := Real.rpow_le_rpow (norm_nonneg _) (hK x hper) ha.le
    rw [Real.mul_rpow hC (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
      show -(2 : ℝ) * a = -(2*a) by ring] at h
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    cases inside <;> simp [radialProfile, hx.1, hx.2]
  · simp [KbD, hx, ENNReal.zero_rpow_of_pos ha]

private theorem velocityW_le_one (l0 : ℝ) (hl0 : 0 ≤ l0) (v : Pos) : velocityW l0 v ≤ 1 := by
  unfold velocityW
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖v‖, mul_nonneg (div_nonneg hl0 (by norm_num : (0 : ℝ) ≤ 1020)) (sq_nonneg ‖v‖)]))

private theorem exp_extra_log (I : Interaction) (l0 P : ℝ) (h2c : 2 * I.c * l0 ≤ 1)
    (N : ℕ) (hN : 1 < N) :
    ENNReal.ofReal (Real.exp (l0 * (P + 2 * I.c * Lg N) / 255)) ≤
      ENNReal.ofReal (Real.exp (l0 * P / 255)) * ENNReal.ofReal ((N : ℝ) ^ (1 / 255 : ℝ)) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < N := by linarith
  have hlg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hn.le
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.rpow_def_of_pos hn', ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
    unfold Lg
    nlinarith [mul_nonneg (sub_nonneg.mpr h2c) hlg]))

private theorem kernel_int_pair (I : Interaction) (A l0 : ℝ) (hl0 : 0 < l0) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ (κ : ℝ) (T t : ℝ≥0), 0 ≤ κ → κ * (T : ℝ) ≤ Real.log 2 → t ≤ T →
      ∫⁻ z in Aset I.ε I.geom N A 2,
        ENNReal.ofReal (‖KbD I (bR N) (Dd N) ((z 0).1 - (z 1).1)‖ ^ 2) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z) ^ (-(1 / 255 : ℝ)) ≤
        B * ENNReal.ofReal (bR N ^ (3 - 4 * (256 / 255) : ℝ)) := by
  obtain ⟨Cg,hCg,hg⟩ := g_lower_bound (I := I)
  obtain ⟨Ck,hCk,hK⟩ := kernel_bounds I
  let P := 2 * (I.c + Cg)
  have hP : 0 ≤ P := by dsimp [P]; linarith [I.c_pos]
  let a := (2 : ℝ) * (256 / 255 : ℝ)
  have ha : 0 < a := by norm_num [a]
  let V := ∫⁻ v, velocityW l0 v
  let W := ∫⁻ x, decayW x
  let J := ∫⁻ x : Pos, radialProfile false (2*a) 1 ‖x‖
  let E := ENNReal.ofReal (Real.exp (l0 * P / 255)) * ENNReal.ofReal (Ck ^ a)
  let B := E * ((W * V) * (tileConst * J * V))
  have hB : B ≠ ⊤ := by
    have hV := (velocityW_fin l0 hl0).lt_top
    have hW := decayW_fin.lt_top
    have hJ := (radial_outside_fin (by norm_num [a] : (3 : ℝ) < 2*a)).lt_top
    have htc := tileConst_fin.lt_top
    dsimp only [B,E]
    finiteness
  refine ⟨B,hB, fun N hN κ T t hκ hT ht => ?_⟩
  let b := bR N
  let h := radialProfile false (2*a) b
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < b := Real.rpow_pos_of_pos hn _
  have hLu := lam_le_l0 l0 κ t hl0.le hκ t.coe_nonneg
  have hLl := lam_lower l0 κ T t hl0.le hκ hT (by exact_mod_cast ht)
  let F (z : Fin 2 → Phase) := (decayW (z 0).1 * velocityW l0 (z 0).2) *
    ((h (rd I.geom (z 0).1 (z 1).1) * Wt I.geom (z 1).1) * velocityW l0 (z 1).2)
  have hp (z : Fin 2 → Phase) :
      ENNReal.ofReal (‖KbD I b (Dd N) ((z 0).1 - (z 1).1)‖ ^ 2) ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z) ^ (-(1 / 255 : ℝ)) ≤ E * F z := by
    by_cases hz : b ≤ rd I.geom (z 0).1 (z 1).1 ∧ rd I.geom (z 0).1 (z 1).1 < Dd N
    · have p := pair_potential_b I hCg (fun x hx => (hg x hx).1) N hN hz.1
      have hdual := wk_dual_majorant I (by norm_num : 0 < 2) l0 κ t P hl0 hLu hLl hP (z := z)
        (by rwa [pair_sum_two])
      have hrad := kernel_cut_profile I hCk (fun x hx => (hK x hx).1) ha hb
        (D := Dd N) ((z 0).1-(z 1).1) false
      change ENNReal.ofReal ‖KbD I b (Dd N) ((z 0).1-(z 1).1)‖ ^ a ≤
        ENNReal.ofReal (Ck ^ a) * h (rd I.geom (z 0).1 (z 1).1) at hrad
      have hv1 := velocityW_le_one l0 hl0.le (z 0).2
      have hv2 := velocityW_le_one l0 hl0.le (z 1).2
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      change _ ^ a * _ ≤ _
      refine (mul_le_mul' hrad hdual).trans ?_
      simp only [Fin.prod_univ_two]
      have hzero : (⟨0, by norm_num⟩ : Fin 2) = 0 := rfl
      rw [hzero, erase_zero_two, pow_two]
      have hVle : velocityW l0 (z 0).2 * velocityW l0 (z 1).2 ≤ 1 := by
        simpa using mul_le_mul' hv1 hv2
      refine (show _ ≤ (ENNReal.ofReal (Ck^a) * h (rd I.geom (z 0).1 (z 1).1)) *
          (ENNReal.ofReal (Real.exp (l0*P/255)) * decayW (z 0).1 * Wt I.geom (z 1).1 *
            ((velocityW l0 (z 0).2 * velocityW l0 (z 1).2) * 1)) by gcongr).trans_eq ?_
      dsimp only [E,F]; rw [mul_one]; ac_rfl
    · have hz' : ¬ (b ≤ dper I.geom ((z 0).1-(z 1).1) ∧ dper I.geom ((z 0).1-(z 1).1) < Dd N) := hz
      simp [KbD, hz', ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 256 / 255)]
  have hInt := radial_product_integral I.geom 1 l0 (measurable_radialProfile false (2*a) b)
  simp only [Fin.prod_univ_one, pow_one] at hInt
  change (∫⁻ z : Fin 2 → Phase, F z) ≤ (W * V) *
    (tileConst * (∫⁻ x : Pos, h ‖x‖) * V) at hInt
  calc
    _ ≤ ∫⁻ z in Aset I.ε I.geom N A 2, E * F z := lintegral_mono hp
    _ ≤ ∫⁻ z : Fin 2 → Phase, E * F z := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      have hE : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      rw [lintegral_const_mul' _ _ hE]
      refine (mul_le_mul_of_nonneg_left hInt zero_le).trans_eq ?_
      have hscale := radial_scale false (2*a) hb
      change (∫⁻ x : Pos, h ‖x‖) = ENNReal.ofReal (b^(3-2*a)) * J at hscale
      rw [hscale, show 3 - 2*a = (3 - 4 * (256 / 255) : ℝ) by dsimp [a]; ring]
      dsimp [B]
      change _ = _ * ENNReal.ofReal (b^(3-4*(256/255):ℝ))
      ac_rfl


private theorem kernel_int_triple (I : Interaction) (A l0 : ℝ) (hl0 : 0 < l0)
    (h2c : 2 * I.c * l0 ≤ 1) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ (N : ℕ), 2 ≤ N →
      ∀ (κ : ℝ) (T t : ℝ≥0), 0 ≤ κ → κ * (T : ℝ) ≤ Real.log 2 → t ≤ T →
      ∫⁻ z in Aset I.ε I.geom N A 3,
        ENNReal.ofReal (‖KbD I (bR N) (Dd N) ((z 0).1 - (z 1).1)‖ *
          ‖KbD I (bR N) (Dd N) ((z 0).1 - (z 2).1)‖) ^ (256 / 255 : ℝ) *
          ENNReal.ofReal (wk I N (by norm_num : 0 < 3) l0 κ t z) ^ (-(1 / 255 : ℝ)) ≤
        B * (ENNReal.ofReal ((N : ℝ) ^ (1 / 255 : ℝ)) *
          ENNReal.ofReal (Dd N ^ (2 * (3 - 2 * (256 / 255)) : ℝ))) := by
  obtain ⟨Cg,hCg,hg⟩ := g_lower_bound (I := I)
  obtain ⟨Ck,hCk,hK⟩ := kernel_bounds I
  let P := 4 * (I.c + Cg) + 2 * Cg
  have hP : 0 ≤ P := by dsimp [P]; linarith [I.c_pos]
  let a := (256 / 255 : ℝ)
  have ha : 0 < a := by norm_num [a]
  let V := ∫⁻ v, velocityW l0 v
  let W := ∫⁻ x, decayW x
  let J := ∫⁻ x : Pos, radialProfile true (2*a) 1 ‖x‖
  let E := ENNReal.ofReal (Real.exp (l0 * P / 255)) * ENNReal.ofReal (Ck ^ a)^2
  let B := E * ((W * V) * (tileConst * J * V)^2)
  have hB : B ≠ ⊤ := by
    have hV := (velocityW_fin l0 hl0).lt_top
    have hW := decayW_fin.lt_top
    have hJ := (radial_inside_fin (by norm_num [a] : 2*a < (3 : ℝ))).lt_top
    have htc := tileConst_fin.lt_top
    dsimp only [B,E]
    finiteness
  refine ⟨B,hB, fun N hN κ T t hκ hT ht => ?_⟩
  let b := bR N
  let D := Dd N
  let h := radialProfile true (2*a) D
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < b := Real.rpow_pos_of_pos hn _
  have hD : 0 < D := Real.rpow_pos_of_pos hn _
  have hLg : 0 ≤ Lg N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hLu := lam_le_l0 l0 κ t hl0.le hκ t.coe_nonneg
  have hLl := lam_lower l0 κ T t hl0.le hκ hT (by exact_mod_cast ht)
  let Nr := ENNReal.ofReal ((N : ℝ) ^ (1 / 255 : ℝ))
  let F (z : Fin 3 → Phase) :=
    (decayW (z 0).1 * velocityW l0 (z 0).2) *
      (((h (rd I.geom (z 0).1 (z 1).1) * Wt I.geom (z 1).1) * velocityW l0 (z 1).2) *
        ((h (rd I.geom (z 0).1 (z 2).1) * Wt I.geom (z 2).1) * velocityW l0 (z 2).2))
  have hp (z : Fin 3 → Phase) (hz : z ∈ Aset I.ε I.geom N A 3) :
      ENNReal.ofReal (‖KbD I b D ((z 0).1 - (z 1).1)‖ *
        ‖KbD I b D ((z 0).1 - (z 2).1)‖) ^ a *
        ENNReal.ofReal (wk I N (by norm_num : 0 < 3) l0 κ t z) ^ (-(1 / 255 : ℝ)) ≤
          (E * Nr) * F z := by
    by_cases hz₁ : b ≤ rd I.geom (z 0).1 (z 1).1 ∧ rd I.geom (z 0).1 (z 1).1 < D
    · by_cases hz₂ : b ≤ rd I.geom (z 0).1 (z 2).1 ∧ rd I.geom (z 0).1 (z 2).1 < D
      · have p1 := pair_potential_b I hCg (fun x hx => (hg x hx).1) N (by omega) hz₁.1
        have p2 := pair_potential_b I hCg (fun x hx => (hg x hx).1) N (by omega) hz₂.1
        have p3 := pair_potential_star I hCg hg N hN (hz.1 1 2 (by decide))
        have hpall : -(2 / (N : ℝ)) * ∑ i, ∑ j,
            (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ P + 2 * I.c * Lg N := by
          rw [pair_sum_three, mul_add, mul_add]
          dsimp [P]
          linarith
        have hPn : 0 ≤ P + 2 * I.c * Lg N := add_nonneg hP (mul_nonneg (mul_nonneg (by norm_num) I.c_pos.le) hLg)
        have hdual := wk_dual_majorant I (by norm_num : 0 < 3) l0 κ t _ hl0 hLu hLl hPn hpall
        have hex := exp_extra_log I l0 P h2c N (by omega)
        have hrad (j : Fin 3) := kernel_cut_profile I hCk (fun x hx => (hK x hx).1) ha hb
          (D := D) ((z 0).1-(z j).1) true
        have hrad' (j : Fin 3) : ENNReal.ofReal ‖KbD I b D ((z 0).1-(z j).1)‖ ^ a ≤
            ENNReal.ofReal (Ck^a) * h (rd I.geom (z 0).1 (z j).1) := hrad j
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.mul_rpow_of_nonneg _ _ ha.le]
        refine (mul_le_mul' (mul_le_mul' (hrad' 1) (hrad' 2)) hdual).trans ?_
        have hzero : (⟨0, by norm_num⟩ : Fin 3) = 0 := rfl
        rw [hzero, erase_zero_three, Fin.prod_univ_three, pow_two]
        have hv :
            velocityW l0 (z 0).2 * velocityW l0 (z 1).2 * velocityW l0 (z 2).2 ≤ 1 := by
          simpa using mul_le_mul' (mul_le_mul' (velocityW_le_one l0 hl0.le (z 0).2)
            (velocityW_le_one l0 hl0.le (z 1).2)) (velocityW_le_one l0 hl0.le (z 2).2)
        refine (show _ ≤ (ENNReal.ofReal (Ck^a) * h (rd I.geom (z 0).1 (z 1).1) *
            (ENNReal.ofReal (Ck^a) * h (rd I.geom (z 0).1 (z 2).1))) *
            ((ENNReal.ofReal (Real.exp (l0*P/255)) * Nr) * decayW (z 0).1 *
              (Wt I.geom (z 1).1 * Wt I.geom (z 2).1) *
                ((velocityW l0 (z 0).2 * velocityW l0 (z 1).2 * velocityW l0 (z 2).2) * 1))
            by gcongr).trans_eq ?_
        dsimp only [E,F]; rw [pow_two, mul_one]; ac_rfl
      · have hz₂' : ¬ (b ≤ dper I.geom ((z 0).1-(z 2).1) ∧ dper I.geom ((z 0).1-(z 2).1) < D) := hz₂
        simp [KbD, hz₂', ENNReal.zero_rpow_of_pos ha]
    · have hz₁' : ¬ (b ≤ dper I.geom ((z 0).1-(z 1).1) ∧ dper I.geom ((z 0).1-(z 1).1) < D) := hz₁
      simp [KbD, hz₁', ENNReal.zero_rpow_of_pos ha]
  have hInt := radial_product_integral I.geom 2 l0 (measurable_radialProfile true (2*a) D)
  simp only [Fin.prod_univ_two] at hInt
  change (∫⁻ z : Fin 3 → Phase, F z) ≤ (W * V) *
    (tileConst * (∫⁻ x : Pos, h ‖x‖) * V)^2 at hInt
  calc
    _ ≤ ∫⁻ z in Aset I.ε I.geom N A 3, (E * Nr) * F z :=
      setLIntegral_mono' (measurableSet_Aset _ _ _ _ _) hp
    _ ≤ ∫⁻ z : Fin 3 → Phase, (E * Nr) * F z :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      have hE : E * Nr ≠ ⊤ := by dsimp [E,Nr]; finiteness
      rw [lintegral_const_mul' _ _ hE]
      refine (mul_le_mul_of_nonneg_left hInt zero_le).trans_eq ?_
      have hscale := radial_scale true (2*a) hD
      change (∫⁻ x : Pos, h ‖x‖) = ENNReal.ofReal (D^(3-2*a)) * J at hscale
      rw [hscale, show 3 - 2*a = (3 - 2 * (256 / 255) : ℝ) by rfl]
      have hsq : ENNReal.ofReal (D ^ (2 * (3 - 2 * (256 / 255)) : ℝ)) =
          ENNReal.ofReal (D ^ (3 - 2 * (256 / 255) : ℝ)) ^ (2 : ℕ) := by
        rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hD.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul hD.le]
        congr 2
        push_cast
        ring
      change _ = B * (Nr * ENNReal.ofReal (D ^ (2 * (3 - 2 * (256 / 255)) : ℝ)))
      rw [hsq]
      dsimp [B]
      simp only [pow_two]
      ac_rfl

/-- Deterministic diagonal and off-diagonal estimates for the inner Coulomb kernel. -/
theorem inner_integrals (I : Interaction) (A l0 : ℝ) (hl0 : 0 < l0) (h2c : 2 * I.c * l0 ≤ 1) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N →
      ∀ (κ : ℝ) (T t : ℝ≥0), 0 ≤ κ → κ * (T : ℝ) ≤ Real.log 2 → t ≤ T →
        (∫⁻ z in Aset I.ε I.geom N A 2,
          ENNReal.ofReal (‖KbD I (bR N) (Dd N) ((z 0).1 - (z 1).1)‖ ^ 2) ^ (256 / 255 : ℝ) *
            ENNReal.ofReal (wk I N (by norm_num : 0 < 2) l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)
          ≤ ENNReal.ofReal (C * bR N ^ (d0 - 4)) ∧
        (∫⁻ z in Aset I.ε I.geom N A 3,
          ENNReal.ofReal (‖KbD I (bR N) (Dd N) ((z 0).1 - (z 1).1)‖ *
            ‖KbD I (bR N) (Dd N) ((z 0).1 - (z 2).1)‖) ^ (256 / 255 : ℝ) *
            ENNReal.ofReal (wk I N (by norm_num : 0 < 3) l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)
          ≤ ENNReal.ofReal (C * (N : ℝ) ^ (1 / 256 : ℝ) * Dd N ^ (2 * (d0 - 2))) := by
  obtain ⟨B₂,hB₂,hpair⟩ := kernel_int_pair I A l0 hl0
  obtain ⟨B₃,hB₃,htriple⟩ := kernel_int_triple I A l0 hl0 h2c
  let p := (255 / 256 : ℝ)
  have hp : 0 ≤ p := by norm_num [p]
  have hc₂ : B₂ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp hB₂
  have hc₃ : B₃ ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp hB₃
  let C := max (B₂ ^ p).toReal (B₃ ^ p).toReal
  refine ⟨C,2,fun N hN κ T t hκ hT ht => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb : 0 < bR N := Real.rpow_pos_of_pos hn _
  have hD : 0 < Dd N := Real.rpow_pos_of_pos hn _
  constructor
  · refine (ENNReal.rpow_le_rpow (hpair N (by omega) κ T t hκ hT ht) hp).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hb.le _) hp, ← Real.rpow_mul hb.le,
      show (3-4*(256/255):ℝ)*p = d0-4 by norm_num [p,d0],
      ← ENNReal.ofReal_toReal hc₂, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hb.le _))
  · refine (ENNReal.rpow_le_rpow (htriple N hN κ T t hκ hT ht) hp).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hp,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hn.le _) hp,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hD.le _) hp,
      ← Real.rpow_mul hn.le, ← Real.rpow_mul hD.le,
      show (1/255:ℝ)*p = 1/256 by norm_num [p],
      show (2*(3-2*(256/255)):ℝ)*p = 2*(d0-2) by norm_num [p,d0],
      ← ENNReal.ofReal_toReal hc₃, ← mul_assoc, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hn.le _)) (Real.rpow_nonneg hD.le _))

end VPFPChaos
