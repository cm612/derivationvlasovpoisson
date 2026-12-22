module

public import CoulombCutoff.Long.S4Pair.ADiffTl
public import CoulombCutoff.Long.S4Pair.CommonLabelAux

/-!
# Coflow estimates for the long-paper path bound

Quantitative control of the shifted acceleration defect uses the implicit velocity equation
on the entire soft cutoff, including its transition region. Compare against the Vlasov transport
of the shifted base state; time translation of the integrals controlling the velocity shift and
smooth majorant yields bounded endpoint terms, and fixed-time spatial Lipschitz bounds suffice for
the remaining differences. These estimates do not require a bound on the absolute velocities.

This module supplies the quantitative acceleration estimate and an independent bound on the
omitted-pair remainder in terms of its inputs. It does not assert the complete polynomial bound
of B.4.15, which also requires polynomial estimates for these inputs and the full correction.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- Uniform deterministic bound for the (B_i) row, without occupancy assumptions. -/
theorem adiff_Bi_bound (e : PairEnv) {Cb : ℝ} (hCb : 0 ≤ Cb) {N : ℕ}
    (hN : 1 ≤ N) (hε : 0 < cutoffScale e.β N) (hm : 0 ≤ mLong e.β e.κ N)
    (t : ℝ) (Z : Config N) (i : Fin N) :
    e.Bi Cb N t Z i ≤ Cb * mLong e.β e.κ N / cutoffScale e.β N ^ 2 := by
  let m := mLong e.β e.κ N
  let ε := cutoffScale e.β N
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hPair (j : Fin N) : e.Bik Cb N t (Z i) (Z j) ≤ Cb / N * ((ε ^ 2)⁻¹ * m) := by
    change Cb / N * (∫ s in (0 : ℝ)..m,
      if ‖e.sctx.relPos t (-s) (Z i) (Z j)‖ ≤ 4 * m then
        (ε + ‖e.sctx.relPos t (-s) (Z i) (Z j)‖) ^ (-(2 : ℝ)) else 0) ≤ _
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hCb hn.le)
    have hβ := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := m) (C := (ε ^ 2)⁻¹)
      (f := fun s => if ‖e.sctx.relPos t (-s) (Z i) (Z j)‖ ≤ 4 * m then
        (ε + ‖e.sctx.relPos t (-s) (Z i) (Z j)‖) ^ (-(2 : ℝ)) else 0) (fun s _ => by
          split_ifs
          · rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
              Real.rpow_neg (by positivity), Real.rpow_two]
            exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le (le_add_of_nonneg_right (norm_nonneg _)) 2)
          · simpa only [norm_zero] using inv_nonneg.mpr (sq_nonneg ε))
    rw [sub_zero, abs_of_nonneg (show 0 ≤ m from hm)] at hβ
    exact (Real.le_norm_self _).trans hβ
  change (∑ j ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z j)) ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, Cb / (N : ℝ) * ((ε ^ 2)⁻¹ * m) :=
      Finset.sum_le_sum fun j _ => hPair j
    _ = ((Finset.univ.erase i).card : ℝ) * (Cb / N * ((ε ^ 2)⁻¹ * m)) := by simp
    _ ≤ (N : ℝ) * (Cb / N * ((ε ^ 2)⁻¹ * m)) := by
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))) (by positivity)
    _ = Cb * m / ε ^ 2 := by field_simp [hn.ne', show ε ≠ 0 from hε.ne']

/-- The nonnegative omitted-pair remainder only needs uniform pointwise bounds on its four inputs. -/
theorem adiff_Rlong_bound (e : PairEnv) (Cb : ℝ) (N : ℕ) (t : ℝ)
    (Z : Config N) (ev : Fin N → Pos) (G : Finset (Fin N))
    {P H V B E : ℝ} (hP : 0 ≤ P) (hH : 0 ≤ H) (hV : 0 ≤ V) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hp : ∀ i j, |e.primB N (mLong e.β e.κ N) t (Z i) (Z j)| ≤ P)
    (hh : ∀ i j, ‖e.hP N (mLong e.β e.κ N) t (Z i) (Z j)‖ ≤ H)
    (hv : ∀ i j, ‖e.gP N (mLong e.β e.κ N) t (Z i) (Z j)‖ ≤ V)
    (hb : ∀ i, e.Bi Cb N t Z i ≤ B) (he : ∀ i, ‖ev i‖ ≤ E) :
    e.Rlong Cb N t Z ev G ≤ (N : ℝ) ^ 2 * (P + H * B + V * E) := by
  let K := P + H * B + V * E
  have hK : 0 ≤ K := by dsimp [K]; positivity
  unfold PairEnv.Rlong
  calc
    _ ≤ ∑ _i : Fin N, (N : ℝ) * K := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, K := by
          apply Finset.sum_le_sum
          intro j _
          split_ifs
          · exact hK
          · exact add_le_add (add_le_add (hp i j)
              ((mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)).trans
                (mul_le_mul_of_nonneg_right (hh i j) hB)))
                (mul_le_mul (hv i j) (he i) (norm_nonneg _) hV)
        _ = ((Finset.univ.erase i).card : ℝ) * K := by simp
        _ ≤ (N : ℝ) * K := mul_le_mul_of_nonneg_right
          (by exact_mod_cast ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))) hK
    _ = _ := by simp; ring

/-- Differencing against a reference trajectory absorbs an implicit contraction at the base time. -/
private theorem adiff_deriv_absorb {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : ℝ → Y} {a' b' : Y} {t K ρ : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hK : 0 ≤ K) (hρ : ρ < 1)
    (hnear : ∀ᶠ s in 𝓝 t,
      ‖(a s - b s) - (a t - b t)‖ ≤ K * ‖s - t‖ + ρ * ‖(a s - b s) - (a t - b t)‖) :
    ‖a' - b'‖ ≤ K / (1 - ρ) := by
  have hp : 0 < 1 - ρ := sub_pos.2 hρ
  have hn : ∀ᶠ s in 𝓝 t, ‖(a s - b s) - (a t - b t)‖ ≤ (K / (1 - ρ)) * ‖s - t‖ := by
    filter_upwards [hnear] with s hs
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    linarith
  have h := norm_deriv_le_of_lip' (div_nonneg hK hp.le) (f := fun s => a s - b s) hn
  change ‖deriv (a - b) t‖ ≤ K / (1 - ρ) at h
  rw [(ha.sub hb).deriv] at h
  exact h
/-- A pointwise derivative controls the increment from the base point with arbitrary unit slack. -/
private theorem adiff_eventually_increment {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a : ℝ → Y} {a' : Y} {t : ℝ} (ha : HasDerivAt a a' t) :
    ∀ᶠ s in 𝓝 t, ‖a s - a t‖ ≤ (1 + ‖a'‖) * ‖s - t‖ := by
  filter_upwards [ha.isLittleO.bound (show 0 < (1 : ℝ) from one_pos)] with s hs
  calc
    ‖a s - a t‖ ≤ ‖a s - a t - (s - t) • a'‖ + ‖(s - t) • a'‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := by
      rw [norm_smul]
      exact (add_le_add hs (le_refl _)).trans (le_of_eq (by ring))

/-- Control the derivative of an implicit path using the parameter defect evaluated on a reference
path. The half-contraction is allowed to hold only eventually and relative to the reference path. -/
private theorem adiff_implicit_deriv_reference {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℝ → Y → Y} {a b : ℝ → Y} {a' b' : Y} {t K : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hK : 0 ≤ K) (hbase : a t = b t)
    (hfix : ∀ᶠ s in 𝓝 t, a s = F s (a s))
    (hF : ∀ᶠ s in 𝓝 t, ‖F s (a s) - F s (b s)‖ ≤ (1 / 2) * ‖a s - b s‖)
    (hparam : ∀ᶠ s in 𝓝 t, ‖F s (b s) - b s‖ ≤ K * ‖s - t‖) :
    ‖a' - b'‖ ≤ 2 * K := by
  have hh := adiff_deriv_absorb ha hb hK (show (1 / 2 : ℝ) < 1 by norm_num) (by
    filter_upwards [hfix,hF,hparam] with s hfx hc hd
    rw [hbase, sub_self, sub_zero, hfx]
    have hcd : ‖F s (a s) - F s (b s)‖ ≤ (1 / 2) * ‖F s (a s) - b s‖ := by
      exact hc.trans (le_of_eq (congrArg (fun x => (1 / 2 : ℝ) * ‖x - b s‖) hfx))
    calc
      _ ≤ ‖F s (a s) - F s (b s)‖ + ‖F s (b s) - b s‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by rw [add_comm]; exact add_le_add hd hcd)
  convert hh using 1 <;> ring
/-- Product expansion of a parameter defect, allowing a varying soft cutoff in ([0,1]). -/
private theorem adiff_parameter_defect {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v V Vr d dr : Y} {a ar R Bv Bd Ba D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hbase : Vr = v + ar • dr) (ha : |a| ≤ 1) (hd : ‖dr‖ ≤ D)
    (hv : ‖V - Vr‖ ≤ Bv * R) (hda : |a - ar| ≤ Ba * R) (hdd : ‖d - dr‖ ≤ Bd * R) :
    ‖(v + a • d) - V‖ ≤ (Bv + Ba * D + Bd) * R := by
  have he : (v + a • d) - V = (Vr - V) + (a - ar) • dr + a • (d - dr) := by
    rw [hbase]
    module
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  rw [norm_sub_rev Vr V, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ Bv * R + (Ba * R) * D + 1 * (Bd * R) :=
      add_le_add (add_le_add hv (mul_le_mul hda hd (norm_nonneg _) (by
        exact (abs_nonneg _).trans hda))) (mul_le_mul ha hdd (norm_nonneg _) zero_le_one)
    _ = _ := by ring
/-- The soft-cutoff fixed-point map is a half-contraction uniformly across the cutoff transition. -/
private theorem adiff_velocity_map_contract (c : AvgCtx) (hχ : IsCutoffProfile c.χ)
    {Kε : Pos → Pos} {N : ℕ} {m ε cc Cb T K₂ : ℝ} (hm : 0 < m) (hε : 0 < ε) (hcc : 0 < cc)
    (hCb : 0 ≤ Cb) (hK₂ : 0 ≤ K₂) (hθ : cc * (K₂ + 1) ≤ 1 / 8)
    (H₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v₁ v₁' v₂ v₂' : Pos,
      ‖v₁ - z.2‖ ≤ ε / (32 * m) → ‖v₁' - z'.2‖ ≤ ε / (32 * m) →
      ‖v₂ - z.2‖ ≤ ε / (32 * m) → ‖v₂' - z'.2‖ ≤ ε / (32 * m) →
      ‖c.dPair Kε N m t (z.1, v₁) (z'.1, v₁') - c.dPair Kε N m t (z.1, v₂) (z'.1, v₂')‖ ≤
        K₂ * (m / ε) * c.bPlusPair Cb ε N m t z z' * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖))
    (p : ℝ × Config N) (ht : p.1 ∈ Icc (0 : ℝ) T) (V V' : Fin N → Pos)
    (hV : ∀ i, ‖V i - (p.2 i).2‖ ≤ ε / (32 * m)) (hV' : ∀ i, ‖V' i - (p.2 i).2‖ ≤ ε / (32 * m)) :
    let F (V : Fin N → Pos) (i : Fin N) :=
      (p.2 i).2 + shiftCutoff c Cb ε cc m p.1 p.2 • velocityShift c Kε m p.1 (cfgMk p.2 V) i
    dist (F V) (F V') ≤ (1 / 2) * dist V V' := by
  classical
  let s : ℝ × Config N → ℝ := fun p => shiftCutoff c Cb ε cc m p.1 p.2
  let Dfun : ℝ × Config N → (Fin N → Pos) := fun p i => velocityShift c Kε m p.1 p.2 i
  let F : ℝ × Config N → (Fin N → Pos) → (Fin N → Pos) :=
    fun p V i => (p.2 i).2 + s p • Dfun (p.1, cfgMk p.2 V) i
  have hsb : ∀ p, |s p| ≤ 1 := fun p => by
    simp only [s, shiftCutoff]
    rw [abs_of_nonneg (hχ.mem_Icc_fixedCore _).1]; exact (hχ.mem_Icc_fixedCore _).2
  -- the cutoff controls the rows of `B^+`
  have hcut : ∀ p : ℝ × Config N, ∀ i, |s p| * c.bPlusRow Cb ε m p.1 p.2 i ≤ 2 * cc * ε / m := by
    intro p i
    have hB0 := c.bPlusRow_nonneg hχ hCb ε hm.le p.1 p.2 i
    by_cases h0 : s p = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    · have harg : m * (⨆ j, c.bPlusRow Cb ε m p.1 p.2 j) / (cc * ε) < 2 := by
        by_contra hcon
        exact h0 (hχ.eq_zero _ (not_lt.1 hcon))
      have hsup : c.bPlusRow Cb ε m p.1 p.2 i ≤ ⨆ j, c.bPlusRow Cb ε m p.1 p.2 j :=
        le_ciSup (Set.finite_range _).bddAbove i
      rw [div_lt_iff₀ (by positivity)] at harg
      have hs2 : (⨆ j, c.bPlusRow Cb ε m p.1 p.2 j) ≤ 2 * cc * ε / m := by
        rw [le_div_iff₀ hm]; nlinarith
      calc |s p| * c.bPlusRow Cb ε m p.1 p.2 i ≤ 1 * c.bPlusRow Cb ε m p.1 p.2 i :=
            mul_le_mul_of_nonneg_right (hsb p) hB0
        _ ≤ _ := by rw [one_mul]; exact hsup.trans hs2
  -- contraction in the velocities, for the positions and original velocities of `p`
  have hcon : ∀ p ∈ (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N))), ∀ V V' : Fin N → Pos, (∀ i, ‖V i - (p.2 i).2‖ ≤ ε / (32 * m)) →
      (∀ i, ‖V' i - (p.2 i).2‖ ≤ ε / (32 * m)) →
      ∀ i, ‖F p V i - F p V' i‖ ≤ (1 / 2) * dist V V' := by
    intro p hp V V' hV hV' i
    have hdist : ∀ j, ‖V j - V' j‖ ≤ dist V V' := fun j => by
      rw [← dist_eq_norm]; exact dist_le_pi_dist V V' j
    have hd : ‖Dfun (p.1, cfgMk p.2 V) i - Dfun (p.1, cfgMk p.2 V') i‖ ≤
        K₂ * (m / ε) * (2 * dist V V') * c.bPlusRow Cb ε m p.1 p.2 i := by
      simp only [Dfun, velocityShift, AvgCtx.bPlusRow]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have h := H₂ p.1 hp.1 (p.2 i) (p.2 k) (V i) (V k) (V' i) (V' k) (hV i) (hV k) (hV' i) (hV' k)
      refine h.trans ?_
      have hB0 := c.bPlusPair_nonneg hχ hCb ε N hm.le p.1 (p.2 i) (p.2 k)
      have h2 : ‖V i - V' i‖ + ‖V k - V' k‖ ≤ 2 * dist V V' := by
        linarith [hdist i, hdist k]
      have h3 : 0 ≤ K₂ * (m / ε) * c.bPlusPair Cb ε N m p.1 (p.2 i) (p.2 k) := by positivity
      calc K₂ * (m / ε) * c.bPlusPair Cb ε N m p.1 (p.2 i) (p.2 k) * (‖V i - V' i‖ + ‖V k - V' k‖)
          ≤ K₂ * (m / ε) * c.bPlusPair Cb ε N m p.1 (p.2 i) (p.2 k) * (2 * dist V V') :=
            mul_le_mul_of_nonneg_left h2 h3
        _ = _ := by ring
    have e : F p V i - F p V' i = s p • (Dfun (p.1, cfgMk p.2 V) i - Dfun (p.1, cfgMk p.2 V') i) := by
      simp only [F, smul_sub]; abel
    rw [e, norm_smul, Real.norm_eq_abs]
    have hD0 : 0 ≤ dist V V' := dist_nonneg
    calc |s p| * ‖Dfun (p.1, cfgMk p.2 V) i - Dfun (p.1, cfgMk p.2 V') i‖
        ≤ |s p| * (K₂ * (m / ε) * (2 * dist V V') * c.bPlusRow Cb ε m p.1 p.2 i) :=
          mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = (K₂ * (m / ε) * (2 * dist V V')) * (|s p| * c.bPlusRow Cb ε m p.1 p.2 i) := by ring
      _ ≤ (K₂ * (m / ε) * (2 * dist V V')) * (2 * cc * ε / m) :=
          mul_le_mul_of_nonneg_left (hcut p i) (by positivity)
      _ = (4 * K₂ * cc) * dist V V' := by field_simp; ring
      _ ≤ (1 / 2) * dist V V' := by
          refine mul_le_mul_of_nonneg_right ?_ hD0
          nlinarith
  change dist (F p V) (F p V') ≤ _
  exact (dist_pi_le_iff (by positivity)).2 fun i => by
    rw [dist_eq_norm]
    exact hcon p ⟨ht, mem_univ _⟩ V V' hV hV' i
/-- Derivative of the moving smooth majorant window along the reference characteristics.
In particular its transport derivative is independent of the velocities of either phase point. -/
private theorem adiff_bPlus_transport {ω : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    (g : ℝ → Phase → ℝ) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (Cb : ℝ) {ε : ℝ} (hε : 0 < ε) (N : ℕ) {m : ℝ} (t : ℝ) (z y : Phase) :
    let c := shiftCtx ω χ g f φ
    let B : Pos → ℝ := fun R => χ (‖R‖ / (4 * m)) * (ε ^ 2 + ‖R‖ ^ 2)⁻¹
    HasDerivAt (fun h => c.bPlusPair Cb ε N m (t + h) (φ (t + h) t z) (φ (t + h) t y))
      ((Cb / N) * (B (z.1 - y.1) - B (c.relPos t (-m) z y))) 0 := by
  let c := shiftCtx ω χ g f φ
  let B : Pos → ℝ := fun R => χ (‖R‖ / (4 * m)) * (ε ^ 2 + ‖R‖ ^ 2)⁻¹
  let R : ℝ → Pos := fun u => (φ (t + u) t z).1 - (φ (t + u) t y).1
  let w : ℝ → ℝ := fun u => B (R u)
  have hc (z₀ : Phase) : Continuous (fun u : ℝ => φ (t + u) t z₀) :=
    (continuous_iff_continuousAt.2 fun u => (hφ.deriv t z₀ u).continuousAt).comp
      (continuous_const.add continuous_id)
  have hR : Continuous R := (continuous_fst.comp (hc z)).sub (continuous_fst.comp (hc y))
  have hBc : Continuous B := by
    refine (hχ.contDiff.continuous.comp (continuous_norm.div_const _)).mul
      ((continuous_const.add (continuous_norm.pow 2)).inv₀ fun x => ?_)
    exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg _))
  have hw : Continuous w := hBc.comp hR
  let W : ℝ → ℝ := fun h => ∫ u in (0 : ℝ)..h, w u
  have hW (h : ℝ) : HasDerivAt W (w h) h := (hw.integral_hasStrictDerivAt 0 h).hasDerivAt
  have hrel (h s : ℝ) : c.relPos (t + h) (-s) (φ (t + h) t z) (φ (t + h) t y) = R (h - s) := by
    simp only [AvgCtx.relPos, AvgCtx.pathAt, c, shiftCtx, R]
    rw [IsVlasovCharacteristic.comp_aux hf hφ, IsVlasovCharacteristic.comp_aux hf hφ,
      show t + h + -s = t + (h - s) by ring]
  change HasDerivAt (fun h => c.bPlusPair Cb ε N m (t + h) (φ (t + h) t z) (φ (t + h) t y)) _ 0
  have hfun : (fun h => c.bPlusPair Cb ε N m (t + h) (φ (t + h) t z) (φ (t + h) t y)) =
      fun h => (Cb / N) * (W h - W (h - m)) := by
    funext h
    unfold AvgCtx.bPlusPair
    have hh : (fun s => c.χ (‖c.relPos (t + h) (-s) (φ (t + h) t z) (φ (t + h) t y)‖ / (4 * m)) *
        (ε ^ 2 + ‖c.relPos (t + h) (-s) (φ (t + h) t z) (φ (t + h) t y)‖ ^ 2)⁻¹) =
        fun s => w (h - s) := by
      funext s
      rw [hrel]
      rfl
    rw [hh, intervalIntegral.integral_comp_sub_left w h]
    simp only [sub_zero, W]
    rw [intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  rw [hfun]
  have hWsub : HasDerivAt (fun h => W (h - m)) (w (0 - m)) 0 := (hW (0 - m)).comp_sub_const 0 m
  have hh := ((hW 0).sub hWsub).const_mul (Cb / (N : ℝ))
  have hR0 : R 0 = z.1 - y.1 := by simp only [R, add_zero, hφ.self]
  have hRm : R (0 - m) = c.relPos t (-m) z y := by
    simp only [R, zero_sub, AvgCtx.relPos, AvgCtx.pathAt, c, shiftCtx]
  change HasDerivAt (fun h => (Cb / N) * (W h - W (h - m)))
    ((Cb / N) * (B (z.1 - y.1) - B (c.relPos t (-m) z y))) 0
  rw [← hR0, ← hRm]
  exact hh
/-- Uniform in the radii, the smooth inverse-square profile has a cubic inverse-cutoff slope. -/
private theorem adiff_inv_sq_lipschitz {ε r s : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |(ε ^ 2 + r ^ 2)⁻¹ - (ε ^ 2 + s ^ 2)⁻¹| ≤ (ε ^ 3)⁻¹ * |r - s| := by
  let a := ε ^ 2 + r ^ 2
  let b := ε ^ 2 + s ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ha' : ε ^ 2 ≤ a := le_add_of_nonneg_right (sq_nonneg r)
  have hb' : ε ^ 2 ≤ b := le_add_of_nonneg_right (sq_nonneg s)
  have hqa : 2 * ε * r ≤ a := by dsimp [a]; nlinarith [sq_nonneg (ε - r)]
  have hqb : 2 * ε * s ≤ b := by dsimp [b]; nlinarith [sq_nonneg (ε - s)]
  have h1 : ε ^ 3 * (s + r) ≤ a * b := by
    have hh := add_le_add
      (mul_le_mul hqb ha' (by positivity) hb.le)
      (mul_le_mul hqa hb' (by positivity) ha.le)
    nlinarith only [hh]
  have hEq : a⁻¹ - b⁻¹ = (s - r) * (s + r) / (a * b) := by
    dsimp [a,b]
    field_simp [show ε ^ 2 + r ^ 2 ≠ 0 from ha.ne', show ε ^ 2 + s ^ 2 ≠ 0 from hb.ne']
    ring
  change |a⁻¹ - b⁻¹| ≤ _
  rw [hEq, abs_div, abs_mul, abs_sub_comm s r,
    abs_of_nonneg (add_nonneg hs hr), abs_of_pos (mul_pos ha hb)]
  rw [mul_comm (ε ^ 3)⁻¹, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (mul_pos ha hb) (by positivity : 0 < ε ^ 3)).2
  have h := mul_le_mul_of_nonneg_left h1 (abs_nonneg (r-s))
  nlinarith only [h]

/-- Jointly bounded and globally Lipschitz smooth radial factor used in the cutoff transition. -/
theorem adiff_Bplus_kernel (χ : ℝ → ℝ) (hχ : IsCutoffProfile χ) {M : ℝ}
    (hM : 0 ≤ M) (hMl : ∀ a b, |χ a - χ b| ≤ M * |a - b|) {m ε : ℝ}
    (hm : 0 < m) (hε : 0 < ε) :
    let Q : Pos → ℝ := fun x => χ (‖x‖ / (4 * m)) * (ε ^ 2 + ‖x‖ ^ 2)⁻¹
    (∀ x, |Q x| ≤ (ε ^ 2)⁻¹) ∧
    ∀ x y, |Q x - Q y| ≤ (M / (4 * m) * (ε ^ 2)⁻¹ + (ε ^ 3)⁻¹) * ‖x - y‖ := by
  let A : Pos → ℝ := fun x => χ (‖x‖ / (4 * m))
  let B : Pos → ℝ := fun x => (ε ^ 2 + ‖x‖ ^ 2)⁻¹
  have hA (x : Pos) : |A x| ≤ 1 := by
    dsimp [A]
    let r := ‖x‖ / (4 * m)
    have h0 := hχ.antitone (le_max_left r 2)
    have h1 := hχ.antitone (min_le_left r 1)
    rw [hχ.eq_zero _ (le_max_right _ _)] at h0
    rw [hχ.eq_one _ (min_le_right _ _)] at h1
    exact (abs_of_nonneg h0).symm ▸ h1
  have hB (x : Pos) : |B x| ≤ (ε ^ 2)⁻¹ := by
    dsimp [B]
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have hAL (x y : Pos) : |A x - A y| ≤ (M / (4 * m)) * ‖x - y‖ := by
    calc
      _ ≤ M * |‖x‖ / (4 * m) - ‖y‖ / (4 * m)| := hMl _ _
      _ = (M / (4 * m)) * |‖x‖ - ‖y‖| := by
        rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * m)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)
  have hBL (x y : Pos) : |B x - B y| ≤ (ε ^ 3)⁻¹ * ‖x - y‖ :=
    (adiff_inv_sq_lipschitz hε (norm_nonneg x) (norm_nonneg y)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity))
  refine ⟨?_, ?_⟩
  · intro x
    change |A x * B x| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (hA x) (hB x) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  · intro x y
    change |A x * B x - A y * B y| ≤ _
    rw [show A x * B x - A y * B y =
      (A x - A y) * B x + A y * (B x - B y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc
      _ ≤ ((M / (4 * m)) * ‖x - y‖) * (ε ^ 2)⁻¹ + 1 * ((ε ^ 3)⁻¹ * ‖x - y‖) :=
        add_le_add (mul_le_mul (hAL x y) (hB x) (abs_nonneg _) (by positivity))
          (mul_le_mul (hA y) (hBL x y) (abs_nonneg _) zero_le_one)
      _ = _ := by ring
/-- Uniform fixed-time spatial control of a backward trajectory window. Its coefficient does not
contain the reference velocities; only the flow Lipschitz bound enters. -/
theorem adiff_backward_window_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] (c : AvgCtx) (m t : ℝ) (hm : 0 ≤ m)
    (Q : Pos → Y) (w : ℝ → ℝ) (hQc : Continuous Q) (hwc : Continuous w)
    {F L : ℝ} (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hQ : ∀ a b, ‖Q a - Q b‖ ≤ L * ‖a - b‖)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) m, |w s| ≤ 1)
    (hcont : ∀ z, Continuous fun s : ℝ => c.pathAt t (-s) z)
    (hflow : ∀ s ∈ Set.Icc (0 : ℝ) m, ∀ z y,
      ‖c.pathAt t (-s) z - c.pathAt t (-s) y‖ ≤ F * ‖z - y‖)
    (z z' y y' : Phase) :
    ‖(∫ s in (0 : ℝ)..m, w s • Q (c.relPos t (-s) z z')) -
      (∫ s in (0 : ℝ)..m, w s • Q (c.relPos t (-s) y y'))‖ ≤
      (m * L * F) * (‖z-y‖ + ‖z'-y'‖) := by
  let R (a b : Phase) (s : ℝ) := c.relPos t (-s) a b
  have hR (a b : Phase) : Continuous (R a b) := (continuous_fst.comp (hcont a)).sub
    (continuous_fst.comp (hcont b))
  have hi (a b : Phase) : IntervalIntegrable (fun s => w s • Q (R a b s)) volume 0 m :=
    (hwc.smul (hQc.comp (hR a b))).intervalIntegrable _ _
  change ‖(∫ s in (0 : ℝ)..m, w s • Q (R z z' s)) -
    (∫ s in (0 : ℝ)..m, w s • Q (R y y' s))‖ ≤ _
  rw [← intervalIntegral.integral_sub (hi z z') (hi y y')]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := m) (C := L * F * (‖z-y‖ + ‖z'-y'‖))
      (f := fun s => w s • Q (R z z' s) - w s • Q (R y y' s)) (fun s hs => by
        rw [Set.uIoc_of_le hm] at hs
        have hmem : s ∈ Set.Icc 0 m := ⟨hs.1.le, hs.2⟩
        have hΔ : ‖R z z' s - R y y' s‖ ≤ F * (‖z-y‖ + ‖z'-y'‖) := by
          change ‖((c.pathAt t (-s) z).1 - (c.pathAt t (-s) z').1) -
            ((c.pathAt t (-s) y).1 - (c.pathAt t (-s) y').1)‖ ≤ _
          rw [show ∀ a b d e : Pos, a - b - (d - e) = (a - d) - (b - e) from by intros; abel]
          calc
            _ ≤ ‖(c.pathAt t (-s) z).1 - (c.pathAt t (-s) y).1‖ +
                ‖(c.pathAt t (-s) z').1 - (c.pathAt t (-s) y').1‖ := norm_sub_le _ _
            _ ≤ F * ‖z-y‖ + F * ‖z'-y'‖ := add_le_add
              ((norm_fst_le (c.pathAt t (-s) z - c.pathAt t (-s) y)).trans (hflow s hmem z y))
              ((norm_fst_le (c.pathAt t (-s) z' - c.pathAt t (-s) y')).trans (hflow s hmem z' y'))
            _ = _ := by ring
        rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        calc
          _ ≤ 1 * ‖Q (R z z' s) - Q (R y y' s)‖ :=
            mul_le_mul_of_nonneg_right (hw s hmem) (norm_nonneg _)
          _ ≤ _ := by
            rw [one_mul, mul_assoc]
            exact (hQ _ _).trans (mul_le_mul_of_nonneg_left hΔ hL))
  rw [sub_zero, abs_of_nonneg hm] at h
  convert h using 1 <;> ring
/-- Lift a uniform two-point Lipschitz estimate to an (N)-particle row. -/
theorem adiff_pair_row_lip {Y : Type*} [NormedAddCommGroup Y] {N : ℕ}
    (P : Phase → Phase → Y) {K : ℝ} (hK : 0 ≤ K)
    (hP : ∀ z z' y y', ‖P z z' - P y y'‖ ≤ K * (‖z-y‖ + ‖z'-y'‖))
    (X Y₀ : Config N) :
    ‖(fun i => ∑ j ∈ Finset.univ.erase i, P (X i) (X j)) -
      (fun i => ∑ j ∈ Finset.univ.erase i, P (Y₀ i) (Y₀ j))‖ ≤ (2 * N * K) * ‖X - Y₀‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, K * (2 * ‖X - Y₀‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hP _ _ _ _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [two_mul]
          exact add_le_add (norm_le_pi_norm (X - Y₀) i) (norm_le_pi_norm (X - Y₀) j)) hK))
    _ = ((Finset.univ.erase i).card : ℝ) * (K * (2 * ‖X - Y₀‖)) := by simp
    _ ≤ (N : ℝ) * (K * (2 * ‖X - Y₀‖)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))) (by positivity)
    _ = _ := by ring

/-- Uniform per-pair norm bound implies the corresponding row bound. -/
theorem adiff_pair_row_norm {Y : Type*} [NormedAddCommGroup Y] {N : ℕ}
    (P : Phase → Phase → Y) {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ z y, ‖P z y‖ ≤ B) (X : Config N) :
    ‖fun i => ∑ j ∈ Finset.univ.erase i, P (X i) (X j)‖ ≤ (N : ℝ) * B := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro i
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hP _ _)
    _ = ((Finset.univ.erase i).card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))) hB
/-- Conversion of a moving-reference parameter defect into the required bound on the actual
shifted acceleration defect. The hypothesis does not presume the cutoff is locally constant. -/
private theorem adiff_eVel_of_parameter (e : PairEnv) {N : ℕ} (X Y : ℝ → Config N) {t K : ℝ}
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) (hY : DifferentiableAt ℝ Y t)
    (hK : 0 ≤ K) (Cb ε cc m : ℝ)
    (hshift : ∀ᶠ s in 𝓝 t, IsVelocityChange e.sctx e.Kε Cb ε cc m s (X s) (Y s))
    (hnear : ∀ᶠ s in 𝓝 t,
      let a : Fin N → Pos := fun i => (Y s i).2
      let b : Fin N → Pos := fun i => (e.φ s t (Y t i)).2
      let F : (Fin N → Pos) → (Fin N → Pos) := fun V i =>
        (X s i).2 + shiftCutoff e.sctx Cb ε cc m s (X s) •
          velocityShift e.sctx e.Kε m s (fun i => ((X s i).1, V i)) i
      ‖F a - F b‖ ≤ (1 / 2) * ‖a - b‖ ∧ ‖F b - b‖ ≤ K * ‖s - t‖) :
    ∀ i, ‖e.eVelPath Y t i‖ ≤ 2 * K := by
  let a : ℝ → Fin N → Pos := fun s i => (Y s i).2
  let b : ℝ → Fin N → Pos := fun s i => (e.φ s t (Y t i)).2
  let aa : Fin N → Pos := fun i => (deriv Y t i).2
  let bb : Fin N → Pos := fun i => selfField e.ω e.f t (Y t i).1
  let F : ℝ → (Fin N → Pos) → Fin N → Pos := fun s V i =>
    (X s i).2 + shiftCutoff e.sctx Cb ε cc m s (X s) •
      velocityShift e.sctx e.Kε m s (fun i => ((X s i).1, V i)) i
  have ha : HasDerivAt a aa t := by
    refine hasDerivAt_pi.2 fun i => ?_
    have hi := hasDerivAt_pi.1 hY.hasDerivAt i
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := Y t i)).comp_hasDerivAt t hi
  have hb : HasDerivAt b bb t := by
    refine hasDerivAt_pi.2 fun i => ?_
    have hh := hchar.deriv t (Y t i) t
    have hh' := (hasFDerivAt_snd (𝕜 := ℝ) (p := e.φ t t (Y t i))).comp_hasDerivAt t hh
    rw [hchar.self] at hh'
    exact hh'
  have hab : a t = b t := by funext i; simp [a, b, hchar.self]
  have hfix : ∀ᶠ s in 𝓝 t, a s = F s (a s) := by
    filter_upwards [hshift] with s hs
    have heq : (fun i => ((X s i).1, a s i)) = Y s := by
      funext i
      exact Prod.ext (hs i).1.symm rfl
    funext i
    change (Y s i).2 = (X s i).2 + shiftCutoff e.sctx Cb ε cc m s (X s) •
      velocityShift e.sctx e.Kε m s ((fun i => ((X s i).1, a s i))) i
    rw [heq]
    exact (hs i).2
  have hh := adiff_implicit_deriv_reference (F := F) ha hb hK hab hfix
    (hnear.mono fun _ h => h.1) (hnear.mono fun _ h => h.2)
  intro i
  unfold PairEnv.eVelPath
  have ha' := (hasDerivAt_pi.1 ha i).deriv
  change deriv (fun s => (Y s i).2) t = aa i at ha'
  rw [ha']
  exact (norm_le_pi_norm (aa - bb) i).trans hh
/-- The soft-cutoff equation gives the actual acceleration bound from the moving-reference
parameter increment alone; the admissibility and contraction are all verified here. -/
private theorem adiff_eVel_of_cutoff_defect (e : PairEnv) {N : ℕ} (X Y : ℝ → Config N)
    {t T K : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) (hχ : IsCutoffProfile e.sctx.χ)
    (hX : ContinuousAt X t) (hY : DifferentiableAt ℝ Y t) (hK : 0 ≤ K)
    {m ε cc Cb c₁ K₂ : ℝ} (hm : 0 < m) (hε : 0 < ε) (hcc : 0 < cc)
    (hCb : 0 ≤ Cb) (hK₂ : 0 ≤ K₂) (hθ : cc * (K₂ + 1) ≤ 1 / 8) (hc₁ : c₁ ≤ 1 / 64)
    (H₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v₁ v₁' v₂ v₂' : Pos,
      ‖v₁ - z.2‖ ≤ ε / (32 * m) → ‖v₁' - z'.2‖ ≤ ε / (32 * m) →
      ‖v₂ - z.2‖ ≤ ε / (32 * m) → ‖v₂' - z'.2‖ ≤ ε / (32 * m) →
      ‖e.sctx.dPair e.Kε N m t (z.1, v₁) (z'.1, v₁') - e.sctx.dPair e.Kε N m t (z.1, v₂) (z'.1, v₂')‖ ≤
        K₂ * (m / ε) * e.sctx.bPlusPair Cb ε N m t z z' * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖))
    (hshift : ∀ s ∈ Icc (0 : ℝ) T,
      (∀ i, ‖(Y s i).2 - (X s i).2‖ ≤ c₁ * ε / m) ∧
        IsVelocityChange e.sctx e.Kε Cb ε cc m s (X s) (Y s))
    (hP : ∀ᶠ s in 𝓝 t,
      let b : Fin N → Pos := fun i => (e.φ s t (Y t i)).2
      ‖(fun i => (X s i).2 + shiftCutoff e.sctx Cb ε cc m s (X s) •
        velocityShift e.sctx e.Kε m s (cfgMk (X s) b) i) - b‖ ≤ K * ‖s - t‖) :
    ∀ i, ‖e.eVelPath Y t i‖ ≤ 2 * K := by
  let a : ℝ → Fin N → Pos := fun s i => (Y s i).2
  let b : ℝ → Fin N → Pos := fun s i => (e.φ s t (Y t i)).2
  have htI : Icc (0 : ℝ) T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hrad : c₁ * ε / m < ε / (32 * m) := by
    have hh := mul_le_mul_of_nonneg_right hc₁ hε.le
    apply (lt_div_iff₀ (by positivity : 0 < 32 * m)).2
    rw [show c₁ * ε / m * (32 * m) = 32 * (c₁ * ε) by field_simp]
    linarith
  have hnearB : ∀ᶠ s in 𝓝 t, ∀ i, ‖b s i - (X s i).2‖ ≤ ε / (32 * m) := by
    apply Filter.eventually_all.2
    intro i
    have hbc : ContinuousAt (fun s => b s i) t :=
      (continuous_snd.continuousAt).comp ((hchar.deriv t (Y t i) t).continuousAt)
    have hxc : ContinuousAt (fun s => (X s i).2) t :=
      (continuous_snd.continuousAt).comp ((continuous_apply i).continuousAt.comp hX)
    have hbase : ‖b t i - (X t i).2‖ < ε / (32 * m) := by
      change ‖(e.φ t t (Y t i)).2 - (X t i).2‖ < _
      rw [hchar.self]
      exact ((hshift t (Ioo_subset_Icc_self ht)).1 i).trans_lt hrad
    exact ((hbc.sub hxc).norm.eventually_lt continuousAt_const hbase).mono fun _ hs => hs.le
  have hEt : ∀ᶠ s in 𝓝 t, s ∈ Icc (0 : ℝ) T := htI
  apply adiff_eVel_of_parameter e X Y hchar hY hK Cb ε cc m
    (hEt.mono fun s hs => (hshift s hs).2)
  filter_upwards [hEt, hnearB, hP] with s hs hbs hPs
  refine ⟨?_, hPs⟩
  have hh := adiff_velocity_map_contract e.sctx hχ hm hε hcc hCb hK₂ hθ H₂
    (s, X s) hs (a s) (b s) (fun i => ((hshift s hs).1 i).trans hrad.le) hbs
  rw [dist_eq_norm] at hh
  exact hh
/-- For the reference velocity of the Vlasov transport of the shifted state, the parameter defect
only requires increments of the cutoff factor and of the shifted row on reference velocities. -/
private theorem adiff_cutoff_param_bound (e : PairEnv) {N : ℕ} (X Y : ℝ → Config N) {t : ℝ}
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) (hχ : IsCutoffProfile e.sctx.χ)
    {Cb ε cc m B A D K : ℝ}
    (hinit : IsVelocityChange e.sctx e.Kε Cb ε cc m t (X t) (Y t))
    (hX : HasDerivAt X (particleField e.Kε (X t)) t)
    (hK : ∀ i, ‖particleForce e.Kε (X t) i - selfField e.ω e.f t (X t i).1‖ ≤ K)
    (hKn : 0 ≤ K) (hD : 0 ≤ D)
    (hbound : ‖fun i => velocityShift e.sctx e.Kε m t (Y t) i‖ ≤ D)
    (hA : ∀ᶠ s in 𝓝 t,
      |shiftCutoff e.sctx Cb ε cc m s (X s) - shiftCutoff e.sctx Cb ε cc m t (X t)| ≤ A * ‖s - t‖)
    (hB : ∀ᶠ s in 𝓝 t,
      let b : Fin N → Pos := fun i => (e.φ s t (Y t i)).2
      ‖(fun i => velocityShift e.sctx e.Kε m s (cfgMk (X s) b) i) -
        (fun i => velocityShift e.sctx e.Kε m t (Y t) i)‖ ≤ B * ‖s - t‖) :
    ∀ᶠ s in 𝓝 t,
      let b : Fin N → Pos := fun i => (e.φ s t (Y t i)).2
      ‖(fun i => (X s i).2 + shiftCutoff e.sctx Cb ε cc m s (X s) •
        velocityShift e.sctx e.Kε m s (cfgMk (X s) b) i) - b‖ ≤
      (1 + K + A * D + B) * ‖s - t‖ := by
  let v : ℝ → Fin N → Pos := fun s i => (X s i).2
  let b : ℝ → Fin N → Pos := fun s i => (e.φ s t (Y t i)).2
  let a : ℝ → ℝ := fun s => shiftCutoff e.sctx Cb ε cc m s (X s)
  let d : ℝ → Fin N → Pos := fun s i => velocityShift e.sctx e.Kε m s (cfgMk (X s) (b s)) i
  let dt : Fin N → Pos := fun i => velocityShift e.sctx e.Kε m t (Y t) i
  let V : Fin N → Pos := fun i => particleForce e.Kε (X t) i
  let E : Fin N → Pos := fun i => selfField e.ω e.f t (X t i).1
  have hbase : b t = v t + a t • dt := by
    funext i
    change (e.φ t t (Y t i)).2 = _
    rw [hchar.self]
    exact (hinit i).2
  have hv : HasDerivAt v V t := by
    refine hasDerivAt_pi.2 fun i => ?_
    have hi := hasDerivAt_pi.1 hX i
    exact (hasFDerivAt_snd (𝕜 := ℝ) (p := X t i)).comp_hasDerivAt t hi
  have hb : HasDerivAt b E t := by
    refine hasDerivAt_pi.2 fun i => ?_
    have hh := hchar.deriv t (Y t i) t
    have hh' := (hasFDerivAt_snd (𝕜 := ℝ) (p := e.φ t t (Y t i))).comp_hasDerivAt t hh
    rw [hchar.self, (hinit i).1] at hh'
    exact hh'
  have hE : ‖E - V‖ ≤ K := by
    apply (pi_norm_le_iff_of_nonneg hKn).2
    intro i
    rw [Pi.sub_apply, norm_sub_rev]
    exact hK i
  have hvel : ∀ᶠ s in 𝓝 t, ‖b s - (v s + a t • dt)‖ ≤ (1 + K) * ‖s - t‖ := by
    filter_upwards [adiff_eventually_increment (hb.sub hv)] with s h
    change ‖b s - v s - (b t - v t)‖ ≤ (1 + ‖E - V‖) * ‖s - t‖ at h
    rw [hbase, show v t + a t • dt - v t = a t • dt by abel,
      show b s - v s - a t • dt = b s - (v s + a t • dt) by abel] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))
  filter_upwards [hvel, hA, hB] with s hvs has hds
  have has' : |a s| ≤ 1 := by
    dsimp [a, shiftCutoff]
    rw [abs_of_nonneg (hχ.mem_Icc_fixedCore _).1]
    exact (hχ.mem_Icc_fixedCore _).2
  exact adiff_parameter_defect (norm_nonneg _) hD (rfl : v s + a t • dt = _)
    has' hbound hvs has hds
/-- Uniform effect of row increments on the soft cutoff, including its transition region. -/
private theorem adiff_shiftCutoff_lip_rows (c : AvgCtx) {N : ℕ} (hN : 1 ≤ N)
    (Cb : ℝ) {ε cc m M : ℝ} (hε : 0 < ε) (hcc : 0 < cc) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hMl : ∀ a b, |c.χ a - c.χ b| ≤ M * |a - b|) (s t : ℝ) (X Y : Config N) :
    |shiftCutoff c Cb ε cc m s X - shiftCutoff c Cb ε cc m t Y| ≤
      (M * m / (cc * ε)) *
          ‖(fun i => c.bPlusRow Cb ε m s X i) - (fun i => c.bPlusRow Cb ε m t Y i)‖ := by
  let A : Fin N → ℝ := fun i => c.bPlusRow Cb ε m s X i
  let B : Fin N → ℝ := fun i => c.bPlusRow Cb ε m t Y i
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hh := (lipschitzWith_iSup_fin (ι := Fin N)).dist_le_mul A B
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hh
  change |c.χ (m * (⨆ i, A i) / (cc * ε)) - c.χ (m * (⨆ i, B i) / (cc * ε))| ≤ _
  calc
    _ ≤ M * |m * (⨆ i, A i) / (cc * ε) - m * (⨆ i, B i) / (cc * ε)| := hMl _ _
    _ = (M * m / (cc * ε)) * |(⨆ i, A i) - (⨆ i, B i)| := by
      rw [← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_nonneg hm, abs_of_pos (mul_pos hcc hε)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
/-- Uniform fixed-time increments plus a reference-trajectory derivative give a local
increment bound independent of the speed of the reference trajectory. -/
private theorem adiff_comoving_increment {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : ℝ → W → Y) {X Xb : ℝ → W} {t H D L : ℝ}
    {X' Xb' : W} {Fd : Y} (hX : HasDerivAt X X' t) (hXb : HasDerivAt Xb Xb' t)
    (hbase : X t = Xb t) (hvel : ‖X' - Xb'‖ ≤ H)
    (hF : HasDerivAt (fun s => F s (Xb s)) Fd t) (hFd : ‖Fd‖ ≤ D) (hL : 0 ≤ L)
    (hLip : ∀ᶠ s in 𝓝 t, ‖F s (X s) - F s (Xb s)‖ ≤ L * ‖X s - Xb s‖) :
    ∀ᶠ s in 𝓝 t, ‖F s (X s) - F t (X t)‖ ≤ (L * (1 + H) + 1 + D) * ‖s - t‖ := by
  filter_upwards [hLip, adiff_eventually_increment (hX.sub hXb), adiff_eventually_increment hF]
    with s hls hx hfs
  change ‖X s - Xb s - (X t - Xb t)‖ ≤ (1 + ‖X' - Xb'‖) * ‖s - t‖ at hx
  rw [hbase, sub_self, sub_zero] at hx
  rw [hbase]
  calc
    _ ≤ ‖F s (X s) - F s (Xb s)‖ + ‖F s (Xb s) - F t (Xb t)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * ((1 + H) * ‖s - t‖) + (1 + D) * ‖s - t‖ :=
      add_le_add (hls.trans (mul_le_mul_of_nonneg_left
        (hx.trans (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))) hL))
        (hfs.trans (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)))
    _ = _ := by ring
/-- Derivative of the whole smooth majorant row at a transported configuration. -/
private theorem adiff_bPlusRow_transport {ω : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    (g : ℝ → Phase → ℝ) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    {Cb ε m : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Z : Config N) :
    let c := shiftCtx ω χ g f φ
    ∃ B' : Fin N → ℝ,
      HasDerivAt (fun s i => c.bPlusRow Cb ε m s (fun j => φ s t (Z j)) i) B' t ∧
        ‖B'‖ ≤ 2 * Cb / ε ^ 2 := by
  let c := shiftCtx ω χ g f φ
  let B : Pos → ℝ := fun R => χ (‖R‖ / (4 * m)) * (ε ^ 2 + ‖R‖ ^ 2)⁻¹
  let D (i j : Fin N) := (Cb / N) * (B ((Z i).1 - (Z j).1) - B (c.relPos t (-m) (Z i) (Z j)))
  let B' (i : Fin N) := ∑ j ∈ Finset.univ.erase i, D i j
  refine ⟨B', ?_, ?_⟩
  · apply hasDerivAt_pi.2
    intro i
    change HasDerivAt (fun s => ∑ j ∈ Finset.univ.erase i,
      c.bPlusPair Cb ε N m s (φ s t (Z i)) (φ s t (Z j))) (B' i) t
    apply HasDerivAt.fun_sum
    intro j _
    have hh := adiff_bPlus_transport hχ g hf hφ Cb hε N (m := m) t (Z i) (Z j)
    change HasDerivAt (fun h => c.bPlusPair Cb ε N m (t+h) (φ (t+h) t (Z i)) (φ (t+h) t (Z j))) (D i j) 0 at hh
    have hh' : HasDerivAt (fun h => c.bPlusPair Cb ε N m (t+h) (φ (t+h) t (Z i)) (φ (t+h) t (Z j)))
        (D i j) (t - t) := by simpa only [sub_self] using hh
    simpa only [show ∀ s : ℝ, t + (s - t) = s from fun s => by ring] using (hh'.comp_sub_const t t)
  · have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hB (x : Pos) : |B x| ≤ (ε ^ 2)⁻¹ := by
      have hh := hχ.mem_Icc_fixedCore (‖x‖ / (4 * m))
      change |χ (‖x‖ / (4 * m)) * (ε ^ 2 + ‖x‖ ^ 2)⁻¹| ≤ _
      rw [abs_mul, abs_of_nonneg hh.1, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (by positivity) hh.2).trans
        (inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
    have hD (i j : Fin N) : |D i j| ≤ Cb / N * (2 * (ε ^ 2)⁻¹) := by
      change |(Cb / N) * (B _ - B _)| ≤ _
      rw [abs_mul, abs_of_nonneg (div_nonneg hCb hn.le)]
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hCb hn.le)
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add (hB _) (hB _))
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change ‖∑ j ∈ Finset.univ.erase i, D i j‖ ≤ _
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, Cb / (N : ℝ) * (2 * (ε ^ 2)⁻¹) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [Real.norm_eq_abs]; exact hD i j)
      _ = ((Finset.univ.erase i).card : ℝ) * (Cb / N * (2 * (ε ^ 2)⁻¹)) := by simp
      _ ≤ (N : ℝ) * (Cb / N * (2 * (ε ^ 2)⁻¹)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))) (by positivity)
      _ = _ := by field_simp [hn.ne', hε.ne']
/-- Uniform derivative of the (d)-rows on the Vlasov characteristic path. -/
private theorem adiff_dRow_transport {ω : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    (g : ℝ → Phase → ℝ) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    {Kε : Pos → Pos} {ε C₀ m B : ℝ} (hK : IsCutoffKernel ω ε C₀ Kε)
    (hm : 0 < m) (hB : 0 ≤ B) (hKb : ∀ x, ‖(shiftCtx ω χ g f φ).shiftK Kε m x‖ ≤ B)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Z : Config N) :
    let c := shiftCtx ω χ g f φ
    ∃ D' : Fin N → Pos,
      HasDerivAt (fun s i => velocityShift c Kε m s (fun j => φ s t (Z j)) i) D' t ∧
        ‖D'‖ ≤ 2 * B := by
  let c := shiftCtx ω χ g f φ
  let D (i j : Fin N) := -((N : ℝ)⁻¹ • c.shiftK Kε m ((Z i).1 - (Z j).1)) +
    c.aPair Kε N m t (Z i) (Z j)
  let D' (i : Fin N) := ∑ j ∈ Finset.univ.erase i, D i j
  refine ⟨D', ?_, ?_⟩
  · apply hasDerivAt_pi.2
    intro i
    change HasDerivAt (fun s => ∑ j ∈ Finset.univ.erase i,
      c.dPair Kε N m s (φ s t (Z i)) (φ s t (Z j))) (D' i) t
    apply HasDerivAt.fun_sum
    intro j _
    have hh := dPair_transport hχ g hf hφ hK N hm t (Z i) (Z j)
    change HasDerivAt (fun h => c.dPair Kε N m (t+h) (φ (t+h) t (Z i)) (φ (t+h) t (Z j))) (D i j) 0 at hh
    have hh' : HasDerivAt (fun h => c.dPair Kε N m (t+h) (φ (t+h) t (Z i)) (φ (t+h) t (Z j)))
        (D i j) (t - t) := by simpa only [sub_self] using hh
    simpa only [show ∀ s : ℝ, t + (s - t) = s from fun s => by ring] using (hh'.comp_sub_const t t)
  · have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hD (i j : Fin N) : ‖D i j‖ ≤ (N : ℝ)⁻¹ * (2 * B) := by
      have ha : ‖c.aPair Kε N m t (Z i) (Z j)‖ ≤ (N : ℝ)⁻¹ * B := by
        unfold AvgCtx.aPair
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have hh := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := m) (C := B) (fun s _ => hKb (c.relPos t (-s) (Z i) (Z j)))
        rw [sub_zero, abs_of_pos hm] at hh
        calc
          _ ≤ ((N : ℝ) * m)⁻¹ * (B * m) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by field_simp [hn.ne', hm.ne']
      have hk : ‖-((N : ℝ)⁻¹ • c.shiftK Kε m ((Z i).1 - (Z j).1))‖ ≤ (N : ℝ)⁻¹ * B := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hKb _) (by positivity)
      exact ((norm_add_le _ _).trans (add_le_add hk ha)).trans (le_of_eq (by ring))
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    change ‖∑ j ∈ Finset.univ.erase i, D i j‖ ≤ _
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ * (2 * B) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hD i j)
      _ = ((Finset.univ.erase i).card : ℝ) * ((N : ℝ)⁻¹ * (2 * B)) := by simp
      _ ≤ (N : ℝ) * ((N : ℝ)⁻¹ * (2 * B)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))) (by positivity)
      _ = _ := by field_simp [hn.ne']
/-- For co-moving coordinates, moving cutoff-row parameters are estimated by the unshifted
force defect and the actual velocity displacement, without any bound on absolute velocities. -/
theorem adiff_physical_increments {ω : ℝ} {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    (g : ℝ → Phase → ℝ) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    {Kε : Pos → Pos} {ε C₀ m B Cb : ℝ} (hK : IsCutoffKernel ω ε C₀ Kε)
    (hm : 0 < m) (hε : 0 < ε) (hCb : 0 ≤ Cb) (hB : 0 ≤ B)
    (hKb : ∀ x, ‖(shiftCtx ω χ g f φ).shiftK Kε m x‖ ≤ B)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (X : ℝ → Config N) (Y : Config N)
    (hX : HasDerivAt X (particleField Kε (X t)) t) (hpos : ∀ i, (Y i).1 = (X t i).1)
    {U Δ LB LD : ℝ} (hU : 0 ≤ U) (hΔ : 0 ≤ Δ) (hLB : 0 ≤ LB) (hLD : 0 ≤ LD)
    (hforce : ∀ i, ‖particleForce Kε (X t) i - selfField ω f t (X t i).1‖ ≤ U)
    (hvel : ∀ i, ‖(X t i).2 - (Y i).2‖ ≤ Δ)
    (hLipB : ∀ᶠ s in 𝓝 t, ∀ Z W : Config N,
      ‖(fun i => (shiftCtx ω χ g f φ).bPlusRow Cb ε m s Z i) -
       (fun i => (shiftCtx ω χ g f φ).bPlusRow Cb ε m s W i)‖ ≤ LB * ‖Z-W‖)
    (hLipD : ∀ᶠ s in 𝓝 t, ∀ Z W : Config N,
      ‖(fun i => velocityShift (shiftCtx ω χ g f φ) Kε m s Z i) -
       (fun i => velocityShift (shiftCtx ω χ g f φ) Kε m s W i)‖ ≤ LD * ‖Z-W‖) :
    let c := shiftCtx ω χ g f φ
    (∀ᶠ s in 𝓝 t, ‖(fun i => c.bPlusRow Cb ε m s (X s) i) -
       (fun i => c.bPlusRow Cb ε m t (X t) i)‖ ≤ (LB * (1 + U) + 1 + 2 * Cb / ε ^ 2) * ‖s-t‖) ∧
    (∀ᶠ s in 𝓝 t, ‖(fun i => velocityShift c Kε m s (fun j => ((X s j).1, (φ s t (Y j)).2)) i) -
       (fun i => velocityShift c Kε m t Y i)‖ ≤ (LD * (1 + Δ) + 1 + 2 * B) * ‖s-t‖) := by
  let c := shiftCtx ω χ g f φ
  let Xb : ℝ → Config N := fun s i => φ s t (X t i)
  let Yb : ℝ → Config N := fun s i => φ s t (Y i)
  let H : ℝ → Config N := fun s i => ((X s i).1, (φ s t (Y i)).2)
  let FX : Config N := fun i => ((X t i).2, selfField ω f t (X t i).1)
  let FY : Config N := fun i => ((Y i).2, selfField ω f t (Y i).1)
  let FH : Config N := fun i => ((X t i).2, selfField ω f t (Y i).1)
  have hXb : HasDerivAt Xb FX t := hasDerivAt_pi.2 fun i => by
    simpa only [Xb, FX, hφ.self] using hφ.deriv t (X t i) t
  have hYb : HasDerivAt Yb FY t := hasDerivAt_pi.2 fun i => by
    simpa only [Yb, FY, hφ.self] using hφ.deriv t (Y i) t
  have hHb : HasDerivAt H FH t := hasDerivAt_pi.2 fun i => by
    have hh := hasDerivAt_pi.1 hX i
    have hh' := hasDerivAt_pi.1 hYb i
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := X t i)).comp_hasDerivAt t hh).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := Yb t i)).comp_hasDerivAt t hh')
  have eX : X t = Xb t := by funext i; exact (hφ.self t (X t i)).symm
  have eY : Yb t = Y := by funext i; exact hφ.self t (Y i)
  have eH : H t = Yb t := by
    rw [eY]
    funext i
    change ((X t i).1, (φ t t (Y i)).2) = Y i
    rw [hφ.self, ← hpos i]
  have hFX : ‖particleField Kε (X t) - FX‖ ≤ U := by
    apply (pi_norm_le_iff_of_nonneg hU).2
    intro i
    change ‖((X t i).2 - (X t i).2, particleForce Kε (X t) i - selfField ω f t (X t i).1)‖ ≤ U
    rw [sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact hforce i
  have hFY : ‖FH - FY‖ ≤ Δ := by
    apply (pi_norm_le_iff_of_nonneg hΔ).2
    intro i
    change ‖((X t i).2 - (Y i).2, selfField ω f t (Y i).1 - selfField ω f t (Y i).1)‖ ≤ Δ
    rw [sub_self, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact hvel i
  obtain ⟨B', hB', hB'bd⟩ := adiff_bPlusRow_transport hχ g hf hφ hCb hε (m := m) hN t (X t)
  obtain ⟨D', hD', hD'bd⟩ := adiff_dRow_transport hχ g hf hφ hK hm hB hKb hN t Y
  have hb := adiff_comoving_increment (fun s Z i => c.bPlusRow Cb ε m s Z i)
    hX hXb eX hFX hB' hB'bd hLB (hLipB.mono fun s hs => hs (X s) (Xb s))
  have hd := adiff_comoving_increment (fun s Z i => velocityShift c Kε m s Z i)
    hHb hYb eH hFY hD' hD'bd hLD (hLipD.mono fun s hs => hs (H s) (Yb s))
  exact ⟨hb, by simpa only [H, eH, eY] using hd⟩
/-- A quantitative shifted acceleration bound across the whole cutoff, expressed in
fixed-time spatial Lipschitz constants and the sizes of the kernel and unshifted force defect. -/
theorem adiff_eVel_quantitative (e : PairEnv) {N : ℕ} (X Y : ℝ → Config N)
    {t T : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (hN : 1 ≤ N)
    (hf : IsClassicalVPSolution e.ω e.f) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hχ : IsCutoffProfile e.χ) (hX : HasDerivAt X (particleField e.Kε (X t)) t)
    (hY : DifferentiableAt ℝ Y t)
    {m ε cc Cb c₁ K₂ C₀ B U Δ LB LD M D : ℝ}
    (hm : 0 < m) (hε : 0 < ε) (hcc : 0 < cc)
    (hCb : 0 ≤ Cb) (hK₂ : 0 ≤ K₂) (hθ : cc * (K₂ + 1) ≤ 1 / 8) (hc₁ : c₁ ≤ 1 / 64)
    (hK : IsCutoffKernel e.ω ε C₀ e.Kε) (hB : 0 ≤ B)
    (hKb : ∀ x, ‖e.sctx.shiftK e.Kε m x‖ ≤ B)
    (hU : 0 ≤ U) (hΔ : 0 ≤ Δ) (hLB : 0 ≤ LB) (hLD : 0 ≤ LD) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hMl : ∀ a b, |e.χ a - e.χ b| ≤ M * |a - b|)
    (hforce : ∀ i, ‖particleForce e.Kε (X t) i - selfField e.ω e.f t (X t i).1‖ ≤ U)
    (hvel : ∀ i, ‖(X t i).2 - (Y t i).2‖ ≤ Δ)
    (hbound : ‖fun i => velocityShift e.sctx e.Kε m t (Y t) i‖ ≤ D)
    (hLipB : ∀ᶠ s in 𝓝 t, ∀ Z W : Config N,
      ‖(fun i => e.sctx.bPlusRow Cb ε m s Z i) -
       (fun i => e.sctx.bPlusRow Cb ε m s W i)‖ ≤ LB * ‖Z-W‖)
    (hLipD : ∀ᶠ s in 𝓝 t, ∀ Z W : Config N,
      ‖(fun i => velocityShift e.sctx e.Kε m s Z i) -
       (fun i => velocityShift e.sctx e.Kε m s W i)‖ ≤ LD * ‖Z-W‖)
    (H₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v₁ v₁' v₂ v₂' : Pos,
      ‖v₁ - z.2‖ ≤ ε / (32 * m) → ‖v₁' - z'.2‖ ≤ ε / (32 * m) →
      ‖v₂ - z.2‖ ≤ ε / (32 * m) → ‖v₂' - z'.2‖ ≤ ε / (32 * m) →
      ‖e.sctx.dPair e.Kε N m t (z.1, v₁) (z'.1, v₁') - e.sctx.dPair e.Kε N m t (z.1, v₂) (z'.1, v₂')‖ ≤
        K₂ * (m / ε) * e.sctx.bPlusPair Cb ε N m t z z' * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖))
    (hshift : ∀ s ∈ Icc (0 : ℝ) T,
      (∀ i, ‖(Y s i).2 - (X s i).2‖ ≤ c₁ * ε / m) ∧
        IsVelocityChange e.sctx e.Kε Cb ε cc m s (X s) (Y s)) :
    let A := (M * m / (cc * ε)) * (LB * (1 + U) + 1 + 2 * Cb / ε ^ 2)
    let L := LD * (1 + Δ) + 1 + 2 * B
    ∀ i, ‖e.eVelPath Y t i‖ ≤ 2 * (1 + U + A * D + L) := by
  let A := (M * m / (cc * ε)) * (LB * (1 + U) + 1 + 2 * Cb / ε ^ 2)
  let L := LD * (1 + Δ) + 1 + 2 * B
  have hinit := (hshift t (Ioo_subset_Icc_self ht)).2
  obtain ⟨hb, hd⟩ := adiff_physical_increments hχ e.g hf hchar hK hm hε hCb hB hKb hN t X (Y t)
    hX (fun i => (hinit i).1) hU hΔ hLB hLD hforce hvel hLipB hLipD
  have hA : ∀ᶠ s in 𝓝 t,
      |shiftCutoff e.sctx Cb ε cc m s (X s) - shiftCutoff e.sctx Cb ε cc m t (X t)| ≤ A * ‖s - t‖ := by
    filter_upwards [hb] with s hs
    have hh := adiff_shiftCutoff_lip_rows e.sctx hN Cb hε hcc hm.le hM hMl s t (X s) (X t)
    exact hh.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans (le_of_eq (by dsimp [A]; ring)))
  have hP := adiff_cutoff_param_bound e X Y hchar hχ hinit hX hforce hU hD hbound hA hd
  have hLK : 0 ≤ 1 + U + A * D + L := by dsimp [A,L]; positivity
  exact adiff_eVel_of_cutoff_defect e X Y ht hchar hχ hX.continuousAt hY hLK
    hm hε hcc hCb hK₂ hθ hc₁ H₂ hshift hP

/-- Compare the actual shifted path to the Vlasov characteristic through its base
point. The relevant speed is the defect, not the absolute velocity. -/
theorem adiff_shifted_path_increment (e : PairEnv) {N : ℕ} (X Y : ℝ → Config N)
    {t : ℝ} (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hX : HasDerivAt X (particleField e.Kε (X t)) t)
    (hY : DifferentiableAt ℝ Y t) (hpos : ∀ᶠ s in 𝓝 t, ∀ i, (Y s i).1 = (X s i).1)
    {H : ℝ} (hH : 0 ≤ H) (hv : ∀ i, ‖(X t i).2 - (Y t i).2‖ ≤ H)
    (ha : ∀ i, ‖e.eVelPath Y t i‖ ≤ H) :
    ∀ᶠ s in 𝓝 t, ‖Y s - (fun i => e.φ s t (Y t i))‖ ≤ (1 + H) * ‖s - t‖ := by
  let Yb : ℝ → Config N := fun s i => e.φ s t (Y t i)
  let FY : Config N := fun i => ((Y t i).2, selfField e.ω e.f t (Y t i).1)
  have heq : Yb t = Y t := by funext i; exact hchar.self t (Y t i)
  have hYb : HasDerivAt Yb FY t := hasDerivAt_pi.2 fun i => by
    simpa only [Yb, FY, hchar.self] using hchar.deriv t (Y t i) t
  have hd : ‖deriv Y t - FY‖ ≤ H := by
    apply (pi_norm_le_iff_of_nonneg hH).2
    intro i
    have hYi := hasDerivAt_pi.1 hY.hasDerivAt i
    have hXi := hasDerivAt_pi.1 hX i
    have hp : (deriv Y t i).1 = (X t i).2 := by
      have hh := ((hasFDerivAt_fst (𝕜 := ℝ) (p := Y t i)).comp_hasDerivAt t hYi)
      have hh' := ((hasFDerivAt_fst (𝕜 := ℝ) (p := X t i)).comp_hasDerivAt t hXi)
      exact hh.unique (hh'.congr_of_eventuallyEq (hpos.mono fun s hs => hs i))
    have hvel : deriv (fun s => (Y s i).2) t = (deriv Y t i).2 :=
      (taylor_hasDerivAt_snd hYi).deriv
    change ‖((deriv Y t i).1 - (Y t i).2,
      (deriv Y t i).2 - selfField e.ω e.f t (Y t i).1)‖ ≤ H
    rw [Prod.norm_def, max_le_iff, hp, ← hvel]
    exact ⟨hv i, ha i⟩
  filter_upwards [adiff_eventually_increment (hY.hasDerivAt.sub hYb)] with s hs
  change ‖Y s - Yb s - (Y t - Yb t)‖ ≤ (1 + ‖deriv Y t - FY‖) * ‖s-t‖ at hs
  rw [heq, sub_self, sub_zero] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _))

/-- Control the derivative of a difference of two corrections using only their increments.
Neither correction is required to be differentiable, in particular at a cutoff transition. -/
theorem adiff_q_of_increments {P Q : ℝ → ℝ} {t q A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : HasDerivAt (fun s => P s - Q s) q t)
    (hP : ∀ᶠ s in 𝓝 t, ‖P s - P t‖ ≤ A * ‖s-t‖)
    (hQ : ∀ᶠ s in 𝓝 t, ‖Q s - Q t‖ ≤ B * ‖s-t‖) : |q| ≤ A + B := by
  have hnear : ∀ᶠ s in 𝓝 t,
      ‖(P s - Q s) - (P t - Q t)‖ ≤ (A + B) * ‖s-t‖ := by
    filter_upwards [hP, hQ] with s hp hq'
    calc
      _ = ‖(P s - P t) - (Q s - Q t)‖ := by congr 1; ring
      _ ≤ ‖P s - P t‖ + ‖Q s - Q t‖ := norm_sub_le _ _
      _ ≤ A * ‖s-t‖ + B * ‖s-t‖ := add_le_add hp hq'
      _ = _ := by ring
  simpa only [hq.deriv, Real.norm_eq_abs] using
    (norm_deriv_le_of_lip' (add_nonneg hA hB) (f := fun s => P s - Q s) hnear)

/-- Product increments need only a bound on the first factor at the moving point
and the second factor at the base point. -/
private theorem adiff_mul_increment (a b c d : ℝ) :
    ‖a * b - c * d‖ ≤ ‖a‖ * ‖b-d‖ + ‖a-c‖ * ‖d‖ := by
  calc
    _ = ‖a * (b-d) + (a-c) * d‖ := by congr 1; ring
    _ ≤ _ := by simpa only [norm_mul] using norm_add_le (a * (b-d)) ((a-c) * d)

/-- Assemble the increment of the weighted pair correction from uniform weight and
primitive increments, allowing nondifferentiability of the individual summands. -/
theorem adiff_P0_increment (e : PairEnv) {N : ℕ} (Y : ℝ → Config N) {t W P L : ℝ}
    (hW : 0 ≤ W) (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hw : ∀ᶠ s in 𝓝 t, ∀ i, e.weight N s (Y s) i ∈ Icc (0 : ℝ) 1)
    (hdw : ∀ᶠ s in 𝓝 t, ∀ i, ‖e.weight N s (Y s) i - e.weight N t (Y t) i‖ ≤ W * ‖s-t‖)
    (hp : ∀ l ∈ ({tauLong e.β e.κ N, mLong e.β e.κ N} : Set ℝ), ∀ i j,
      ‖e.primP N l t (Y t i) (Y t j)‖ ≤ P)
    (hdp : ∀ᶠ s in 𝓝 t, ∀ l ∈ ({tauLong e.β e.κ N, mLong e.β e.κ N} : Set ℝ), ∀ i j,
      ‖e.primP N l s (Y s i) (Y s j) - e.primP N l t (Y t i) (Y t j)‖ ≤ L * ‖s-t‖) :
    ∀ᶠ s in 𝓝 t, ‖e.P0 N s (Y s) - e.P0 N t (Y t)‖ ≤
      ((N : ℝ)^2 * (2 * L + 4 * W * P)) * ‖s-t‖ := by
  have hw₀ := hw.self_of_nhds
  filter_upwards [hw, hdw, hdp] with s hws hdws hdps
  let k := (2 * L + 4 * W * P) * ‖s-t‖
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let F (u : ℝ) (i j : Fin N) :=
    e.weight N u (Y u) i * e.weight N u (Y u) j *
      e.primP N (tauLong e.β e.κ N) u (Y u i) (Y u j) +
    (1 - e.weight N u (Y u) i * e.weight N u (Y u) j) *
      e.primP N (mLong e.β e.κ N) u (Y u i) (Y u j)
  have hb (i j : Fin N) : ‖F s i j - F t i j‖ ≤ k := by
    let a := e.weight N s (Y s) i * e.weight N s (Y s) j
    let b := e.weight N t (Y t) i * e.weight N t (Y t) j
    have ha0 : 0 ≤ a := mul_nonneg (hws i).1 (hws j).1
    have ha1 : a ≤ 1 := by
      exact (mul_le_mul (hws i).2 (hws j).2 (hws j).1 zero_le_one).trans_eq (one_mul _)
    have hna : ‖a‖ ≤ 1 := by rwa [Real.norm_of_nonneg ha0]
    have hnac : ‖1-a‖ ≤ 1 := by rw [Real.norm_of_nonneg (sub_nonneg.2 ha1)]; linarith
    have hdiff : ‖a-b‖ ≤ 2 * W * ‖s-t‖ := by
      have hi : ‖e.weight N s (Y s) i‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hws i).1]
        exact (hws i).2
      have hj : ‖e.weight N t (Y t) j‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (hw₀ j).1]
        exact (hw₀ j).2
      refine (adiff_mul_increment _ _ _ _).trans ?_
      calc
        _ ≤ 1 * (W * ‖s-t‖) + (W * ‖s-t‖) * 1 := by
          exact add_le_add (mul_le_mul hi (hdws j) (norm_nonneg _) zero_le_one)
            (mul_le_mul (hdws i) hj (norm_nonneg _) (by positivity))
        _ = _ := by ring
    have hdiffc : ‖(1-a)-(1-b)‖ ≤ 2 * W * ‖s-t‖ := by
      rw [show (1-a)-(1-b) = -(a-b) by ring, norm_neg]
      exact hdiff
    have hh (u : ℝ) {v v' : ℝ} (hu : u ∈ ({tauLong e.β e.κ N, mLong e.β e.κ N} : Set ℝ))
        (hv : ‖v‖ ≤ 1) (hvv' : ‖v-v'‖ ≤ 2 * W * ‖s-t‖) :
        ‖v * e.primP N u s (Y s i) (Y s j) - v' * e.primP N u t (Y t i) (Y t j)‖ ≤
          1 * (L * ‖s-t‖) + (2 * W * ‖s-t‖) * P := by
      exact (adiff_mul_increment _ _ _ _).trans
        (add_le_add (mul_le_mul hv (hdps u hu i j) (norm_nonneg _) zero_le_one)
          (mul_le_mul hvv' (hp u hu i j) (norm_nonneg _) (by positivity)))
    change ‖a * _ + (1-a) * _ - (b * _ + (1-b) * _)‖ ≤ k
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add (hh _ (by simp) hna hdiff)
      (hh _ (by simp) hnac hdiffc)).trans_eq ?_)
    dsimp [k]
    ring
  change ‖(∑ i, ∑ j ∈ Finset.Ioi i, F s i j) -
    (∑ i, ∑ j ∈ Finset.Ioi i, F t i j)‖ ≤ _
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin N, (N : ℝ) * k := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      calc
        _ ≤ ∑ j ∈ Finset.Ioi i, k := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb i j)
        _ = ((Finset.Ioi i).card : ℝ) * k := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast ((Finset.card_le_card (Finset.subset_univ _)).trans (by simp))) hk
    _ = _ := by simp; dsimp [k]; ring

set_option maxHeartbeats 800000 in
/-- Uniform fixed-time bounds for the two primitives and the first-variable gradients.
The time-independent constants apply on either of the two averaging windows. -/
theorem adiff_primitive_bounds (e : PairEnv) {N : ℕ} {l t B L C : ℝ} (hl : 0 < l)
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hU : ∀ a b, ContinuousOn (fun s => e.ctx.Ukernel (e.Ktau N) (t+s)
      (e.φ (t+s) t a) (e.φ (t+s) t b)) (uIcc 0 l))
    (hbound : ∀ s ∈ Icc 0 l, ∀ a b, ‖e.ctx.Ukernel (e.Ktau N) (t+s) a b‖ ≤ B)
    (hlip : ∀ s ∈ Icc 0 l, ∀ a b a' b',
      ‖e.ctx.Ukernel (e.Ktau N) (t+s) a b - e.ctx.Ukernel (e.Ktau N) (t+s) a' b'‖ ≤
        L * (‖a-a'‖ + ‖b-b'‖))
    (hflow : ∀ s ∈ Icc 0 l, ∀ a a', ‖e.φ (t+s) t a - e.φ (t+s) t a'‖ ≤ C * ‖a-a'‖) :
    (∀ a b, ‖e.primP N l t a b‖ ≤ (N : ℝ)⁻¹ * (B*l)) ∧
    (∀ a b, ‖e.primB N l t a b‖ ≤ ((N : ℝ)*l)⁻¹ * (B*l)) ∧
    (∀ a b a' b', ‖e.primP N l t a b - e.primP N l t a' b'‖ ≤
      ((N : ℝ)⁻¹ * (L*C*l)) * (‖a-a'‖ + ‖b-b'‖)) ∧
    (∀ a b, ‖e.hP N l t a b‖ ≤ (N : ℝ)⁻¹ * (L*C*l) ∧
      ‖e.gP N l t a b‖ ≤ (N : ℝ)⁻¹ * (L*C*l)) := by
  let U (a b : Phase) (s : ℝ) := e.ctx.Ukernel (e.Ktau N) (t+s)
    (e.φ (t+s) t a) (e.φ (t+s) t b)
  let F (a b : Phase) (s : ℝ) := (1-s/l) * U a b s
  have hw (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) l) : 0 ≤ 1-s/l ∧ 1-s/l ≤ 1 := by
    rw [uIoc_of_le hl.le] at hs
    exact ⟨sub_nonneg.2 ((div_le_one hl).2 hs.2), sub_le_self _ (div_nonneg hs.1.le hl.le)⟩
  have hI (a b : Phase) : IntervalIntegrable (F a b) volume 0 l :=
    (((continuous_const.sub (continuous_id.div_const l)).continuousOn).mul (hU a b)).intervalIntegrable
  have hr (a b : Phase) : e.primP N l t a b = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, F a b s := rfl
  have hrB (a b : Phase) : e.primB N l t a b = ((N : ℝ)*l)⁻¹ * ∫ s in (0 : ℝ)..l, U a b s := rfl
  have hn : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hnorm (a b : Phase) (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) l) : ‖U a b s‖ ≤ B := by
    rw [uIoc_of_le hl.le] at hs
    exact hbound s ⟨hs.1.le, hs.2⟩ _ _
  have hLF (a b a' b' : Phase) :
      ‖e.primP N l t a b - e.primP N l t a' b'‖ ≤
        ((N : ℝ)⁻¹ * (L*C*l)) * (‖a-a'‖ + ‖b-b'‖) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := l) (f := fun s => F a b s - F a' b' s)
      (C := L * C * (‖a-a'‖ + ‖b-b'‖)) fun s hs => by
        have hsw := hw s hs
        rw [uIoc_of_le hl.le] at hs
        have hs' : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
        dsimp only [F]
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg hsw.1]
        calc
          _ ≤ 1 * ‖U a b s - U a' b' s‖ := mul_le_mul_of_nonneg_right hsw.2 (norm_nonneg _)
          _ ≤ L * (C * ‖a-a'‖ + C * ‖b-b'‖) := by
            rw [one_mul]
            exact (hlip s hs' _ _ _ _).trans (mul_le_mul_of_nonneg_left
              (add_le_add (hflow s hs' a a') (hflow s hs' b b')) hL)
          _ = _ := by ring
    rw [hr, hr, ← mul_sub, ← intervalIntegral.integral_sub (hI a b) (hI a' b'),
      norm_mul, Real.norm_of_nonneg hn]
    rw [sub_zero, abs_of_pos hl] at hh
    exact (mul_le_mul_of_nonneg_left hh hn).trans_eq (by ring)
  refine ⟨?_, ?_, hLF, ?_⟩
  · intro a b
    rw [hr, norm_mul, Real.norm_of_nonneg hn]
    apply mul_le_mul_of_nonneg_left _ hn
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := l) (f := F a b) (C := B) fun s hs => by
        dsimp only [F]
        rw [norm_mul, Real.norm_of_nonneg (hw s hs).1]
        exact (mul_le_mul_of_nonneg_right (hw s hs).2 (norm_nonneg _)).trans
          (by simpa only [one_mul] using hnorm a b s hs)
    simpa only [sub_zero, abs_of_pos hl] using hh
  · intro a b
    rw [hrB, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((N : ℝ)*l)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [sub_zero, abs_of_pos hl] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (hnorm a b))
  · intro a b
    have hc : 0 ≤ (N : ℝ)⁻¹ * (L*C*l) := by positivity
    constructor
    · unfold PairEnv.hP gradX
      refine norm_gradient_le_of_lip hc (Eventually.of_forall fun x => ?_)
      have hh := hLF (x,a.2) b a b
      rw [show (x,a.2)-a = (x-a.1,0) from Prod.ext rfl (sub_self _), sub_self,
        norm_zero, add_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at hh
      exact hh
    · unfold PairEnv.gP gradV
      refine norm_gradient_le_of_lip hc (Eventually.of_forall fun v => ?_)
      have hh := hLF (a.1,v) b a b
      rw [show (a.1,v)-a = (0,v-a.2) from Prod.ext (sub_self _) rfl, sub_self,
        norm_zero, add_zero, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at hh
      exact hh

/-- Uniform increment of the triangular primitive on the actual shifted path:
translate the characteristic integral, then compare at the same time. -/
theorem adiff_primitive_path_increment (e : PairEnv) {N : ℕ} (Y : ℝ → Config N)
    {t l H L B : ℝ} (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) (hl : 0 < l)
    (hL : 0 ≤ L)
    (hY : ∀ᶠ s in 𝓝 t, ‖Y s - (fun i => e.φ s t (Y t i))‖ ≤ (1+H) * ‖s-t‖)
    (hLip : ∀ᶠ s in 𝓝 t, ∀ a b a' b',
      ‖e.primP N l s a b - e.primP N l s a' b'‖ ≤ L * (‖a-a'‖ + ‖b-b'‖))
    (hU : ∀ i j : Fin N, ∃ δ > 0, ContinuousOn
      (fun u => e.ctx.Ukernel (e.Ktau N) u (e.φ u t (Y t i)) (e.φ u t (Y t j)))
      (Ioo (t-δ) (t+l+δ)))
    (hB : ∀ i j, ‖-(e.ctx.Ukernel (e.Ktau N) t (Y t i) (Y t j)) / (N : ℝ) +
      e.primB N l t (Y t i) (Y t j)‖ ≤ B) :
    ∀ᶠ s in 𝓝 t, ∀ i j, ‖e.primP N l s (Y s i) (Y s j) -
      e.primP N l t (Y t i) (Y t j)‖ ≤ (2 * L * (1+H) + 1+B) * ‖s-t‖ := by
  let Yb : ℝ → Config N := fun s i => e.φ s t (Y t i)
  have heq : Yb t = Y t := by funext i; exact hchar.self t (Y t i)
  have href : ∀ i j : Fin N, ∀ᶠ s in 𝓝 t, ‖e.primP N l s (Yb s i) (Yb s j) -
      e.primP N l t (Y t i) (Y t j)‖ ≤ (1+B) * ‖s-t‖ := by
    intro i j
    let v := -(e.ctx.Ukernel (e.Ktau N) t (Y t i) (Y t j)) / (N : ℝ) +
      e.primB N l t (Y t i) (Y t j)
    have hh := e.comm_primP_leibniz N hsol hchar l hl t (Y t i) (Y t j) (hU i j)
    have hh' : HasDerivAt
        (fun h => e.primP N l (t+h) (Yb (t+h) i) (Yb (t+h) j)) v (t-t) := by
      simpa only [sub_self] using hh
    have hD : HasDerivAt (fun s => e.primP N l s (Yb s i) (Yb s j)) v t := by
      simpa only [show ∀ s : ℝ, t+(s-t)=s from fun s => by ring] using hh'.comp_sub_const t t
    filter_upwards [adiff_eventually_increment hD] with s hs
    rw [heq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (add_le_add_right (hB i j) 1) (norm_nonneg _))
  have href' : ∀ᶠ s in 𝓝 t, ∀ i j : Fin N, ‖e.primP N l s (Yb s i) (Yb s j) -
      e.primP N l t (Y t i) (Y t j)‖ ≤ (1+B) * ‖s-t‖ :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => href i j
  filter_upwards [hY, hLip, href'] with s hs hls hbs i j
  calc
    _ ≤ ‖e.primP N l s (Y s i) (Y s j) - e.primP N l s (Yb s i) (Yb s j)‖ +
      ‖e.primP N l s (Yb s i) (Yb s j) - e.primP N l t (Y t i) (Y t j)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * (‖Y s i-Yb s i‖ + ‖Y s j-Yb s j‖) + (1+B) * ‖s-t‖ :=
      add_le_add (hls _ _ _ _) (hbs i j)
    _ ≤ L * (((1+H)*‖s-t‖) + ((1+H)*‖s-t‖)) + (1+B) * ‖s-t‖ :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add ((norm_le_pi_norm (Y s-Yb s) i).trans hs)
          ((norm_le_pi_norm (Y s-Yb s) j).trans hs)) hL) (le_refl _)
    _ = _ := by ring

/-- Uniform fixed-time estimates for the two rows that enter the soft-cutoff
contraction. The flow hypothesis is spatial only and independent of all velocities. -/
theorem adiff_shift_rows_uniform (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    {Cb ε m M B K F : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (hm : 0 < m)
    (hχ : IsCutoffProfile e.χ) (hM : 0 ≤ M) (hMl : ∀ a b, |e.χ a-e.χ b| ≤ M* |a-b|)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hKb : ∀ x, ‖e.sctx.shiftK e.Kε m x‖ ≤ B)
    (hKL : ∀ x y, ‖e.sctx.shiftK e.Kε m x - e.sctx.shiftK e.Kε m y‖ ≤ K * ‖x-y‖)
    (hcont : ∀ z, Continuous fun s : ℝ => e.sctx.pathAt t (-s) z)
    (hflow : ∀ s ∈ Icc 0 m, ∀ z y,
      ‖e.sctx.pathAt t (-s) z - e.sctx.pathAt t (-s) y‖ ≤ F * ‖z-y‖) :
    let LB := 2 * Cb * m * (M / (4*m) * (ε^2)⁻¹ + (ε^3)⁻¹) * F
    let LD := 2 * m * K * F
    (∀ Z W : Config N, ‖(fun i => e.sctx.bPlusRow Cb ε m t Z i) -
      (fun i => e.sctx.bPlusRow Cb ε m t W i)‖ ≤ LB * ‖Z-W‖) ∧
    (∀ Z W : Config N, ‖(fun i => velocityShift e.sctx e.Kε m t Z i) -
      (fun i => velocityShift e.sctx e.Kε m t W i)‖ ≤ LD * ‖Z-W‖) ∧
    ∀ Z : Config N, ‖fun i => velocityShift e.sctx e.Kε m t Z i‖ ≤ m * B := by
  let Q : Pos → ℝ := fun x => e.χ (‖x‖ / (4*m)) * (ε^2 + ‖x‖^2)⁻¹
  let LQ := M / (4*m) * (ε^2)⁻¹ + (ε^3)⁻¹
  have hLQ : 0 ≤ LQ := by dsimp [LQ]; positivity
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQL : ∀ x y, ‖Q x-Q y‖ ≤ LQ*‖x-y‖ := by
    intro x y
    simpa only [Real.norm_eq_abs] using (adiff_Bplus_kernel e.χ hχ hM hMl hm hε).2 x y
  have hQc : Continuous Q := by
    refine (LipschitzWith.of_dist_le_mul (K := LQ.toNNReal) fun x y => ?_).continuous
    simp only [Real.coe_toNNReal _ hLQ, dist_eq_norm]
    exact hQL x y
  have hKc : Continuous (e.sctx.shiftK e.Kε m) := by
    refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => ?_).continuous
    simp only [Real.coe_toNNReal _ hK, dist_eq_norm]
    exact hKL x y
  have hBpair (z z' y y' : Phase) :
      ‖e.sctx.bPlusPair Cb ε N m t z z' - e.sctx.bPlusPair Cb ε N m t y y'‖ ≤
        (Cb / N * (m*LQ*F)) * (‖z-y‖ + ‖z'-y'‖) := by
    have hh := adiff_backward_window_lip e.sctx m t hm.le Q (fun _ => 1)
      hQc continuous_const hF hLQ hQL (by simp) hcont hflow z z' y y'
    unfold AvgCtx.bPlusPair
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ Cb / (N : ℝ))]
    have h := mul_le_mul_of_nonneg_left hh (show 0 ≤ Cb / (N : ℝ) by positivity)
    simpa only [one_smul, Q, mul_assoc, PairEnv.sctx, shiftCtx] using h
  have hw (s : ℝ) (hs : s ∈ Icc 0 m) : |1-s/m| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.2 ((div_le_one hm).2 hs.2))]
    exact sub_le_self _ (div_nonneg hs.1 hm.le)
  have hDpair (z z' y y' : Phase) :
      ‖e.sctx.dPair e.Kε N m t z z' - e.sctx.dPair e.Kε N m t y y'‖ ≤
        ((N : ℝ)⁻¹ * (m*K*F)) * (‖z-y‖ + ‖z'-y'‖) := by
    have hh := adiff_backward_window_lip e.sctx m t hm.le (e.sctx.shiftK e.Kε m)
      (fun s => 1-s/m) hKc (continuous_const.sub (continuous_id.div_const m))
      hF hK hKL hw hcont hflow z z' y y'
    unfold AvgCtx.dPair
    rw [← smul_sub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  have hDnorm (z z' : Phase) : ‖e.sctx.dPair e.Kε N m t z z'‖ ≤ (N : ℝ)⁻¹ * (B*m) := by
    unfold AvgCtx.dPair
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := m) (C := B) (f := fun s => (1-s/m) • e.sctx.shiftK e.Kε m
        (e.sctx.relPos t (-s) z z')) fun s hs => by
      rw [uIoc_of_le hm.le] at hs
      rw [norm_smul, Real.norm_eq_abs]
      simpa only [one_mul] using mul_le_mul (hw s ⟨hs.1.le, hs.2⟩) (hKb _) (norm_nonneg _) zero_le_one
    simpa only [sub_zero, abs_of_pos hm] using hh
  refine ⟨?_, ?_, ?_⟩
  · intro Z W
    have hh := adiff_pair_row_lip _ (by positivity) hBpair Z W
    exact hh.trans_eq (by
      change (2*(N : ℝ)*(Cb/N*(m*LQ*F))) * ‖Z-W‖ = (2*Cb*m*LQ*F) * ‖Z-W‖
      congr 1
      field_simp [hn.ne'])
  · intro Z W
    have hh := adiff_pair_row_lip _ (by positivity) hDpair Z W
    exact hh.trans_eq (by congr 1; field_simp [hn.ne'])
  · intro Z
    exact (adiff_pair_row_norm _ (by positivity) hDnorm Z).trans_eq (by field_simp [hn.ne'] <;> ring)

/-- Uniform Taylor-correction increment from the material score identity.
The shift variable is the actual velocity displacement, including in the transition region. -/
theorem adiff_T1_increment (e : PairEnv) {N : ℕ} (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hg : ContDiff ℝ 1 (fun p : ℝ × Phase => e.g p.1 p.2)) (hpos : ∀ t z, 0 < e.g t z)
    (htr : ∀ s t z, e.g s (e.φ s t z) = e.g t z)
    (Φ : ℝ → Config N → Config N) (hΦ : IsParticleFlow e.Kε Φ) (Z₀ : Config N)
    (Y : ℝ → Config N) (t : ℝ) (hx : ∀ᶠ s in 𝓝 t, ∀ i, (Y s i).1 = (Φ s Z₀ i).1)
    (hY : DifferentiableAt ℝ Y t)
    (hψ : ∀ i, DifferentiableAt ℝ (fun p : ℝ × Phase => score e.g p.1 p.2) (t, Y t i))
    {S D A U Δ : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) (hA : 0 ≤ A) (hU : 0 ≤ U) (hΔ : 0 ≤ Δ)
    (hscore : ∀ z, ‖score e.g t z‖ ≤ S)
    (hder : ∀ i, ‖fderiv ℝ (fun v : Pos => score e.g t ((Y t i).1,v)) (Y t i).2‖ ≤ D ∧
      ‖fderiv ℝ (fun x : Pos => score e.g t (x,(Y t i).2)) (Y t i).1‖ ≤ D)
    (hforce : ∀ i, ‖particleForce e.Kε (Φ t Z₀) i - selfField e.ω e.f t (Φ t Z₀ i).1‖ ≤ U)
    (hev : ∀ i, ‖e.eVelPath Y t i‖ ≤ A)
    (hdisp : ∀ i, ‖(Y t i).2-(Φ t Z₀ i).2‖ ≤ Δ) :
    ∀ᶠ s in 𝓝 t, ‖e.T1of s (Φ s Z₀) (Y s) - e.T1of t (Φ t Z₀) (Y t)‖ ≤
      (1 + (N : ℝ) * (2*S*U + D*(A+Δ)*Δ)) * ‖s-t‖ := by
  let X := Φ t Z₀
  let Z := Y t
  let d (i : Fin N) := (Z i).2-(X i).2
  let a (i : Fin N) := e.eVelPath Y t i
  let E (i : Fin N) := particleForce e.Kε X i - selfField e.ω e.f t (X i).1
  let V (i : Fin N) := fderiv ℝ (fun v : Pos => score e.g t ((Z i).1,v)) (Z i).2
  let H (i : Fin N) := fderiv ℝ (fun x : Pos => score e.g t (x,(Z i).2)) (Z i).1
  let B (i : Fin N) := inner ℝ (V i (a i) - H i (d i)) (d i)
  have he (i : Fin N) : particleForce e.Kε Z i - selfField e.ω e.f t (Z i).1 = E i := by
    have hh := hx.self_of_nhds
    dsimp only [E, Z, X]
    congr 1
    · unfold particleForce
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hh i, hh j]
    · rw [hh i]
  have hB (i : Fin N) : ‖B i‖ ≤ D*(A+Δ)*Δ := by
    have hv : ‖V i (a i)‖ ≤ D*A := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hder i).1 (hev i) (norm_nonneg _) hD)
    have hh : ‖H i (d i)‖ ≤ D*Δ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hder i).2 (hdisp i) (norm_nonneg _) hD)
    calc
      _ ≤ ‖V i (a i) - H i (d i)‖ * ‖d i‖ := abs_real_inner_le_norm _ _
      _ ≤ (D*A+D*Δ)*Δ := mul_le_mul ((norm_sub_le _ _).trans (add_le_add hv hh))
        (hdisp i) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hmain := taylor_identity e N hsol hchar hg hpos htr Φ hΦ Z₀ Y t hx hY hψ
  have hnorm : ‖e.taylorRHS t Z d a - longRcal e.ω e.f e.g e.Kε t X‖ ≤
      (N : ℝ) * (2*S*U + D*(A+Δ)*Δ) := by
    unfold PairEnv.taylorRHS longRcal
    simp only [he]
    rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin N, (S*U + D*(A+Δ)*Δ + S*U) := by
        apply Finset.sum_le_sum
        intro i _
        have hh (z : Phase) : ‖inner ℝ (score e.g t z) (E i)‖ ≤ S*U :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hscore z) (hforce i) (norm_nonneg _) hS)
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add (hh _) (hB i))) (hh _))
      _ = _ := by simp; ring
  filter_upwards [adiff_eventually_increment hmain] with s hs
  exact hs.trans (mul_le_mul_of_nonneg_right (add_le_add_right hnorm 1) (norm_nonneg _))

/-- Specialise the soft-cutoff acceleration estimate to fixed-time flow and kernel
bounds. No assumption that the cutoff is one is used. -/
theorem adiff_eVel_of_flow_bound (e : PairEnv) {N : ℕ} (X Y : ℝ → Config N)
    {t T : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (hN : 1 ≤ N)
    (hf : IsClassicalVPSolution e.ω e.f) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hχ : IsCutoffProfile e.χ) (hX : HasDerivAt X (particleField e.Kε (X t)) t)
    (hY : DifferentiableAt ℝ Y t)
    {m ε cc Cb c₁ K₂ C₀ B U M K F : ℝ}
    (hm : 0 < m) (hε : 0 < ε) (hcc : 0 < cc)
    (hCb : 0 ≤ Cb) (hK₂ : 0 ≤ K₂) (hθ : cc * (K₂ + 1) ≤ 1 / 8) (hc₁ : c₁ ≤ 1 / 64)
    (hK : IsCutoffKernel e.ω ε C₀ e.Kε) (hB : 0 ≤ B)
    (hKb : ∀ x, ‖e.sctx.shiftK e.Kε m x‖ ≤ B)
    (hKL : ∀ x y, ‖e.sctx.shiftK e.Kε m x - e.sctx.shiftK e.Kε m y‖ ≤ K * ‖x-y‖)
    (hU : 0 ≤ U) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hF : 0 ≤ F) (hc₁0 : 0 ≤ c₁)
    (hMl : ∀ a b, |e.χ a - e.χ b| ≤ M * |a - b|)
    (hforce : ∀ i, ‖particleForce e.Kε (X t) i - selfField e.ω e.f t (X t i).1‖ ≤ U)
    (hflow : ∀ᶠ u in 𝓝 t, ∀ s ∈ Icc 0 m, ∀ z y,
      ‖e.sctx.pathAt u (-s) z - e.sctx.pathAt u (-s) y‖ ≤ F * ‖z-y‖)
    (H₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v₁ v₁' v₂ v₂' : Pos,
      ‖v₁ - z.2‖ ≤ ε / (32 * m) → ‖v₁' - z'.2‖ ≤ ε / (32 * m) →
      ‖v₂ - z.2‖ ≤ ε / (32 * m) → ‖v₂' - z'.2‖ ≤ ε / (32 * m) →
      ‖e.sctx.dPair e.Kε N m t (z.1, v₁) (z'.1, v₁') - e.sctx.dPair e.Kε N m t (z.1, v₂) (z'.1, v₂')‖ ≤
        K₂ * (m / ε) * e.sctx.bPlusPair Cb ε N m t z z' * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖))
    (hshift : ∀ s ∈ Icc (0 : ℝ) T,
      (∀ i, ‖(Y s i).2 - (X s i).2‖ ≤ c₁ * ε / m) ∧
        IsVelocityChange e.sctx e.Kε Cb ε cc m s (X s) (Y s)) :
    let LB := 2 * Cb * m * (M / (4*m) * (ε^2)⁻¹ + (ε^3)⁻¹) * F
    let LD := 2 * m * K * F
    let Δ := c₁ * ε / m
    let A := (M * m / (cc * ε)) * (LB * (1 + U) + 1 + 2 * Cb / ε ^ 2)
    let L := LD * (1 + Δ) + 1 + 2 * B
    ∀ i, ‖e.eVelPath Y t i‖ ≤ 2 * (1 + U + A * (m*B) + L) := by
  let LB := 2 * Cb * m * (M / (4*m) * (ε^2)⁻¹ + (ε^3)⁻¹) * F
  let LD := 2 * m * K * F
  let Δ := c₁ * ε / m
  have hc := IsVlasovCharacteristic.continuous_aux hf hchar
  have hc' (u : ℝ) (z : Phase) : Continuous fun s : ℝ => e.sctx.pathAt u (-s) z := by
    exact hc.comp ((continuous_const.add continuous_neg).prodMk
      (continuous_const.prodMk continuous_const))
  have hr := hflow.mono fun u hu =>
    adiff_shift_rows_uniform e hN u hCb hε hm hχ hM hMl hB hK0 hF hKb hKL (hc' u) hu
  have hvel (i : Fin N) : ‖(X t i).2 - (Y t i).2‖ ≤ Δ := by
    rw [norm_sub_rev]
    exact (hshift t (Ioo_subset_Icc_self ht)).1 i
  have hΔ : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hLB : 0 ≤ LB := by dsimp [LB]; positivity
  have hLD : 0 ≤ LD := by dsimp [LD]; positivity
  exact adiff_eVel_quantitative e X Y ht hN hf hchar hχ hX hY hm hε hcc hCb hK₂ hθ hc₁ hK hB hKb
    hU hΔ hLB hLD hM (by positivity) hMl hforce hvel (hr.self_of_nhds.2.2 (Y t))
    (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2.1) H₂ hshift

/-- A translated weighted integral costs only the two endpoints and the increment
of the weight; it does not differentiate the translated integrand. -/
theorem adiff_translated_weight_window {w g : ℝ → ℝ} (hw : Continuous w) (hg : Continuous g)
    {A B M L : ℝ} (hAB : A ≤ B)
    (hwb : ∀ u, |w u| ≤ 1) (hgb : ∀ u, |g u| ≤ M)
    (hwl : ∀ u v, |w u-w v| ≤ L* |u-v|)
    (s t : ℝ) :
    |(∫ u in A..B, w u * g (s+u)) - ∫ u in A..B, w u * g (t+u)| ≤
      ((B-A)*L*M + 2*M)* |s-t| := by
  let G (v u : ℝ) := w (u-v) * g u
  have hc (v : ℝ) : Continuous (G v) := (hw.comp (continuous_id.sub continuous_const)).mul hg
  have hrep (v : ℝ) : (∫ u in A..B, w u * g (v+u)) = ∫ u in (A+v)..(B+v), G v u := by
    rw [add_comm A v, add_comm B v, ← intervalIntegral.integral_comp_add_left (G v) v]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [G]
    rw [show v+u-v = u by ring]
  rw [hrep, hrep]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hc t).intervalIntegrable (A+s) (A+t)) ((hc t).intervalIntegrable (A+t) (B+s))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hc t).intervalIntegrable (A+t) (B+s)) ((hc t).intervalIntegrable (B+s) (B+t))
  have h3 := intervalIntegral.integral_sub (μ := volume)
    ((hc s).intervalIntegrable (A+s) (B+s)) ((hc t).intervalIntegrable (A+s) (B+s))
  have heq : (∫ u in (A+s)..(B+s), G s u) - (∫ u in (A+t)..(B+t), G t u) =
      (∫ u in (A+s)..(B+s), G s u-G t u) + (∫ u in (A+s)..(A+t), G t u) -
        ∫ u in (B+s)..(B+t), G t u := by rw [h3]; linarith
  have hdiff (u : ℝ) : ‖G s u-G t u‖ ≤ L* |s-t| * M := by
    change |w (u-s)*g u - w (u-t)*g u| ≤ _
    rw [← sub_mul, abs_mul]
    have hx : |w (u-s)-w (u-t)| ≤ L* |s-t| := by
      convert hwl (u-s) (u-t) using 2
      rw [show u-s-(u-t) = -(s-t) by ring, abs_neg]
    exact mul_le_mul hx (hgb u) (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hg1 (u : ℝ) : ‖G t u‖ ≤ M := by
    rw [Real.norm_eq_abs, show G t u = w (u-t)*g u from rfl, abs_mul]
    simpa only [one_mul] using mul_le_mul (hwb _) (hgb u) (abs_nonneg _) zero_le_one
  have hb₀ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A+s) (b := B+s) (f := fun u => G s u-G t u) (fun u _ => hdiff u)
  have hb₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := A+s) (b := A+t) (f := G t) (fun u _ => hg1 u)
  have hb₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := B+s) (b := B+t) (f := G t) (fun u _ => hg1 u)
  rw [Real.norm_eq_abs, show B+s-(A+s) = B-A by ring, abs_of_nonneg (sub_nonneg.2 hAB)] at hb₀
  rw [Real.norm_eq_abs, show A+t-(A+s) = -(s-t) by ring, abs_neg] at hb₁
  rw [Real.norm_eq_abs, show B+t-(B+s) = -(s-t) by ring, abs_neg] at hb₂
  rw [heq]
  exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb₀ hb₁)) hb₂)).trans_eq (by ring)

/-- The exponential window is bounded and globally Lipschitz, including at the cusp. -/
theorem adiff_window_exp {l : ℝ} (hl : 0 < l) :
    let w := fun u : ℝ => Real.exp (-|u|/l)
    Continuous w ∧ (∀ u, |w u| ≤ 1) ∧ ∀ u v, |w u-w v| ≤ l⁻¹* |u-v| := by
  dsimp only
  refine ⟨by fun_prop, ?_, ?_⟩
  · intro u
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hl.le)
  · intro u v
    have hu : -|u|/l ∈ Iic (0 : ℝ) :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hl.le
    have hv : -|v|/l ∈ Iic (0 : ℝ) :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hl.le
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Real.exp) (C := 1)
      (s := Iic (0 : ℝ)) (fun x _ => (Real.hasDerivAt_exp x).differentiableAt)
      (fun x hx => by
        rw [(Real.hasDerivAt_exp x).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 hx) (convex_Iic _) hv hu
    simp only [Real.norm_eq_abs, one_mul] at hh
    refine hh.trans ?_
    rw [← sub_div, abs_div, abs_of_pos hl, show -|u| - -|v| = -(|u|-|v|) by ring, abs_neg]
    calc
      _ ≤ |u-v| / l := div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub u v) hl.le
      _ = _ := by ring

/-- Uniform increment for a characteristic weight window on the shifted path.
The time translation is taken along a co-moving characteristic and costs no
individual particle velocity. -/
theorem adiff_weight_window_path (e : PairEnv) {N : ℕ} (Y : ℝ → Config N) {t l W H M D F : ℝ}
    (hsol : IsClassicalVPSolution e.ω e.f) (hchar : IsVlasovCharacteristic e.ω e.f e.φ)
    (hl : 0 < l) (hW : 0 ≤ W) (hM : 0 ≤ M) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (Q : Pos → ℝ) (hQc : Continuous Q) (hQ : ∀ x, |Q x| ≤ M)
    (hQL : ∀ x y, |Q x-Q y| ≤ D*‖x-y‖)
    (hY : ∀ᶠ s in 𝓝 t, ‖Y s - (fun i => e.φ s t (Y t i))‖ ≤ (1+H) * ‖s-t‖)
    (hflow : ∀ᶠ s in 𝓝 t, ∀ u ∈ Icc (-W) W, ∀ z z',
      ‖e.φ (s+u) s z-e.φ (s+u) s z'‖ ≤ F*‖z-z'‖) :
    let I (s : ℝ) (Z : Config N) (i j : Fin N) :=
      ∫ u in (-W)..W, Real.exp (-|u|/l) * Q (e.ctx.relPos s u (Z i) (Z j))
    ∀ᶠ s in 𝓝 t, ∀ i j, ‖I s (Y s) i j - I t (Y t) i j‖ ≤
      (2*W*(2*D*F*(1+H)) + (W-(-W))*l⁻¹*M + 2*M) * ‖s-t‖ := by
  let I (s : ℝ) (Z : Config N) (i j : Fin N) :=
    ∫ u in (-W)..W, Real.exp (-|u|/l) * Q (e.ctx.relPos s u (Z i) (Z j))
  let Yb (s : ℝ) (i : Fin N) := e.φ s t (Y t i)
  let w (u : ℝ) := Real.exp (-|u|/l)
  have heq : Yb t = Y t := by funext i; exact hchar.self t (Y t i)
  obtain ⟨hwc, hwb, hwl⟩ := adiff_window_exp hl
  have hφc := hchar.continuous_aux hsol
  have hflowc (s : ℝ) (z : Phase) : Continuous fun u : ℝ => e.φ (s+u) s z :=
    hφc.comp ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))
  have hi (s : ℝ) (Z : Config N) (i j : Fin N) :
      IntervalIntegrable (fun u => w u * Q (e.ctx.relPos s u (Z i) (Z j))) volume (-W) W := by
    refine (hwc.mul (hQc.comp ?_)).intervalIntegrable _ _
    exact (continuous_fst.comp (hflowc s (Z i))).sub (continuous_fst.comp (hflowc s (Z j)))
  have href (s : ℝ) (i j : Fin N) :
      |I s (Yb s) i j - I t (Y t) i j| ≤ ((W-(-W))*l⁻¹*M + 2*M)* |s-t| := by
    let g (v : ℝ) := Q ((e.φ v t (Y t i)).1-(e.φ v t (Y t j)).1)
    have hc (z : Phase) : Continuous fun v : ℝ => e.φ v t z :=
      hφc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hg : Continuous g := hQc.comp ((continuous_fst.comp (hc _)).sub (continuous_fst.comp (hc _)))
    have hr (v : ℝ) : I v (Yb v) i j = ∫ u in (-W)..W, w u * g (v+u) := by
      unfold I
      apply intervalIntegral.integral_congr
      intro u _
      dsimp [w, g, Yb, PairEnv.ctx, AvgCtx.relPos, AvgCtx.pathAt]
      rw [IsVlasovCharacteristic.comp_aux hsol hchar, IsVlasovCharacteristic.comp_aux hsol hchar]
    rw [← heq, hr, hr]
    exact adiff_translated_weight_window hwc hg (by linarith) hwb (fun _ => hQ _) hwl s t
  change ∀ᶠ s in 𝓝 t, ∀ i j, ‖I s (Y s) i j - I t (Y t) i j‖ ≤ _
  filter_upwards [hY, hflow] with s hys hfs i j
  have hlocal :
      ‖I s (Y s) i j - I s (Yb s) i j‖ ≤ (2*D*F*((1+H)*‖s-t‖))*(2*W) := by
    unfold I
    rw [← intervalIntegral.integral_sub (hi s (Y s) i j) (hi s (Yb s) i j)]
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -W) (b := W) (C := 2*D*F*((1+H)*‖s-t‖))
      (f := fun u => w u * Q (e.ctx.relPos s u (Y s i) (Y s j)) -
        w u * Q (e.ctx.relPos s u (Yb s i) (Yb s j))) fun u hu => by
        rw [uIoc_of_le (by linarith : -W ≤ W)] at hu
        have hu' : u ∈ Icc (-W) W := ⟨hu.1.le,hu.2⟩
        have hr : ‖e.ctx.relPos s u (Y s i) (Y s j) -
            e.ctx.relPos s u (Yb s i) (Yb s j)‖ ≤ 2*F*((1+H)*‖s-t‖) := by
          simp only [PairEnv.ctx, AvgCtx.relPos, AvgCtx.pathAt]
          rw [sub_sub_sub_comm]
          refine (norm_sub_le _ _).trans ?_
          have hpt (k : Fin N) : ‖(e.φ (s+u) s (Y s k)).1 -
              (e.φ (s+u) s (Yb s k)).1‖ ≤ F*((1+H)*‖s-t‖) :=
            (norm_fst_le _).trans ((hfs u hu' _ _).trans (mul_le_mul_of_nonneg_left
              ((norm_le_pi_norm (Y s-Yb s) k).trans hys) hF))
          exact (add_le_add (hpt i) (hpt j)).trans_eq (by ring)
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        calc
          _ ≤ 1 * (D * ‖e.ctx.relPos s u (Y s i) (Y s j) -
            e.ctx.relPos s u (Yb s i) (Yb s j)‖) :=
            mul_le_mul (hwb u) (hQL _ _) (abs_nonneg _) zero_le_one
          _ ≤ 1 * (D * (2*F*((1+H)*‖s-t‖))) := by
            rw [one_mul, one_mul]
            exact mul_le_mul_of_nonneg_left hr hD
          _ = _ := by ring
    rwa [show W-(-W)=2*W by ring, abs_of_nonneg (by positivity : 0 ≤ 2*W)] at hh
  have hh := (norm_sub_le_norm_sub_add_norm_sub (I s (Y s) i j) (I s (Yb s) i j)
    (I t (Y t) i j)).trans (add_le_add hlocal (by
      simpa only [Real.norm_eq_abs] using href s i j))
  exact hh.trans_eq (by simp only [Real.norm_eq_abs]; ring)

/-- Lift the two translated window estimates to the actual profile weight. -/
theorem adiff_weight_increment (e : PairEnv) {N : ℕ} (Y : ℝ → Config N) {t M A B : ℝ}
    (hτ : 0 < tauLong e.β e.κ N) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχ : ∀ a b, |e.χ a-e.χ b| ≤ M* |a-b|)
    (hI : ∀ᶠ s in 𝓝 t, ∀ i j, ‖e.Iint N s (Y s i) (Y s j) -
      e.Iint N t (Y t i) (Y t j)‖ ≤ A*‖s-t‖)
    (hZ : ∀ᶠ s in 𝓝 t, ∀ i j, ‖e.Zstar N s (Y s i) (Y s j) -
      e.Zstar N t (Y t i) (Y t j)‖ ≤ B*‖s-t‖) :
    ∀ᶠ s in 𝓝 t, ∀ i, ‖e.weight N s (Y s) i - e.weight N t (Y t) i‖ ≤
      (M * |(D0Long e.κ N)⁻¹| * (N : ℝ) * (A+B))*‖s-t‖ := by
  filter_upwards [hI, hZ] with s his hzs i
  have hh (j : Fin N) : ‖e.Hvis N s (Y s i) (Y s j) - e.Hvis N t (Y t i) (Y t j)‖ ≤
      A * ‖s-t‖ := by
    let x := e.Iint N s (Y s i) (Y s j)
    let y := e.Iint N t (Y t i) (Y t j)
    have hx : 0 ≤ x := e.Iint_nonneg N s _ _ hτ
    have hy : 0 ≤ y := e.Iint_nonneg N t _ _ hτ
    have hxy : 1 ≤ (1+x)*(1+y) := by nlinarith [mul_nonneg hx hy]
    change ‖x/(1+x)-y/(1+y)‖ ≤ _
    rw [show x/(1+x)-y/(1+y) = (x-y)/((1+x)*(1+y)) by field_simp <;> ring,
      norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (1+x)*(1+y))]
    exact (div_le_self (norm_nonneg _) hxy).trans (his i j)
  let Q (u : ℝ) (j : Fin N) := e.Hvis N u (Y u i) (Y u j) + e.Zstar N u (Y u i) (Y u j)
  have hrow : ‖e.rowS N s (Y s) i - e.rowS N t (Y t) i‖ ≤ ((N : ℝ) * (A+B))*‖s-t‖ := by
    change ‖(∑ j ∈ Finset.univ.erase i, Q s j) - (∑ j ∈ Finset.univ.erase i, Q t j)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, (A+B)*‖s-t‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        dsimp only [Q]
        rw [add_sub_add_comm, add_mul]
        exact (norm_add_le _ _).trans (add_le_add (hh j) (hzs i j))
      _ = ((Finset.univ.erase i).card : ℝ) * ((A+B)*‖s-t‖) := by simp
      _ ≤ (N : ℝ) * ((A+B)*‖s-t‖) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast ((Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp))) (by positivity)
      _ = _ := by ring
  unfold PairEnv.weight
  rw [Real.norm_eq_abs]
  refine (hχ _ _).trans ?_
  rw [← mul_sub, abs_mul, ← Real.norm_eq_abs (e.rowS N s (Y s) i - e.rowS N t (Y t) i)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrow (abs_nonneg _)) hM).trans_eq (by ring)

/-- Global bounds for the radial kernels in the visibility and occupation windows. -/
theorem adiff_weight_kernels {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let Q (x : Pos) := r^2/(r^2+‖x‖^2)^(3/2:ℝ)
    let B (x : Pos) := (ε^2+‖x‖^2)⁻¹
    (∀ x, |Q x| ≤ r⁻¹) ∧ (∀ x y, |Q x-Q y| ≤ (3/(2*r)*r⁻¹)*‖x-y‖) ∧
    (∀ x, |B x| ≤ (ε^2)⁻¹) ∧ ∀ x y, |B x-B y| ≤ (ε^3)⁻¹*‖x-y‖ := by
  let Q (x : Pos) := r^2/(r^2+‖x‖^2)^(3/2:ℝ)
  let B (x : Pos) := (ε^2+‖x‖^2)⁻¹
  have hQ (x : Pos) : |Q x| ≤ r⁻¹ := by
    dsimp [Q]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ r^2 / (r^2)^(3/2:ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num))
      _ = _ := by
        rw [← Real.rpow_natCast_mul hr.le]
        rw [show ((2:ℕ):ℝ)*(3/2) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp
  have hd : Differentiable ℝ Q := (contDiff_invCube hr.ne').differentiable (by norm_num)
  have hdf (x : Pos) : ‖fderiv ℝ Q x‖ ≤ 3/(2*r)*r⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hpath : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd0 : DifferentiableAt ℝ Q (x+(0:ℝ) • v) := by simpa only [zero_smul, add_zero] using hd x
    have h₁ := hd0.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
    have h₂ := hasDerivAt_kernel_comp hr hpath
    simp only [zero_smul, add_zero] at h₁ h₂
    have he : fderiv ℝ Q x v = kernD r x v := h₁.unique h₂
    rw [he, Real.norm_eq_abs]
    refine (abs_kernD_le hr x v).trans ?_
    have hq : Q x ≤ r⁻¹ := (le_abs_self _).trans (hQ x)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) (norm_nonneg _)
  refine ⟨hQ, ?_, ?_, ?_⟩
  · intro x y
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := Q) (s := univ) (fun z _ => hd z) (fun z _ => hdf z) convex_univ
      (mem_univ y) (mem_univ x)
  · intro x
    dsimp [B]
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  · intro x y
    exact (adiff_inv_sq_lipschitz hε (norm_nonneg x) (norm_nonneg y)).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity))

/-- Uniform co-moving weight increment for the actual long-paper visibility
and occupation windows. -/
theorem adiff_long_weight_path (e : PairEnv) {N : ℕ} (Y : ℝ → Config N) {t H F M : ℝ}
    (hN : 1 ≤ N) (hsol : IsClassicalVPSolution e.ω e.f)
    (hchar : IsVlasovCharacteristic e.ω e.f e.φ) (hH : 0 ≤ H) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (hχ : ∀ a b, |e.χ a-e.χ b| ≤ M* |a-b|)
    (hY : ∀ᶠ s in 𝓝 t, ‖Y s - (fun i => e.φ s t (Y t i))‖ ≤ (1+H) * ‖s-t‖)
    (hflow : ∀ᶠ s in 𝓝 t, ∀ l ∈ ({tauLong e.β e.κ N, mLong e.β e.κ N} : Set ℝ),
      ∀ u ∈ Icc (-(l * Real.log N ^ 2)) (l * Real.log N ^ 2), ∀ z z',
      ‖e.φ (s+u) s z-e.φ (s+u) s z'‖ ≤ F*‖z-z'‖) :
    let τ := tauLong e.β e.κ N
    let m := mLong e.β e.κ N
    let r := r0Long e.β e.κ N
    let ε := cutoffScale e.β N
    let C := ((N : ℝ)*m*AStarLong e.β e.κ N)⁻¹
    let A := 2*(τ*Real.log N^2)*(2*(3/(2*r)*r⁻¹)*F*(1+H)) +
      2*(τ*Real.log N^2)*τ⁻¹*r⁻¹ + 2*r⁻¹
    let B := C * (2*(m*Real.log N^2)*(2*(ε^3)⁻¹*F*(1+H)) +
      2*(m*Real.log N^2)*m⁻¹*(ε^2)⁻¹ + 2*(ε^2)⁻¹)
    ∀ᶠ s in 𝓝 t, ∀ i, ‖e.weight N s (Y s) i - e.weight N t (Y t) i‖ ≤
      (M * |(D0Long e.κ N)⁻¹| * (N : ℝ) * (A+B))*‖s-t‖ := by
  let τ := tauLong e.β e.κ N
  let m := mLong e.β e.κ N
  let r := r0Long e.β e.κ N
  let ε := cutoffScale e.β N
  let C := ((N : ℝ)*m*AStarLong e.β e.κ N)⁻¹
  let A := 2*(τ*Real.log N^2)*(2*(3/(2*r)*r⁻¹)*F*(1+H)) +
      2*(τ*Real.log N^2)*τ⁻¹*r⁻¹ + 2*r⁻¹
  let B := C * (2*(m*Real.log N^2)*(2*(ε^3)⁻¹*F*(1+H)) +
      2*(m*Real.log N^2)*m⁻¹*(ε^2)⁻¹ + 2*(ε^2)⁻¹)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (fixedCore_lScale_pos (by omega)) _
  have hm : 0 < m := Real.rpow_pos_of_pos (fixedCore_lScale_pos (by omega)) _
  have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hn hτ) _
  have hε : 0 < ε := Real.rpow_pos_of_pos hn _
  have hAStar : 0 < AStarLong e.β e.κ N := Real.rpow_pos_of_pos (fixedCore_lScale_pos hN) _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨hb1, hL1, hb2, hL2⟩ := adiff_weight_kernels hr hε
  have hI₀ := adiff_weight_window_path e Y hsol hchar hτ (by positivity : 0 ≤ τ*Real.log N^2)
      (by positivity) (by positivity) hF (fun x => r^2/(r^2+‖x‖^2)^(3/2:ℝ))
      (contDiff_invCube hr.ne').continuous hb1 hL1 hY (hflow.mono fun _ hs => hs τ (by simp [τ]))
  have hZ₀ := adiff_weight_window_path e Y hsol hchar hm (by positivity : 0 ≤ m*Real.log N^2)
      (by positivity) (by positivity) hF (fun x => (ε^2+‖x‖^2)⁻¹)
      (contDiff_invSq hε.ne').continuous hb2 hL2 hY (hflow.mono fun _ hs => hs m (by simp [m]))
  have hI : ∀ᶠ s in 𝓝 t, ∀ i j, ‖e.Iint N s (Y s i) (Y s j) -
      e.Iint N t (Y t i) (Y t j)‖ ≤ A*‖s-t‖ := by
    filter_upwards [hI₀] with s hs i j
    have hh (u : ℝ) (Z : Config N) : (∫ v in (-(τ*Real.log N^2))..(τ*Real.log N^2),
        Real.exp (-|v|/τ)*(r^2/(r^2+‖e.ctx.relPos u v (Z i) (Z j)‖^2)^(3/2:ℝ))) =
        e.Iint N u (Z i) (Z j) := by
      unfold PairEnv.Iint
      apply intervalIntegral.integral_congr
      intro v _
      dsimp [r, τ]
      ring
    rw [← hh s (Y s), ← hh t (Y t)]
    exact (hs i j).trans_eq (by dsimp [A]; ring)
  have hZ : ∀ᶠ s in 𝓝 t, ∀ i j, ‖e.Zstar N s (Y s i) (Y s j) -
      e.Zstar N t (Y t i) (Y t j)‖ ≤ B*‖s-t‖ := by
    filter_upwards [hZ₀] with s hs i j
    unfold PairEnv.Zstar
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hC]
    exact (mul_le_mul_of_nonneg_left (hs i j) hC).trans_eq (by dsimp [B]; ring)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  exact adiff_weight_increment e Y hτ hM hA0 hB0 hχ hI hZ

end CoulombCutoff
