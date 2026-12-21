module

public import CoulombCutoff.Long.S4Pair.ADiffTl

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

end CoulombCutoff
