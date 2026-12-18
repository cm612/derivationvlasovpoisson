module

public import CoulombCutoff.Long.S3Shift.Bj
public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S2Law.Disjoint
public import CoulombCutoff.Short.S3Product.ForceAssembly

/-!
# Auxiliary lemmas for `eq:quadrows` (rev3 §3.2, B.3.6) and `H_row_bound` (B.3.9)

Pieces of the proofs of `quadrows_bound` (rev3 L992-998) and `H_row_bound` (rev3 L1043-1050):

* the enlarged pair kernels `B⁺ = bPairEnl`, `J⁺ = jPairEnl` (support `|R| ≤ 8m`): symmetry,
  nonnegativity, joint measurability, `J⁺ ≤ (m/ε) B⁺`;
* the analytic inputs, stated as separate leaves: `eq:bj` for the enlarged kernels
  (`bjEnl_row_one`, `bjEnl_row_two_b`, `bjEnl_row_two_B`; rev3 L959 "we use the same estimates
  with any fixed enlargement of the support") and `eq:rowsB` for the enlarged rows
  (`rowsBEnl_core`);
* `qr_scales`: the power-counting consequences of `eq:largecost` used here, in terms of
  `q = L^c`;
* the expectation of the expanded square over ordered pairs and triples of distinct labels
  (`qr_lintegral_tuples_three_le`, `qr_lintegral_tuples_two_le`), the expansion of the square
  (`qr_sq_sum_eq`), the incident sums (`qr_incident_three`, `qr_incident_two`) and their
  combination with Lemma 10 (`qr_sq_rows_event`, via `exp_event_le` = `disjoint_tuples_bound`).

Main declarations: `bjEnl_row_one`, `bjEnl_row_two_b`, `bjEnl_row_two_B`, `rowsBEnl_core`,
`qr_scales`, `qr_sq_rows_event`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### The enlarged pair kernels -/

/-- `|R_s(z, z')| = |R_s(z', z)|`. -/
theorem AvgCtx.norm_relPos_comm (c : AvgCtx) (t s : ℝ) (z z' : Phase) :
    ‖c.relPos t s z z'‖ = ‖c.relPos t s z' z‖ := by
  unfold AvgCtx.relPos; exact norm_sub_rev _ _

/-- `B⁺` is symmetric in the two points. -/
theorem AvgCtx.bPairEnl_comm (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    c.bPairEnl Cb ε N m t z z' = c.bPairEnl Cb ε N m t z' z := by
  unfold AvgCtx.bPairEnl; simp only [c.norm_relPos_comm t _ z z']

/-- `J⁺` is symmetric in the two points. -/
theorem AvgCtx.jPairEnl_comm (c : AvgCtx) (Cb ε : ℝ) (N : ℕ) (m t : ℝ) (z z' : Phase) :
    c.jPairEnl Cb ε N m t z z' = c.jPairEnl Cb ε N m t z' z := by
  unfold AvgCtx.jPairEnl; simp only [c.norm_relPos_comm t _ z z']

/-- The truncated integrand `1_{r ≤ K} (ε + r)^{-p}` is nonnegative. -/
theorem qr_ite_rpow_nonneg {ε K p : ℝ} (hε : 0 ≤ ε) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ (if r ≤ K then (ε + r) ^ (-p) else 0) := by
  split_ifs
  · exact Real.rpow_nonneg (by positivity) _
  · exact le_rfl

/-- `B⁺ ≥ 0`. -/
theorem AvgCtx.qrBPairEnl_nonneg (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.bPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.bPairEnl
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hm fun s _ => qr_ite_rpow_nonneg hε _ (norm_nonneg _))

/-- `J⁺ ≥ 0`. -/
theorem AvgCtx.qrJPairEnl_nonneg (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 ≤ ε) (N : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (t : ℝ) (z z' : Phase) : 0 ≤ c.jPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.jPairEnl
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hm fun s _ => qr_ite_rpow_nonneg hε _ (norm_nonneg _))

/-- **`J⁺_{ik} ≤ (m/ε) B⁺_{ik}`** (rev3 L980 for the enlarged support): `k_3 ≤ k_2/ε`. -/
theorem AvgCtx.jPairEnl_le_bPairEnl (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ)
    {m : ℝ} (hm : 0 < m) (t : ℝ) (z z' : Phase)
    (hc : Continuous fun s : ℝ => c.relPos t (-s) z z') :
    c.jPairEnl Cb ε N m t z z' ≤ m / ε * c.bPairEnl Cb ε N m t z z' := by
  unfold AvgCtx.jPairEnl AvgCtx.bPairEnl
  have hI : ∫ s in (0 : ℝ)..m,
      (if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0) ≤
      ε⁻¹ * ∫ s in (0 : ℝ)..m,
        (if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ))
          else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hm.le
      (intervalIntegrable_ite_rpow hc hε (by norm_num : (0 : ℝ) ≤ 3) _ _)
      ((intervalIntegrable_ite_rpow hc hε (by norm_num : (0 : ℝ) ≤ 2) _ _).const_mul _)
      fun s _ => ?_
    set r := ‖c.relPos t (-s) z z'‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have her : 0 < ε + r := by positivity
    split_ifs
    · have e : (ε + r) ^ (-(3 : ℝ)) = (ε + r) ^ (-(2 : ℝ)) * (ε + r)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add her]; norm_num
      rw [e, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (by linarith))
        (Real.rpow_nonneg her.le _)
    · simp
  have hJ0 : 0 ≤ Cb * m / N := by positivity
  calc Cb * m / N * ∫ s in (0 : ℝ)..m,
        (if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(3 : ℝ)) else 0)
      ≤ Cb * m / N * (ε⁻¹ * ∫ s in (0 : ℝ)..m,
        (if ‖c.relPos t (-s) z z'‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z z'‖) ^ (-(2 : ℝ))
          else 0)) := mul_le_mul_of_nonneg_left hI hJ0
    _ = _ := by rw [div_eq_mul_inv m ε]; ring

/-- Parametric interval integral of a strongly measurable integrand is strongly measurable. -/
theorem qr_param_integral_sm {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : ℝ × X → V} (hF : StronglyMeasurable F) {m : ℝ} (hm : 0 ≤ m) :
    StronglyMeasurable fun x : X => ∫ s in (0 : ℝ)..m, F (s, x) := by
  simp_rw [intervalIntegral.integral_of_le hm]
  have : StronglyMeasurable fun q : X × ℝ => F (q.2, q.1) :=
    hF.comp_measurable measurable_swap
  exact this.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 m))

/-- Joint continuity of the relative path in `(s, z, z')`. -/
theorem qr_relPos_joint_continuous (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) :
    Continuous fun p : ℝ × Phase × Phase => c.relPos t (-p.1) p.2.1 p.2.2 := by
  unfold AvgCtx.relPos AvgCtx.pathAt
  have h1 : Continuous fun p : ℝ × Phase × Phase => c.φ (t + -p.1) t p.2.1 :=
    hφ.comp (by fun_prop : Continuous fun p : ℝ × Phase × Phase => (t + -p.1, t, p.2.1))
  have h2 : Continuous fun p : ℝ × Phase × Phase => c.φ (t + -p.1) t p.2.2 :=
    hφ.comp (by fun_prop : Continuous fun p : ℝ × Phase × Phase => (t + -p.1, t, p.2.2))
  exact (continuous_fst.comp h1).sub (continuous_fst.comp h2)

/-- The truncated kernel integral is measurable in the pair of points. -/
theorem qr_measurable_ite_rpow_pair {R : ℝ → Phase × Phase → Pos}
    (hR : Continuous fun p : ℝ × Phase × Phase => R p.1 p.2) (ε K p m : ℝ) (hm : 0 ≤ m) :
    Measurable fun q : Phase × Phase =>
      ∫ s in (0 : ℝ)..m, (if ‖R s q‖ ≤ K then (ε + ‖R s q‖) ^ (-p) else 0) := by
  refine (qr_param_integral_sm (F := fun u : ℝ × (Phase × Phase) =>
      (if ‖R u.1 u.2‖ ≤ K then (ε + ‖R u.1 u.2‖) ^ (-p) else 0)) ?_ hm).measurable
  have hRc : Measurable fun u : ℝ × (Phase × Phase) => R u.1 u.2 := hR.measurable
  exact (Measurable.ite (measurableSet_le hRc.norm measurable_const)
      ((measurable_const.add hRc.norm).pow_const _) measurable_const).stronglyMeasurable

/-- `B⁺ + J⁺` and `B⁺` are jointly measurable in the pair of points. -/
theorem AvgCtx.qrMeasurable_enl_pair (c : AvgCtx)
    (hφ : Continuous fun p : ℝ × ℝ × Phase => c.φ p.1 p.2.1 p.2.2) (t : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (Cb ε : ℝ) (N : ℕ) :
    Measurable (fun q : Phase × Phase => c.bPairEnl Cb ε N m t q.1 q.2) ∧
      Measurable (fun q : Phase × Phase => c.bPairEnl Cb ε N m t q.1 q.2 +
        c.jPairEnl Cb ε N m t q.1 q.2) := by
  have hB : Measurable (fun q : Phase × Phase => c.bPairEnl Cb ε N m t q.1 q.2) := by
    unfold AvgCtx.bPairEnl
    exact (qr_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
      (qr_relPos_joint_continuous c hφ t) ε (8 * m) 2 m hm).const_mul _
  have hJ : Measurable (fun q : Phase × Phase => c.jPairEnl Cb ε N m t q.1 q.2) := by
    unfold AvgCtx.jPairEnl
    exact (qr_measurable_ite_rpow_pair (R := fun s q => c.relPos t (-s) q.1 q.2)
      (qr_relPos_joint_continuous c hφ t) ε (8 * m) 3 m hm).const_mul _
  exact ⟨hB, hB.add hJ⟩

/-- `μ_t = g_t dz` is a probability measure for the reference density (`t ∈ [0, T]`, `N ≥ 2`). -/
theorem qr_referenceDensity_isProbability {ω T β c κ : ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} {ϕ : Phase → ℝ} {Cg : ℝ} (hD : LongData ω T β c κ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hsol : LongSolution ω T β c fin f φ)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) := by
  obtain ⟨C, Cσ, Csα, hR⟩ :=
    referenceDensity_bounds hD.sign hD.time_pos hD.datum hD.mollifier hD.mollifierConstant
  obtain ⟨-, -, hRt⟩ := hR f hsol.solution hsol.initial φ hsol.characteristic N hN
  have hT := hD.time_pos
  obtain ⟨-, hpos, hint, -⟩ := hRt t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint

/-- Joint continuity of the characteristics of a long-paper solution. -/
theorem qr_phi_continuous {ω T β c : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hsol : LongSolution ω T β c fin f φ) :
    Continuous fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2 :=
  IsVlasovCharacteristic.continuous (by simpa using hω) hsol.solution hsol.characteristic

/-! ### Analytic inputs (leaves) -/

/-- **`eq:bj`, first bound, enlarged support** (rev3 L983-989 with L959; B.3.5):
`N ‖B⁺ + J⁺‖_{row,1} ≾ m²` for the kernels with support `|R_{-s}| ≤ 8m`.

Proved in `BjGeneric` (`bjR_row_one`, a = 8). Informal proof: verbatim the proof of `bj_row_one` with the indicator
`1_{|R| ≤ 4m}` replaced by `1_{|R| ≤ 8m}` (rev3 L959: "we use the same estimates with any fixed
enlargement of the support"): Tonelli in `(s, z')`; for `s ∈ [0, m]` push `μ_t` forward by the
flow (`AvgCtx.map_pathAt_ref`), `path_ball_mass_gen` on dyadic layers `2^i ε ≤ 16 m ≤ τ`, so
`∫ 1_{|R_{-s}| ≤ 8m} k_j(-s) dμ(z') ≲ L^σ m^{3-j}` (`j = 2`: geometric sum `≲ m`; `j = 3`:
`O(log N)` layers each `≲ 1`); integrate over `s ∈ [0, m]` and multiply by `C/N`, `Cm/N`. -/
theorem bjEnl_row_one :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (N : ℝ≥0∞) * rowNormOne (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          (fun z z' =>
            (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairEnl Cb (cutoffScale β N) N
              (mLong β κ N) t z z' +
            (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jPairEnl Cb (cutoffScale β N) N
              (mLong β κ N) t z z') ≤
        ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N ^ 2) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨Cσ, N₀, h⟩ :=
    bjR_row_one 8 (by norm_num) ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  refine ⟨Cσ, N₀, fun f φ hsol N hN t ht => ?_⟩
  unfold rowNormOne
  rw [ENNReal.mul_iSup]
  exact iSup_le fun z => h f φ hsol N hN t ht z

/-- **`eq:bj`, second bound, enlarged support** (rev3 L983-989 with L959; B.3.5):
`N² ‖B⁺ + J⁺‖²_{row,2} ≾ m³/ε²`.

Proved in `BjGeneric` (`bjR_row_two_b`, a = 8). Informal proof: verbatim the proof of `bj_row_two_b` with support `8m`:
Minkowski, expand the square into a double integral over `(s, s') ∈ [0, m]²`, apply
`two_time_integral_long` (window `|s| ≤ m ≤ τ`) with `(ε + |s - s'|)^{3-j-l}`, `j, l ∈ {2, 3}`;
`∬ (ε + |s - s'|)^{-3} ≤ 2 m ε^{-2}`, `∬ (ε + |s-s'|)^{-2} ≤ 2 m ε^{-1}`,
`∬ (ε + |s-s'|)^{-1} ≲ m log N`, and `ε ≤ m`; the `J²` term `m² · m ε^{-2}` dominates. The
indicator only enlarges the spatial window, which `eq:two` does not see. -/
theorem bjEnl_row_two_b :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (N : ℝ≥0∞) ^ 2 * rowNorm (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          (fun z z' =>
            (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairEnl Cb (cutoffScale β N) N
              (mLong β κ N) t z z' +
            (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).jPairEnl Cb (cutoffScale β N) N
              (mLong β κ N) t z z') ^ 2 ≤
        ENNReal.ofReal (Cσ * lScale N ^ σ * (mLong β κ N ^ 3 / cutoffScale β N ^ 2)) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨Cσ, N₀, h⟩ := bjR_row_two_b 8 ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  exact ⟨Cσ, N₀, fun f φ hsol N hN t ht =>
    mul_rowNorm_sq_le _ _ fun z => h f φ hsol N hN t ht z⟩

/-- **`eq:bj`, third bound, enlarged support** (rev3 L983-989 with L959; B.3.5):
`N² ‖B⁺‖²_{row,2} ≾ m`.

Proved in `BjGeneric` (`bjR_row_two_B`, a = 8). Informal proof: as `bj_row_two_B` with support `8m`: `j = l = 2` in
`two_time_integral_long`, `∬_{[0,m]²} (ε + |s-s'|)^{-1} ds ds' ≲ m log N ≲ L^σ m`. -/
theorem bjEnl_row_two_B :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ σ : ℝ, 0 < σ → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      (N : ℝ≥0∞) ^ 2 * rowNorm (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
          (fun z z' =>
            (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPairEnl Cb (cutoffScale β N) N
              (mLong β κ N) t z z') ^ 2 ≤
        ENNReal.ofReal (Cσ * lScale N ^ σ * mLong β κ N) := by
  intro ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  obtain ⟨Cσ, N₀, h⟩ := bjR_row_two_B 8 ω T β c κ W n fin ϕ Cg hD χ hχ Cb hCb σ hσ
  exact ⟨Cσ, N₀, fun f φ hsol N hN t ht =>
    mul_rowNorm_sq_le _ _ fun z => h f φ hsol N hN t ht z⟩

/-- **Row bound for the enlarged `B⁺`** (rev3 L966-979 with L959; B.3.4): for every `C > 0`, ball
factor `C₁ > 0` and `C₂`, `σ > 0` and `A ≥ 1` there are `C_σ`, `N₀` such that for `N ≥ N₀`, every
solution and `t ∈ [0, T]`, outside `μ_t^{⊗N}`-(outer) probability `e^{-A p}`, `eq:occ` implies
`B⁺_i ≤ C_σ L^σ m M_1` for all `i` (`B⁺ = bPairEnl`, support `|R| ≤ 8m`).

SORRY LEAF, risk H. Informal proof: verbatim the proof of `rowsBPlus_core` (whose informal proof
already uses the support `|R| ≤ 8m`): `eq:projection` and dyadic summation give
`B⁺_{ik}/m ≲ min(M, 1/(N m ε |u|))`; fast pairs `|u| > 1` by conditional Bernstein
(`bernstein_row_conditional`) with mean `≲ m` (`eq:two`); slow pairs `|u| ≤ 1` need
`|R_0| ≲ m ≪ C₁ η`, so `eq:occ` applies (`O(log N)` neighbours below speed `L^{-5}`,
`min(p, N η³ r³)` at dyadic speed `r`), and `M + p^{2/3}(N η³)^{1/3}/(N m ε) ≲ M_1`
(`largecost_inequalities`). -/
theorem rowsBEnl_core :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ Cb : ℝ, 0 < Cb →
    ∀ C₁ C₂ : ℝ, 0 < C₁ → ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∃ Cσ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptionalAt A (pLong β κ N) N (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
          ¬ ∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bRowEnl Cb
                (cutoffScale β N) (mLong β κ N) t Z i ≤
              Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)} := by
  sorry

/-! ### Power counting -/

/-- `p η² ≤ 1` and `p² ≤ N`: from `p ≤ L^{5.2082} ≤ N^{1/8}` and `N ε = N^{1-β} ≥ N^{11/25}`. -/
theorem qr_p_bounds {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {N : ℕ} (hN : 1 ≤ N)
    (hp : pLong β κ N ≤ lScale N ^ (5.2082 : ℝ)) :
    pLong β κ N * etaScale β N ^ 2 ≤ 1 ∧ pLong β κ N ^ 2 ≤ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hp0 : 0 ≤ pLong β κ N := Real.rpow_nonneg (Real.rpow_nonneg hN0.le _) _
  have hp8 : pLong β κ N ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    refine hp.trans ?_
    rw [lScale, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hε : (N : ℝ) * cutoffScale β N = (N : ℝ) ^ (1 - β) := by
    rw [cutoffScale, sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
  have hNε : 0 < (N : ℝ) * cutoffScale β N := by rw [hε]; positivity
  have hη : etaScale β N ^ 2 = ((N : ℝ) * cutoffScale β N)⁻¹ := by
    rw [etaScale, ← Real.rpow_natCast, ← Real.rpow_mul hNε.le, ← Real.rpow_neg_one]
    congr 1; norm_num
  refine ⟨?_, ?_⟩
  · rw [hη, ← div_eq_mul_inv, div_le_one hNε, hε]
    refine hp8.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    linarith [hβ.2]
  · calc pLong β κ N ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 := pow_le_pow_left₀ hp0 hp8 2
      _ = (N : ℝ) ^ ((1 : ℝ) / 8 * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _

/-- **Power counting for `eq:quadrows` and the `H` rows** (consequences of `eq:largecost`,
B.2.11): there is `c > 0` such that for `N ≥ 1`, with `q = L^c ≥ 1`:
`1 ≤ p`, `ε ≤ m`, `m ≤ q^{-8}`, `N m⁴ ≤ q^{-8}`, `m³/ε² ≤ q^{-8} p`, `m² M_1/ε ≤ q^{-8}`,
`(m M_1)² p ≤ q^{-8}`, `p (m³/ε²)/N ≤ q^{-8}`. -/
theorem qr_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      1 ≤ lScale N ^ c ∧ 1 ≤ pLong β κ N ∧ cutoffScale β N ≤ mLong β κ N ∧
      mLong β κ N ≤ ((lScale N ^ c) ^ 8)⁻¹ ∧
      (N : ℝ) * mLong β κ N ^ 4 ≤ ((lScale N ^ c) ^ 8)⁻¹ ∧
      mLong β κ N ^ 3 / cutoffScale β N ^ 2 ≤ ((lScale N ^ c) ^ 8)⁻¹ * pLong β κ N ∧
      mLong β κ N ^ 2 * M1Long β N / cutoffScale β N ≤ ((lScale N ^ c) ^ 8)⁻¹ ∧
      (mLong β κ N * M1Long β N) ^ 2 * pLong β κ N ≤ ((lScale N ^ c) ^ 8)⁻¹ ∧
      pLong β κ N * (mLong β κ N ^ 3 / cutoffScale β N ^ 2) / N ≤ ((lScale N ^ c) ^ 8)⁻¹ := by
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hβ hκ
  refine ⟨cL / 24, by positivity, fun N hN => ?_⟩
  obtain ⟨-, -, h3, -, -, h6, -, h8, h9, h10⟩ := HL N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set L := lScale N with hLdef
  set q := L ^ (cL / 24) with hq
  set m := mLong β κ N with hm
  set ε := cutoffScale β N with hεd
  set p := pLong β κ N with hpd
  set M₁ := M1Long β N with hM₁
  have hL1 : 1 ≤ L := lScale_one_le hN
  have hL0 : 0 < L := by linarith
  have hq1 : 1 ≤ q := Real.one_le_rpow hL1 (by positivity)
  have hq0 : 0 < q := by linarith
  have hLc : L ^ (-cL) = (q ^ 24)⁻¹ := by
    rw [Real.rpow_neg hL0.le, hq, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  have h248 : (q ^ 24)⁻¹ ≤ (q ^ 8)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 (by norm_num))
  have hm0 : 0 < m := Real.rpow_pos_of_pos hL0 _
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hN0 _
  have hM0 : 0 < M₁ := Real.rpow_pos_of_pos hL0 _
  have hp1 : 1 ≤ p := Real.one_le_rpow hL1 (disj_aExp_pos hβ.1 hκ.1).le
  obtain ⟨hpη, hpN⟩ := qr_p_bounds hβ hN h10
  rw [hLc] at h3 h6 h8 h9
  have hm3 : m ^ 3 ≤ (q ^ 24)⁻¹ := by
    refine le_trans ?_ h8
    have : 1 * m ^ 3 ≤ (N : ℝ) * m ^ 3 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    linarith
  have hm8 : m ≤ (q ^ 8)⁻¹ := by
    have e : (q ^ 24)⁻¹ = ((q ^ 8)⁻¹) ^ 3 := by rw [inv_pow, ← pow_mul]
    rw [e] at hm3
    exact (pow_le_pow_iff_left₀ hm0.le (by positivity) (by norm_num)).1 hm3
  have hq8 : (q ^ 8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
  have hm1 : m ≤ 1 := hm8.trans hq8
  refine ⟨hq1, hp1, cutoffScale_le_mLong hβ hκ hN, hm8, ?_, ?_, h3.trans h248, ?_, ?_⟩
  · calc (N : ℝ) * m ^ 4 = (N * m ^ 3) * m := by ring
      _ ≤ (q ^ 24)⁻¹ * 1 := mul_le_mul h8 hm1 hm0.le (by positivity)
      _ ≤ (q ^ 8)⁻¹ := by rw [mul_one]; exact h248
  · exact h9.trans (mul_le_mul_of_nonneg_right h248 (by linarith))
  · have hη0 : 0 ≤ etaScale β N := Real.rpow_nonneg (by positivity) _
    calc (m * M₁) ^ 2 * p ≤ ((q ^ 24)⁻¹ * etaScale β N) ^ 2 * p :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 2) (by linarith)
      _ = ((q ^ 24)⁻¹) ^ 2 * (p * etaScale β N ^ 2) := by ring
      _ ≤ ((q ^ 24)⁻¹) ^ 2 * 1 := mul_le_mul_of_nonneg_left hpη (by positivity)
      _ ≤ (q ^ 24)⁻¹ := by
          rw [mul_one, sq]
          have : (q ^ 24)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
          nlinarith [inv_nonneg.2 (pow_nonneg hq0.le 24)]
      _ ≤ (q ^ 8)⁻¹ := h248
  · rw [div_le_iff₀ hN0]
    calc p * (m ^ 3 / ε ^ 2) ≤ p * ((q ^ 24)⁻¹ * p) := mul_le_mul_of_nonneg_left h9 (by linarith)
      _ = (q ^ 24)⁻¹ * p ^ 2 := by ring
      _ ≤ (q ^ 8)⁻¹ * N := mul_le_mul h248 hpN (by positivity) (by positivity)

/-- `N³ R² ≤ N X²` in `ℝ≥0∞` from `N R ≤ X`. -/
theorem qr_cube_le {N : ℕ} {R : ℝ≥0∞} {X : ℝ} (h : (N : ℝ≥0∞) * R ≤ ENNReal.ofReal X)
    (hX : 0 ≤ X) : (N : ℝ≥0∞) ^ 3 * R ^ 2 ≤ ENNReal.ofReal ((N : ℝ) * X ^ 2) := by
  calc (N : ℝ≥0∞) ^ 3 * R ^ 2 = N * (N * R) ^ 2 := by ring
    _ ≤ N * (ENNReal.ofReal X) ^ 2 := by gcongr
    _ = ENNReal.ofReal ((N : ℝ) * X ^ 2) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow hX, ENNReal.ofReal_natCast]

/-- Monotonicity of `‖·‖_{row,1}` for nonnegative kernels. -/
theorem qr_rowNormOne_mono {α : Type*} [MeasurableSpace α] (μ : Measure α) {k k' : α → α → ℝ}
    (hk0 : ∀ z z', 0 ≤ k z z') (hkk : ∀ z z', k z z' ≤ k' z z') :
    rowNormOne μ k ≤ rowNormOne μ k' :=
  iSup_mono fun z => lintegral_mono fun z' => by
    rw [Real.eNorm_of_nonneg (hk0 z z'), Real.eNorm_of_nonneg ((hk0 z z').trans (hkk z z'))]
    exact ENNReal.ofReal_le_ofReal (hkk z z')

/-- `5 e^{-(A+2)p} ≤ e^{-Ap}` for `p ≥ 1`. -/
theorem qr_five_exp_le {A p : ℝ} (hp : 1 ≤ p) :
    5 * Real.exp (-((A + 2) * p)) ≤ Real.exp (-(A * p)) := by
  have h2 : (5 : ℝ) ≤ Real.exp (2 * p) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 * p by linarith)
    nlinarith
  have e : Real.exp (-(A * p)) = Real.exp (2 * p) * Real.exp (-((A + 2) * p)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-! ### Expectations over ordered tuples of distinct labels -/

/-- `∫ ‖k(z, ·)‖ dμ ≤ ‖k‖_{row,1}` for a nonnegative kernel. -/
theorem qr_lintegral_le_rowNormOne {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (k : α → α → ℝ) (hk0 : ∀ z z', 0 ≤ k z z') (z : α) :
    ∫⁻ w, ENNReal.ofReal (k z w) ∂μ ≤ rowNormOne μ k := by
  refine le_trans (le_of_eq (lintegral_congr fun w => ?_))
    (le_iSup (fun z => ∫⁻ z', ‖k z z'‖ₑ ∂μ) z)
  exact (Real.eNorm_of_nonneg (hk0 z w)).symm

/-- `∫ k(z, ·)² dμ ≤ ‖k‖²_{row,2}`. -/
theorem qr_lintegral_sq_le_rowNorm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (k : α → α → ℝ) (hkz : ∀ z, Measurable (k z)) (z : α) :
    ∫⁻ w, ENNReal.ofReal (k z w ^ 2) ∂μ ≤ rowNorm μ k ^ 2 := by
  have h1 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := k z) (p := 2) (by norm_num)
    (hkz z).aestronglyMeasurable
  have h2 : eLpNorm (k z) 2 μ ^ 2 = ∫⁻ w, ENNReal.ofReal (k z w ^ 2) ∂μ := by
    have e1 : ((2 : NNReal) : ℝ≥0∞) = 2 := rfl
    have e2 : ((2 : NNReal) : ℝ) = 2 := rfl
    rw [e1, e2, ENNReal.rpow_two] at h1
    rw [h1]
    refine lintegral_congr fun w => ?_
    rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [← h2]
  exact pow_le_pow_left₀ bot_le (le_iSup (fun z => eLpNorm (fun z' => k z z') 2 μ) z) 2

/-- **Expectation over triples** (rev3 L995-996): for a nonnegative jointly measurable kernel,
`∑_{(i,k,k') distinct} E k(z_i, z_k) k(z_i, z_{k'}) ≤ N³ ‖k‖²_{row,1}` (condition on `z_i`; the
two partners are independent). -/
theorem qr_lintegral_tuples_three_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (k : α → α → ℝ) (hk : Measurable (Function.uncurry k))
    (hk0 : ∀ z z', 0 ≤ k z z') :
    ∑ T ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal (k (Z (T 0)) (Z (T 1)) * k (Z (T 0)) (Z (T 2)))
        ∂Measure.pi (fun _ : Fin N => μ) ≤ (N : ℝ≥0∞) ^ 3 * rowNormOne μ k ^ 2 := by
  classical
  have hkz : ∀ z, Measurable (k z) := fun z => hk.comp measurable_prodMk_left
  have hpt : ∀ T ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal (k (Z (T 0)) (Z (T 1)) * k (Z (T 0)) (Z (T 2)))
      ∂Measure.pi (fun _ : Fin N => μ) ≤ rowNormOne μ k ^ 2 := by
    intro T hT
    have hinj : Function.Injective T := (Finset.mem_filter.1 hT).2
    have h10 : T 1 ≠ T 0 := hinj.ne (by decide)
    have h20 : T 2 ≠ T 0 := hinj.ne (by decide)
    have h12 : T 1 ≠ T 2 := hinj.ne (by decide)
    set g : α → (Fin N → α) → ℝ≥0∞ := fun z Z =>
      ENNReal.ofReal (k z (Z (T 1))) * ENNReal.ofReal (k z (Z (T 2))) with hg
    have hgm : Measurable (Function.uncurry g) := by
      have h1 : Measurable fun q : α × (Fin N → α) => k q.1 (q.2 (T 1)) :=
        hk.comp (measurable_fst.prodMk ((measurable_pi_apply (T 1)).comp measurable_snd))
      have h2 : Measurable fun q : α × (Fin N → α) => k q.1 (q.2 (T 2)) :=
        hk.comp (measurable_fst.prodMk ((measurable_pi_apply (T 2)).comp measurable_snd))
      exact h1.ennreal_ofReal.mul h2.ennreal_ofReal
    have e1 : ∫⁻ Z, ENNReal.ofReal (k (Z (T 0)) (Z (T 1)) * k (Z (T 0)) (Z (T 2)))
        ∂Measure.pi (fun _ : Fin N => μ) = ∫⁻ Z, g (Z (T 0)) Z ∂Measure.pi (fun _ : Fin N => μ) :=
      lintegral_congr fun Z => ENNReal.ofReal_mul (hk0 _ _)
    rw [e1, lintegral_pi_centre μ (T 0) g hgm]
    calc ∫⁻ z, ∫⁻ Z, g z (Function.update Z (T 0) z) ∂Measure.pi (fun _ : Fin N => μ) ∂μ
        ≤ ∫⁻ _z, rowNormOne μ k ^ 2 ∂μ := by
          refine lintegral_mono fun z => ?_
          have e : ∀ Z : Fin N → α, g z (Function.update Z (T 0) z) =
              ENNReal.ofReal (k z (Z (T 1))) * ENNReal.ofReal (k z (Z (T 2))) := by
            intro Z
            simp only [hg, Function.update_of_ne h10, Function.update_of_ne h20]
          simp_rw [e]
          have hG : Measurable fun w : α => ENNReal.ofReal (k z w) := (hkz z).ennreal_ofReal
          have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => μ)
            (X := fun _ => fun w : α => ENNReal.ofReal (k z w))
            (fun _ => hG.aemeasurable)).indepFun h12
          have hprod := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
            ((hG.comp (measurable_pi_apply (T 1))).aemeasurable)
            ((hG.comp (measurable_pi_apply (T 2))).aemeasurable) hind
          refine (le_of_eq hprod).trans ?_
          have e1 := lintegral_pi_eval μ (T 1) _ hG
          have e2 := lintegral_pi_eval μ (T 2) _ hG
          refine le_trans (le_of_eq (congrArg₂ (· * ·) e1 e2)) ?_
          rw [sq]
          exact mul_le_mul' (qr_lintegral_le_rowNormOne μ k hk0 z)
            (qr_lintegral_le_rowNormOne μ k hk0 z)
      _ = rowNormOne μ k ^ 2 := by simp
  have hcard : (tuples N 3).card ≤ N ^ 3 := by
    unfold tuples
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_univ]
  calc _ ≤ ∑ T ∈ tuples N 3, rowNormOne μ k ^ 2 := Finset.sum_le_sum hpt
    _ = ((tuples N 3).card : ℝ≥0∞) * rowNormOne μ k ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ≥0∞) ^ 3 * rowNormOne μ k ^ 2 := by
        gcongr
        exact_mod_cast hcard

/-- **Expectation over pairs** (rev3 L995-996): `∑_{i ≠ k} E k(z_i, z_k)² ≤ N² ‖k‖²_{row,2}`. -/
theorem qr_lintegral_tuples_two_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (k : α → α → ℝ) (hk : Measurable (Function.uncurry k)) :
    ∑ T ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (k (Z (T 0)) (Z (T 1)) ^ 2)
        ∂Measure.pi (fun _ : Fin N => μ) ≤ (N : ℝ≥0∞) ^ 2 * rowNorm μ k ^ 2 := by
  classical
  have hkz : ∀ z, Measurable (k z) := fun z => hk.comp measurable_prodMk_left
  have hpt : ∀ T ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (k (Z (T 0)) (Z (T 1)) ^ 2)
      ∂Measure.pi (fun _ : Fin N => μ) ≤ rowNorm μ k ^ 2 := by
    intro T hT
    have hinj : Function.Injective T := (Finset.mem_filter.1 hT).2
    have h10 : T 1 ≠ T 0 := hinj.ne (by decide)
    set g : α → (Fin N → α) → ℝ≥0∞ := fun z Z => ENNReal.ofReal (k z (Z (T 1)) ^ 2) with hg
    have hgm : Measurable (Function.uncurry g) := by
      have h1 : Measurable fun q : α × (Fin N → α) => k q.1 (q.2 (T 1)) :=
        hk.comp (measurable_fst.prodMk ((measurable_pi_apply (T 1)).comp measurable_snd))
      exact (h1.pow_const 2).ennreal_ofReal
    have e1 : ∫⁻ Z, ENNReal.ofReal (k (Z (T 0)) (Z (T 1)) ^ 2)
        ∂Measure.pi (fun _ : Fin N => μ) = ∫⁻ Z, g (Z (T 0)) Z ∂Measure.pi (fun _ : Fin N => μ) :=
      rfl
    rw [e1, lintegral_pi_centre μ (T 0) g hgm]
    calc ∫⁻ z, ∫⁻ Z, g z (Function.update Z (T 0) z) ∂Measure.pi (fun _ : Fin N => μ) ∂μ
        ≤ ∫⁻ _z, rowNorm μ k ^ 2 ∂μ := by
          refine lintegral_mono fun z => ?_
          have e : ∀ Z : Fin N → α, g z (Function.update Z (T 0) z) =
              ENNReal.ofReal (k z (Z (T 1)) ^ 2) := by
            intro Z
            simp only [hg, Function.update_of_ne h10]
          simp_rw [e]
          have hG : Measurable fun w : α => ENNReal.ofReal (k z w ^ 2) :=
            ((hkz z).pow_const 2).ennreal_ofReal
          rw [lintegral_pi_eval μ (T 1) _ hG]
          exact qr_lintegral_sq_le_rowNorm μ k hkz z
      _ = rowNorm μ k ^ 2 := by simp
  have hcard : (tuples N 2).card ≤ N ^ 2 := by
    unfold tuples
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Finset.card_univ]
  calc _ ≤ ∑ T ∈ tuples N 2, rowNorm μ k ^ 2 := Finset.sum_le_sum hpt
    _ = ((tuples N 2).card : ℝ≥0∞) * rowNorm μ k ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ≥0∞) ^ 2 * rowNorm μ k ^ 2 := by
        gcongr
        exact_mod_cast hcard

/-! ### The expanded square and its incident sums -/

/-- `∑_i (∑_{k ≠ i} ℓ_{ik})² = ∑_{(i,k,k') distinct} ℓ_{ik} ℓ_{ik'} + ∑_{i ≠ k} ℓ_{ik}²`. -/
theorem qr_sq_sum_eq {α : Type*} {N : ℕ} (Lf : α → α → ℝ) (Z : Fin N → α) :
    ∑ i, (∑ k ∈ Finset.univ.erase i, Lf (Z i) (Z k)) ^ 2 =
      ∑ T ∈ tuples N 3, Lf (Z (T 0)) (Z (T 1)) * Lf (Z (T 0)) (Z (T 2)) +
        ∑ T ∈ tuples N 2, Lf (Z (T 0)) (Z (T 1)) ^ 2 := by
  have h3 := sum_tuples_three (fun a b c => Lf (Z a) (Z b) * Lf (Z a) (Z c))
  have h2 := sum_tuples_two (fun a b => Lf (Z a) (Z b) ^ 2)
  rw [sq_sum_expand (fun i k => Lf (Z i) (Z k)), h3, h2]

/-- The symmetric label kernel `ℓ_{ab} = 1_{a ≠ b} L(z_a, z_b)`. -/
theorem qr_label_kernel {α : Type*} {N : ℕ} (Lf : α → α → ℝ) (h0 : ∀ z z', 0 ≤ Lf z z')
    (hs : ∀ z z', Lf z z' = Lf z' z) (Z : Fin N → α) (R : ℝ)
    (hrow : ∀ a, ∑ b ∈ Finset.univ.erase a, Lf (Z a) (Z b) ≤ R) :
    ∃ ℓ : Fin N → Fin N → ℝ, (∀ a b, 0 ≤ ℓ a b) ∧ (∀ a b, ℓ a b = ℓ b a) ∧
      (∀ a, ∑ b, ℓ a b ≤ R) ∧ ∀ a b, a ≠ b → ℓ a b = Lf (Z a) (Z b) := by
  classical
  refine ⟨fun a b => if a = b then 0 else Lf (Z a) (Z b), fun a b => ?_, fun a b => ?_,
    fun a => ?_, fun a b hab => by simp [hab]⟩
  · dsimp only
    split_ifs
    · exact le_rfl
    · exact h0 _ _
  · dsimp only
    by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h, hs]
  · dsimp only
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have e : ∑ b ∈ Finset.univ.erase a, (if a = b then (0 : ℝ) else Lf (Z a) (Z b)) =
        ∑ b ∈ Finset.univ.erase a, Lf (Z a) (Z b) :=
      Finset.sum_congr rfl fun b hb => by simp [(Finset.ne_of_mem_erase hb).symm]
    rw [e]
    simpa using hrow a

/-- Incident sums of the triple part: `≤ 3 R²` if all row sums are `≤ R` (symmetric kernel). -/
theorem qr_incident_three {α : Type*} {N : ℕ} (Lf : α → α → ℝ) (h0 : ∀ z z', 0 ≤ Lf z z')
    (hs : ∀ z z', Lf z z' = Lf z' z) (Z : Fin N → α) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ a, ∑ b ∈ Finset.univ.erase a, Lf (Z a) (Z b) ≤ R) (i : Fin N) :
    ∑ T ∈ (tuples N 3).filter (fun I => ∃ a, I a = i),
      Lf (Z (T 0)) (Z (T 1)) * Lf (Z (T 0)) (Z (T 2)) ≤ 3 * R ^ 2 := by
  classical
  obtain ⟨ℓ, h0', hs', hrow', hℓ⟩ := qr_label_kernel Lf h0 hs Z R hrow
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun T hT => ?_))
    (tuple3_row ℓ h0' hs' R hR hrow' i)
  have hinj : Function.Injective T := (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).2
  rw [hℓ _ _ (hinj.ne (by decide)), hℓ _ _ (hinj.ne (by decide))]

/-- Incident sums of the pair part: `≤ 2 R²`. -/
theorem qr_incident_two {α : Type*} {N : ℕ} (Lf : α → α → ℝ) (h0 : ∀ z z', 0 ≤ Lf z z')
    (hs : ∀ z z', Lf z z' = Lf z' z) (Z : Fin N → α) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ a, ∑ b ∈ Finset.univ.erase a, Lf (Z a) (Z b) ≤ R) (i : Fin N) :
    ∑ T ∈ (tuples N 2).filter (fun I => ∃ a, I a = i), Lf (Z (T 0)) (Z (T 1)) ^ 2 ≤
      2 * R ^ 2 := by
  classical
  obtain ⟨ℓ, h0', hs', hrow', hℓ⟩ := qr_label_kernel Lf h0 hs Z R hrow
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun T hT => ?_))
    (tuple2_row ℓ h0' hs' R hR hrow' i)
  have hinj : Function.Injective T := (Finset.mem_filter.1 (Finset.mem_filter.1 hT).1).2
  rw [hℓ _ _ (hinj.ne (by decide))]

/-- **Lemma 10 for a squared row sum** (rev3 L995-998; B.3.6): for a nonnegative, symmetric,
jointly measurable kernel `L` with `N³ ‖L‖²_{row,1} ≤ E`, `N² ‖L‖²_{row,2} ≤ E` and
`2E ≤ e^{-1} u`, the configurations whose row sums are all `≤ R` (with `18 n R² ≤ u`) but with
`∑_i L_i² > 2u` have probability `≤ 2 e^{-n}`. Route: expand the square into triples and pairs
(`qr_sq_sum_eq`), one of them is `≥ u`; incident sums `≤ 3R²`, `2R²`; `exp_event_le`
(`eq:disjoint`, weight `1`) for each. -/
theorem qr_sq_rows_event {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (Lf : α → α → ℝ) (hm : Measurable (Function.uncurry Lf)) (h0 : ∀ z z', 0 ≤ Lf z z')
    (hs : ∀ z z', Lf z z' = Lf z' z) (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) (E : ℝ)
    (hE3 : (N : ℝ≥0∞) ^ 3 * rowNormOne μ Lf ^ 2 ≤ ENNReal.ofReal E)
    (hE2 : (N : ℝ≥0∞) ^ 2 * rowNorm μ Lf ^ 2 ≤ ENNReal.ofReal E)
    (hratio : 2 * E ≤ Real.exp (-1) * u) (R : ℝ) (hR : 0 ≤ R) (hRu : 18 * n * R ^ 2 ≤ u) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | (∀ a, ∑ b ∈ Finset.univ.erase a, Lf (Z a) (Z b) ≤ R) ∧
          2 * u < ∑ i, (∑ k ∈ Finset.univ.erase i, Lf (Z i) (Z k)) ^ 2} ≤
      2 * ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  have hm01 : Measurable fun x : Fin 3 → α => Lf (x 0) (x 1) :=
    (hm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable ((Function.uncurry Lf) ∘ fun x : Fin 3 → α => (x 0, x 1)))
  have hm02 : Measurable fun x : Fin 3 → α => Lf (x 0) (x 2) :=
    (hm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)) :
      Measurable ((Function.uncurry Lf) ∘ fun x : Fin 3 → α => (x 0, x 2)))
  have hm2 : Measurable fun x : Fin 2 → α => Lf (x 0) (x 1) :=
    (hm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable ((Function.uncurry Lf) ∘ fun x : Fin 2 → α => (x 0, x 1)))
  have E3 := exp_event_le μ (by norm_num : 1 ≤ 3)
    (fun (_ : Fin 3 → Fin N) (x : Fin 3 → α) => Lf (x 0) (x 1) * Lf (x 0) (x 2))
    (fun _ => hm01.mul hm02) (fun _ x => mul_nonneg (h0 _ _) (h0 _ _)) n hn u hu E
    ((qr_lintegral_tuples_three_le μ Lf hm h0).trans hE3) hratio
  have E2 := exp_event_le μ (by norm_num : 1 ≤ 2)
    (fun (_ : Fin 2 → Fin N) (x : Fin 2 → α) => Lf (x 0) (x 1) ^ 2)
    (fun _ => hm2.pow_const 2) (fun _ x => sq_nonneg _) n hn u hu E
    ((qr_lintegral_tuples_two_le μ Lf hm).trans hE2) hratio
  refine le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans ((add_le_add E3 E2).trans_eq (two_mul _).symm))
  rintro Z ⟨hrow, hbig⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnR : 0 ≤ (n : ℝ) * R ^ 2 := by positivity
  rw [qr_sq_sum_eq Lf Z] at hbig
  have i3 := qr_incident_three Lf h0 hs Z R hR hrow
  have i2 := qr_incident_two Lf h0 hs Z R hR hrow
  by_cases h3 : u ≤ ∑ T ∈ tuples N 3, Lf (Z (T 0)) (Z (T 1)) * Lf (Z (T 0)) (Z (T 2))
  · left
    simp only [Set.mem_ofPred_eq, one_mul]
    refine ⟨h3, fun i => ?_⟩
    have := i3 i
    push_cast
    nlinarith
  · right
    simp only [Set.mem_ofPred_eq, one_mul]
    refine ⟨by linarith, fun i => ?_⟩
    have := i2 i
    push_cast
    nlinarith

end CoulombCutoff
