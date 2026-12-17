module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import CoulombCutoff.Long.S4Pair.MeasAuxLipAe
public import CoulombCutoff.Long.S3Shift.Inverse

/-!
# rev3 §4.7: local Lipschitz continuity of the cutoff and of `d` (node B.4.15, claim (0))

Auxiliary to `adiff_tl_lipschitz` (`ADiffAux.lean`; rev3 L1511-1512); no numbered statement is
realised here.  The ingredients of "the implicit change is locally Lipschitz by contraction":
* `AvgCtx.bPlusPair_locLip`: `B^+_{ik}` is locally Lipschitz in `(t, z, z')`;
* `shiftCutoff_locLip`: the cutoff factor `χ(m max_j B^+_j(Z)/(c ε))` is locally Lipschitz in
  `(t, Z)`;
* `velocityShift_locLip`: `(t, Z) ↦ (d_i(t, Z))_i` is locally Lipschitz.

Main declarations: `AvgCtx.bPlusPair_locLip`, `shiftCutoff_locLip`, `velocityShift_locLip`.
-/

@[expose] public section

namespace CoulombCutoff

open Set MeasureTheory Filter Topology

/-- `B^+_{ik}` (`bPlusPair`) is locally Lipschitz in `(t, z, z')` (`m > 0`, `ε ≠ 0`, `χ` a cutoff
profile); the proof is that of `AvgCtx.dPair_locLip`. -/
theorem AvgCtx.bPlusPair_locLip (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (hχ : IsCutoffProfile c.χ) (Cb : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (N : ℕ) {m : ℝ} (hm : 0 < m) :
    LocallyLipschitz (fun q : ℝ × Phase × Phase => c.bPlusPair Cb ε N m q.1 q.2.1 q.2.2) := by
  refine locLip_of_boxLip fun T0 ρ hT0 hρ => ?_
  obtain ⟨M, B, hM0, hB, hM⟩ := relPos_box c hf hφ hT0 hm.le hρ
  obtain ⟨Lχ, hLχ0, hLχ⟩ := hχ.exists_lipschitz
  obtain ⟨LH, hLH, hHL⟩ := lipOnSet_invSq hε (max B 0)
  have hHc : Continuous fun R : Pos => (ε ^ 2 + ‖R‖ ^ 2)⁻¹ :=
    (contDiff_invSq hε).continuous
  have hχc : Continuous fun R : Pos => c.χ (‖R‖ / (4 * m)) :=
    hχ.contDiff.continuous.comp (continuous_norm.div_const _)
  unfold AvgCtx.bPlusPair
  refine LipOnSet.const_smul (V := ℝ) ?_ _
  have hG : LipOnSet (Metric.closedBall (0 : Pos) (max B 0))
      (fun R : Pos => c.χ (‖R‖ / (4 * m)) * (ε ^ 2 + ‖R‖ ^ 2)⁻¹) := by
    have ha : LipOnSet (Metric.closedBall (0 : Pos) (max B 0))
        (fun R : Pos => c.χ (‖R‖ / (4 * m))) := by
      refine ⟨Lχ / (4 * m), by positivity, fun x _ y _ => ?_⟩
      rw [Real.dist_eq, dist_eq_norm]
      calc |c.χ (‖x‖ / (4 * m)) - c.χ (‖y‖ / (4 * m))| ≤ Lχ * |‖x‖ / (4 * m) - ‖y‖ / (4 * m)| :=
            hLχ _ _
        _ = Lχ / (4 * m) * |‖x‖ - ‖y‖| := by
            rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * m)]; field_simp
        _ ≤ Lχ / (4 * m) * ‖x - y‖ := by
            gcongr; exact abs_norm_sub_norm_le _ _
    refine ha.smul_bdd (V := ℝ) ⟨LH, hLH, hHL⟩ (A := 1) (B := (ε ^ 2)⁻¹) (fun x _ => ?_)
      (fun x _ => ?_)
    · rw [abs_of_nonneg (hχ.mem_Icc_fixedCore _).1]; exact (hχ.mem_Icc_fixedCore _).2
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖x‖])
  obtain ⟨LG, hLG0, hLG⟩ := hG
  refine LipOnSet.integral hm.le (L := LG * M) (mul_nonneg hLG0 hM0) ?_ ?_
  · intro s hs q hq q' hq'
    have hs' : -s ∈ Icc (-m) m := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hR := hB q hq (-s) hs'
    have hR' := hB q' hq' (-s) hs'
    have hd := hM (-s) hs' q hq q' hq'
    have hmem : ∀ R : Pos, ‖R‖ ≤ B → R ∈ Metric.closedBall (0 : Pos) (max B 0) := fun R h => by
      rw [mem_closedBall_zero_iff]; exact h.trans (le_max_left _ _)
    have hk := hLG _ (hmem _ hR) _ (hmem _ hR')
    calc _ ≤ LG * dist (c.relPos q.1 (-s) q.2.1 q.2.2) (c.relPos q'.1 (-s) q'.2.1 q'.2.2) := hk
      _ ≤ LG * (M * dist q q') := by gcongr
      _ = _ := by ring
  · intro q hq
    refine Continuous.intervalIntegrable ?_ _ _
    have hr : Continuous fun s : ℝ => c.relPos q.1 (-s) q.2.1 q.2.2 :=
      (relPos_continuous_s c hf hφ q.1 q.2.1 q.2.2).comp continuous_neg
    exact (hχc.comp hr).mul (hHc.comp hr)

/-- Composition of (globally) locally Lipschitz maps. -/
theorem locLip_comp {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {g : β → γ} {f : α → β} (hg : LocallyLipschitz g)
    (hf : LocallyLipschitz f) : LocallyLipschitz (fun x => g (f x)) := by
  rw [← locallyLipschitzOn_univ] at hg hf ⊢
  exact measAuxAe_locallyLipschitzOn_comp hg hf (fun _ _ => mem_univ _)

/-- The coordinate projection `(t, Z) ↦ (t, z_i, z_k)` composed with a locally Lipschitz map is
locally Lipschitz. -/
theorem locLip_pairProj {N : ℕ} {V : Type*} [PseudoMetricSpace V]
    {g : ℝ × Phase × Phase → V} (hg : LocallyLipschitz g) (i k : Fin N) :
    LocallyLipschitz (fun p : ℝ × Config N => g (p.1, p.2 i, p.2 k)) := by
  have hev : ∀ i : Fin N, LipschitzWith 1 (fun p : ℝ × Config N => p.2 i) := fun i =>
    LipschitzWith.of_edist_le fun p q =>
      (edist_le_pi_edist _ _ i).trans (by rw [Prod.edist_eq]; exact le_max_right _ _)
  have hL := LipschitzWith.prod_fst.prodMk ((hev i).prodMk (hev k))
  rw [← locallyLipschitzOn_univ] at hg ⊢
  exact measAuxAe_locallyLipschitzOn_comp hg hL.locallyLipschitz.locallyLipschitzOn
    (fun _ _ => mem_univ _)

/-- The supremum over a finite nonempty index set is `1`-Lipschitz for the sup metric. -/
theorem lipschitzWith_iSup_fin {ι : Type*} [Fintype ι] [Nonempty ι] :
    LipschitzWith 1 (fun v : ι → ℝ => ⨆ i, v i) := by
  refine LipschitzWith.of_dist_le_mul fun v w => ?_
  have key : ∀ v w : ι → ℝ, (⨆ i, v i) ≤ (⨆ i, w i) + dist v w := by
    intro v w
    refine ciSup_le fun i => ?_
    have h1 : v i ≤ w i + dist v w := by
      have := dist_le_pi_dist v w i
      rw [Real.dist_eq] at this
      linarith [le_abs_self (v i - w i)]
    exact h1.trans (by gcongr; exact le_ciSup (Set.finite_range w).bddAbove i)
  rw [Real.dist_eq, abs_le]
  have h1 := key v w
  have h2 := key w v
  rw [dist_comm w v] at h2
  push_cast
  constructor <;> linarith

/-- `B^+_j(Z) = ∑_{k ≠ j} B^+_{jk}` is locally Lipschitz in `(t, Z)`. -/
theorem bPlusRow_locLip (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (hχ : IsCutoffProfile c.χ) (Cb : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) {N : ℕ} {m : ℝ} (hm : 0 < m) (j : Fin N) :
    LocallyLipschitz (fun p : ℝ × Config N => c.bPlusRow Cb ε m p.1 p.2 j) := by
  unfold AvgCtx.bPlusRow
  rw [← locallyLipschitzOn_univ]
  exact measAuxAe_locallyLipschitzOn_sum _ fun k _ =>
    (locallyLipschitzOn_univ.2 (locLip_pairProj (c.bPlusPair_locLip hf hφ hχ Cb hε N hm) j k))

/-- The cutoff factor `χ(m max_j B^+_j(Z)/(c ε))` of `eq:inverse` is locally Lipschitz in
`(t, Z)` (`N ≥ 1`). -/
theorem shiftCutoff_locLip (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (hχ : IsCutoffProfile c.χ) (Cb cc : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 < m) :
    LocallyLipschitz (fun p : ℝ × Config N => shiftCutoff c Cb ε cc m p.1 p.2) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨Lχ, hLχ0, hLχ⟩ := hχ.exists_lipschitz
  have hχl : LipschitzWith Lχ.toNNReal c.χ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ hLχ0, Real.dist_eq, Real.dist_eq]
    exact hLχ x y
  have hrow : LocallyLipschitz (fun p : ℝ × Config N => fun j : Fin N =>
      c.bPlusRow Cb ε m p.1 p.2 j) := by
    rw [← locallyLipschitzOn_univ]
    exact measAuxAe_locallyLipschitzOn_pi fun j =>
      locallyLipschitzOn_univ.2 (bPlusRow_locLip c hf hφ hχ Cb hε hm j)
  have hsup : LocallyLipschitz (fun p : ℝ × Config N =>
      ⨆ j, c.bPlusRow Cb ε m p.1 p.2 j) :=
    locLip_comp lipschitzWith_iSup_fin.locallyLipschitz hrow
  have hlin : LipschitzWith (‖m / (cc * ε)‖₊) (fun x : ℝ => m * x / (cc * ε)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← abs_mul]
    exact le_of_eq (congrArg _ (by ring))
  exact locLip_comp hχl.locallyLipschitz (locLip_comp hlin.locallyLipschitz hsup)

/-- `d(t, Z) = (d_i(t, Z))_i` is locally Lipschitz in `(t, Z)` (`m > 0`, `K_ε` Lipschitz with
`K_ε 0 = 0`). -/
theorem velocityShift_locLip (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (hχ : IsCutoffProfile c.χ) {Kε : Pos → Pos}
    {Lk : ℝ} (hLk : 0 ≤ Lk) (hK : ∀ x y, ‖Kε x - Kε y‖ ≤ Lk * ‖x - y‖) (hK0 : Kε 0 = 0)
    {N : ℕ} {m : ℝ} (hm : 0 < m) :
    LocallyLipschitz (fun p : ℝ × Config N => fun i : Fin N => velocityShift c Kε m p.1 p.2 i) := by
  rw [← locallyLipschitzOn_univ]
  refine measAuxAe_locallyLipschitzOn_pi fun i => ?_
  unfold velocityShift
  exact measAuxAe_locallyLipschitzOn_sum _ fun k _ =>
    locallyLipschitzOn_univ.2 (locLip_pairProj (c.dPair_locLip hf hφ hχ hLk hK hK0 N hm) i k)

/-- The configuration with positions of `Z` and velocities `V`. -/
def cfgMk {N : ℕ} (Z : Config N) (V : Fin N → Pos) : Config N := fun i => ((Z i).1, V i)

theorem dist_cfgMk_le {N : ℕ} (Z Z' : Config N) (V V' : Fin N → Pos) :
    dist (cfgMk Z V) (cfgMk Z' V') ≤ max (dist Z Z') (dist V V') := by
  refine (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).2 fun i => ?_
  rw [cfgMk, cfgMk, Prod.dist_eq]
  refine max_le (le_max_of_le_left ?_) (le_max_of_le_right (dist_le_pi_dist V V' i))
  exact (Prod.dist_eq (x := Z i) (y := Z' i) ▸ le_max_left _ _).trans (dist_le_pi_dist Z Z' i)

/-- **The change of velocities is locally Lipschitz by contraction** (abstract form).  If, for each
`(t, Z) ∈ [0, T] × Config N`, `tl t Z` solves `ṽ_i = v_i + χ_Z d_i(Z̃)` in the ball
`‖ṽ_i - v_i‖ ≤ c₁ ε/m` (`c₁ ≤ 1/64`), and `d` has the Lipschitz estimate `H₂` in the velocities
with constant `K₂ (m/ε) B^+` (`cc (K₂ + 1) ≤ 1/8`), then `tl` is locally Lipschitz on
`[0, T] × Config N`: the map `V ↦ v + χ_Z d(x, V)` is a `1/2`-contraction on the ball and
locally Lipschitz in the parameters `(t, Z)` (`velocityShift_locLip`, `shiftCutoff_locLip`), so
the fixed point is Lipschitz in the parameters. -/
theorem tl_locLip_of_contraction (c : AvgCtx) (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (hχ : IsCutoffProfile c.χ) {Kε : Pos → Pos}
    {Lk : ℝ} (hLk : 0 ≤ Lk) (hK : ∀ x y, ‖Kε x - Kε y‖ ≤ Lk * ‖x - y‖) (hK0 : Kε 0 = 0)
    {N : ℕ} (hN : 1 ≤ N) {m ε cc Cb T c₁ K₂ : ℝ} (hm : 0 < m) (hε : 0 < ε) (hcc : 0 < cc)
    (hCb : 0 ≤ Cb) (hK₂ : 0 ≤ K₂) (hθ : cc * (K₂ + 1) ≤ 1 / 8) (hc₁ : c₁ ≤ 1 / 64)
    (H₂ : ∀ t ∈ Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ v₁ v₁' v₂ v₂' : Pos,
      ‖v₁ - z.2‖ ≤ ε / (32 * m) → ‖v₁' - z'.2‖ ≤ ε / (32 * m) → ‖v₂ - z.2‖ ≤ ε / (32 * m) →
      ‖v₂' - z'.2‖ ≤ ε / (32 * m) →
      ‖c.dPair Kε N m t (z.1, v₁) (z'.1, v₁') - c.dPair Kε N m t (z.1, v₂) (z'.1, v₂')‖ ≤
        K₂ * (m / ε) * c.bPlusPair Cb ε N m t z z' * (‖v₁ - v₂‖ + ‖v₁' - v₂'‖))
    (tl : ℝ → Config N → Config N)
    (htl : ∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N,
      (∀ i, ‖(tl t Z i).2 - (Z i).2‖ ≤ c₁ * ε / m) ∧
        IsVelocityChange c Kε Cb ε cc m t Z (tl t Z)) :
    LocallyLipschitzOn (Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)))
      (fun q : ℝ × Config N => tl q.1 q.2) := by
  classical
  have hc₁0 : c₁ ≤ 1 / 64 := hc₁
  set S : Set (ℝ × Config N) := Icc (0 : ℝ) T ×ˢ (univ : Set (Config N)) with hS
  set s : ℝ × Config N → ℝ := fun p => shiftCutoff c Cb ε cc m p.1 p.2 with hs
  set Dfun : ℝ × Config N → (Fin N → Pos) := fun p i => velocityShift c Kε m p.1 p.2 i with hDfun
  have hDl : LocallyLipschitz Dfun := velocityShift_locLip c hf hφ hχ hLk hK hK0 hm
  have hsl : LocallyLipschitz s := shiftCutoff_locLip c hf hφ hχ Cb cc hε.ne' hN hm
  set Vs : ℝ × Config N → (Fin N → Pos) := fun p i => (tl p.1 p.2 i).2 with hVs
  set F : ℝ × Config N → (Fin N → Pos) → (Fin N → Pos) :=
    fun p V i => (p.2 i).2 + s p • Dfun (p.1, cfgMk p.2 V) i with hF
  have hsb : ∀ p, |s p| ≤ 1 := fun p => by
    simp only [hs, shiftCutoff]
    rw [abs_of_nonneg (hχ.mem_Icc_fixedCore _).1]; exact (hχ.mem_Icc_fixedCore _).2
  have htlS : ∀ p ∈ S, tl p.1 p.2 = cfgMk p.2 (Vs p) := by
    intro p hp; funext i; exact Prod.ext ((htl p.1 hp.1 p.2).2 i).1 rfl
  have hfix : ∀ p ∈ S, F p (Vs p) = Vs p := by
    intro p hp; funext i
    simp only [hF, hs, hDfun]
    have := ((htl p.1 hp.1 p.2).2 i).2
    rw [htlS p hp] at this
    exact this.symm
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
  have hcon : ∀ p ∈ S, ∀ V V' : Fin N → Pos, (∀ i, ‖V i - (p.2 i).2‖ ≤ ε / (32 * m)) →
      (∀ i, ‖V' i - (p.2 i).2‖ ≤ ε / (32 * m)) →
      ∀ i, ‖F p V i - F p V' i‖ ≤ (1 / 2) * dist V V' := by
    intro p hp V V' hV hV' i
    have hdist : ∀ j, ‖V j - V' j‖ ≤ dist V V' := fun j => by
      rw [← dist_eq_norm]; exact dist_le_pi_dist V V' j
    have hd : ‖Dfun (p.1, cfgMk p.2 V) i - Dfun (p.1, cfgMk p.2 V') i‖ ≤
        K₂ * (m / ε) * (2 * dist V V') * c.bPlusRow Cb ε m p.1 p.2 i := by
      simp only [hDfun, velocityShift, AvgCtx.bPlusRow]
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
      simp only [hF, smul_sub]; abel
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
  -- the fixed point moves at most twice the parameter defect of the map
  have hG : ∀ p ∈ S, ∀ p' ∈ S, (∀ i, ‖Vs p' i - (p.2 i).2‖ ≤ ε / (32 * m)) →
      dist (Vs p) (Vs p') ≤ 2 * dist (F p (Vs p')) (F p' (Vs p')) := by
    intro p hp p' hp' hV'
    have hrad : c₁ * ε / m ≤ ε / (32 * m) := by
      rw [div_le_div_iff₀ hm (by positivity)]
      have : 0 < ε * m := by positivity
      nlinarith
    have hV : ∀ i, ‖Vs p i - (p.2 i).2‖ ≤ ε / (32 * m) := fun i =>
      ((htl p.1 hp.1 p.2).1 i).trans hrad
    have hDnn : 0 ≤ dist (Vs p) (Vs p') := dist_nonneg
    have hδ : 0 ≤ dist (F p (Vs p')) (F p' (Vs p')) := dist_nonneg
    have hi : ∀ i, ‖Vs p i - Vs p' i‖ ≤ (1 / 2) * dist (Vs p) (Vs p') +
        dist (F p (Vs p')) (F p' (Vs p')) := by
      intro i
      have e0 : F p (Vs p) i - F p' (Vs p') i = Vs p i - Vs p' i := by
        rw [congrFun (hfix p hp) i, congrFun (hfix p' hp') i]
      have e1 : Vs p i - Vs p' i = (F p (Vs p) i - F p (Vs p') i) +
          (F p (Vs p') i - F p' (Vs p') i) := by
        rw [← e0]; abel
      rw [e1]
      refine (norm_add_le _ _).trans (add_le_add (hcon p hp _ _ hV hV' i) ?_)
      rw [← dist_eq_norm]
      exact dist_le_pi_dist (F p (Vs p')) (F p' (Vs p')) i
    have h2 : dist (Vs p) (Vs p') ≤ (1 / 2) * dist (Vs p) (Vs p') +
        dist (F p (Vs p')) (F p' (Vs p')) :=
      (dist_pi_le_iff (f := Vs p) (g := Vs p') (by positivity)).2 fun i => by
        rw [dist_eq_norm]; exact hi i
    linarith
  intro p₀ hp₀
  obtain ⟨LD, U, hU, hLD⟩ := hDl (p₀.1, tl p₀.1 p₀.2)
  obtain ⟨rD, hrD, hrDU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨Ls, Us, hUs, hLs⟩ := hsl p₀
  obtain ⟨rs, hrs, hrsU⟩ := Metric.mem_nhds_iff.1 hUs
  set W₀ : ℝ × Config N := (p₀.1, tl p₀.1 p₀.2) with hW₀d
  set V₀ := Vs p₀ with hV₀d
  have hW₀ : W₀ = (p₀.1, cfgMk p₀.2 V₀) := by rw [hW₀d, htlS p₀ hp₀]
  set BD : ℝ := ‖Dfun W₀‖ + LD * rD with hBD
  have hBD0 : 0 ≤ BD := by positivity
  set L : ℝ := 1 + Ls * BD + LD with hLd
  have hL1 : 1 ≤ L := by
    have : 0 ≤ (Ls : ℝ) * BD := by positivity
    have : (0 : ℝ) ≤ LD := LD.2
    linarith
  set r0 : ℝ := min rs (rD / 2) with hr0
  have hr0pos : 0 < r0 := lt_min hrs (by positivity)
  have hdp : ∀ p p' : ℝ × Config N, dist p.1 p'.1 ≤ dist p p' ∧ dist p.2 p'.2 ≤ dist p p' :=
    fun p p' => ⟨by rw [Prod.dist_eq]; exact le_max_left _ _,
      by rw [Prod.dist_eq]; exact le_max_right _ _⟩
  have hy : ∀ p : ℝ × Config N, ∀ V : Fin N → Pos, dist p p₀ < r0 → dist V V₀ < rD / 2 →
      dist (p.1, cfgMk p.2 V) W₀ < rD := by
    intro p V hp hV
    rw [hW₀, Prod.dist_eq]
    have h1 := (hdp p p₀).1
    have h2 := (hdp p p₀).2
    have h3 := dist_cfgMk_le p.2 p₀.2 V V₀
    have : dist p p₀ < rD / 2 := hp.trans_le (min_le_right _ _)
    refine max_lt (by simp only; linarith) ?_
    refine h3.trans_lt (max_lt (by linarith) (by linarith))
  have hDy : ∀ p : ℝ × Config N, ∀ V : Fin N → Pos, dist p p₀ < r0 → dist V V₀ < rD / 2 →
      ‖Dfun (p.1, cfgMk p.2 V)‖ ≤ BD := by
    intro p V hp hV
    have hyd := hy p V hp hV
    have h := hLD.dist_le_mul _ (hrDU hyd) W₀ (hrDU (Metric.mem_ball_self hrD))
    rw [dist_eq_norm] at h
    calc ‖Dfun (p.1, cfgMk p.2 V)‖ ≤ ‖Dfun W₀‖ + ‖Dfun (p.1, cfgMk p.2 V) - Dfun W₀‖ :=
          norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖Dfun W₀‖ + LD * rD := by
          gcongr
          exact h.trans (by gcongr)
  -- Lipschitz dependence of the map on the parameters
  have hA : ∀ p ∈ S, ∀ p' ∈ S, dist p p₀ < r0 → dist p' p₀ < r0 → ∀ V : Fin N → Pos,
      dist V V₀ < rD / 2 → dist (F p V) (F p' V) ≤ L * dist p p' := by
    intro p hp p' hp' hpr hpr' V hV
    have hyp := hy p V hpr hV
    have hyp' := hy p' V hpr' hV
    have hs1 : dist (s p) (s p') ≤ Ls * dist p p' :=
      hLs.dist_le_mul p (hrsU (Metric.mem_ball.2 (hpr.trans_le (min_le_left _ _)))) p'
        (hrsU (Metric.mem_ball.2 (hpr'.trans_le (min_le_left _ _))))
    have hD1 : dist (Dfun (p.1, cfgMk p.2 V)) (Dfun (p'.1, cfgMk p'.2 V)) ≤
        LD * dist p p' := by
      refine (hLD.dist_le_mul _ (hrDU hyp) _ (hrDU hyp')).trans ?_
      gcongr
      rw [Prod.dist_eq]
      refine max_le (hdp p p').1 ?_
      refine (dist_cfgMk_le p.2 p'.2 V V).trans ?_
      rw [dist_self]
      exact max_le (hdp p p').2 dist_nonneg |>.trans (le_refl _)
    have hDb := hDy p V hpr hV
    refine (dist_pi_le_iff (f := F p V) (g := F p' V) (by positivity)).2 fun i => ?_
    have e : F p V i - F p' V i = ((p.2 i).2 - (p'.2 i).2) +
        (s p - s p') • Dfun (p.1, cfgMk p.2 V) i +
        s p' • (Dfun (p.1, cfgMk p.2 V) i - Dfun (p'.1, cfgMk p'.2 V) i) := by
      simp only [hF, sub_smul, smul_sub]; abel
    rw [dist_eq_norm, e]
    have t1 : ‖(p.2 i).2 - (p'.2 i).2‖ ≤ dist p p' := by
      rw [← dist_eq_norm]
      refine le_trans ?_ (hdp p p').2
      refine le_trans ?_ (dist_le_pi_dist p.2 p'.2 i)
      rw [Prod.dist_eq]; exact le_max_right _ _
    have t2 : ‖(s p - s p') • Dfun (p.1, cfgMk p.2 V) i‖ ≤ Ls * BD * dist p p' := by
      rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]
      calc dist (s p) (s p') * ‖Dfun (p.1, cfgMk p.2 V) i‖
          ≤ (Ls * dist p p') * BD :=
            mul_le_mul hs1 ((norm_le_pi_norm _ i).trans hDb) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have t3 : ‖s p' • (Dfun (p.1, cfgMk p.2 V) i - Dfun (p'.1, cfgMk p'.2 V) i)‖ ≤
        LD * dist p p' := by
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hsb p')).trans ?_
      rw [← dist_eq_norm]
      exact (dist_le_pi_dist _ _ i).trans hD1
    calc _ ≤ ‖(p.2 i).2 - (p'.2 i).2‖ + ‖(s p - s p') • Dfun (p.1, cfgMk p.2 V) i‖ +
          ‖s p' • (Dfun (p.1, cfgMk p.2 V) i - Dfun (p'.1, cfgMk p'.2 V) i)‖ :=
          norm_add₃_le
      _ ≤ dist p p' + Ls * BD * dist p p' + LD * dist p p' := add_le_add (add_le_add t1 t2) t3
      _ = L * dist p p' := by rw [hLd]; ring
  have hrad : c₁ * ε / m ≤ ε / (64 * m) := by
    rw [div_le_div_iff₀ hm (by positivity)]
    have : 0 < ε * m := by positivity
    nlinarith
  have hrad2 : ε / (64 * m) + ε / (64 * m) = ε / (32 * m) := by field_simp; ring
  have hcond : ∀ p' ∈ S, ∀ p : ℝ × Config N, dist p p' ≤ ε / (64 * m) →
      ∀ W : Fin N → Pos, (∀ i, ‖W i - (p'.2 i).2‖ ≤ ε / (64 * m)) →
        ∀ i, ‖W i - (p.2 i).2‖ ≤ ε / (32 * m) := by
    intro p' hp' p hd W hW i
    have h1 : ‖(p'.2 i).2 - (p.2 i).2‖ ≤ dist p p' := by
      rw [← dist_eq_norm, dist_comm]
      refine le_trans ?_ (hdp p p').2
      refine le_trans ?_ (dist_le_pi_dist p.2 p'.2 i)
      rw [Prod.dist_eq]; exact le_max_right _ _
    calc ‖W i - (p.2 i).2‖ = ‖(W i - (p'.2 i).2) + ((p'.2 i).2 - (p.2 i).2)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε / (64 * m) + ε / (64 * m) := add_le_add (hW i) (h1.trans hd)
      _ = _ := hrad2
  have hVsb : ∀ p' ∈ S, ∀ i, ‖Vs p' i - (p'.2 i).2‖ ≤ ε / (64 * m) :=
    fun p' hp' i => ((htl p'.1 hp'.1 p'.2).1 i).trans hrad
  set r1 : ℝ := min r0 (ε / (128 * m)) with hr1
  have hr1pos : 0 < r1 := lt_min hr0pos (by positivity)
  have hr1ε : r1 ≤ ε / (128 * m) := min_le_right _ _
  have hε128 : ε / (128 * m) ≤ ε / (64 * m) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < ε * m := by positivity
    nlinarith
  -- step 1: Hölder-type estimate at `p₀`
  have step1 : ∀ p ∈ S, dist p p₀ < r1 → dist (Vs p) V₀ ≤ 2 * L * dist p p₀ := by
    intro p hp hpr
    have hpr0 : dist p p₀ < r0 := hpr.trans_le (min_le_left _ _)
    have h1 := hG p hp p₀ hp₀ (hcond p₀ hp₀ p (by linarith [hr1ε]) _ (hVsb p₀ hp₀))
    have h2 := hA p hp p₀ hp₀ hpr0 (by rw [dist_self]; exact hr0pos) V₀
      (by rw [dist_self]; positivity)
    calc dist (Vs p) V₀ ≤ 2 * dist (F p (Vs p₀)) (F p₀ (Vs p₀)) := h1
      _ ≤ 2 * (L * dist p p₀) := by gcongr
      _ = _ := by ring
  set r2 : ℝ := min r1 (rD / (4 * L)) with hr2
  have hr2pos : 0 < r2 := lt_min hr1pos (by positivity)
  have hr2r1 : r2 ≤ r1 := min_le_left _ _
  have hr2D : r2 ≤ rD / (4 * L) := min_le_right _ _
  have step2 : ∀ p ∈ S, ∀ p' ∈ S, dist p p₀ < r2 → dist p' p₀ < r2 →
      dist (Vs p) (Vs p') ≤ 2 * L * dist p p' := by
    intro p hp p' hp' hpr hpr'
    have hp'1 : dist p' p₀ < r1 := hpr'.trans_le hr2r1
    have hpr0 : dist p p₀ < r0 := (hpr.trans_le hr2r1).trans_le (min_le_left _ _)
    have hpr0' : dist p' p₀ < r0 := hp'1.trans_le (min_le_left _ _)
    have hL0 : 0 < L := by linarith
    have hV'ball : dist (Vs p') V₀ < rD / 2 := by
      refine (step1 p' hp' hp'1).trans_lt ?_
      have : dist p' p₀ * (2 * L) < rD / (4 * L) * (2 * L) :=
        mul_lt_mul_of_pos_right (hpr'.trans_le hr2D) (by positivity)
      have e : rD / (4 * L) * (2 * L) = rD / 2 := by field_simp; ring
      linarith
    have hdd : dist p p' ≤ ε / (64 * m) := by
      have := dist_triangle p p₀ p'
      rw [dist_comm p₀ p'] at this
      have h2 : r2 ≤ ε / (128 * m) := hr2r1.trans hr1ε
      have : 2 * (ε / (128 * m)) = ε / (64 * m) := by field_simp; ring
      linarith
    have h1 := hG p hp p' hp' (hcond p' hp' p hdd _ (hVsb p' hp'))
    have h2 := hA p hp p' hp' hpr0 hpr0' (Vs p') hV'ball
    calc dist (Vs p) (Vs p') ≤ 2 * dist (F p (Vs p')) (F p' (Vs p')) := h1
      _ ≤ 2 * (L * dist p p') := by gcongr
      _ = _ := by ring
  have hmem : S ∩ Metric.ball p₀ r2 ∈ 𝓝[S] p₀ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr2pos))
  refine ⟨(1 + 2 * L).toNNReal, S ∩ Metric.ball p₀ r2, hmem, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun p hp p' hp' => ?_
  rw [Real.coe_toNNReal _ (by linarith)]
  have hs2 := step2 p hp.1 p' hp'.1 (Metric.mem_ball.1 hp.2) (Metric.mem_ball.1 hp'.2)
  show dist (tl p.1 p.2) (tl p'.1 p'.2) ≤ _
  rw [htlS p hp.1, htlS p' hp'.1]
  refine (dist_cfgMk_le _ _ _ _).trans (max_le ?_ ?_)
  · have := (hdp p p').2
    nlinarith [dist_nonneg (x := p) (y := p')]
  · nlinarith [dist_nonneg (x := p) (y := p')]

end CoulombCutoff
