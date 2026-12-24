module

public import VPFPChaos.Endgame.Statements
public import VPFPChaos.Endgame.DeltaGood
public import VPFPChaos.Setting.SecondaryStatements

/-! # The pair occupation for a good stop, from the shell estimate (companion note, L172-176)

`occ_pair_of`: dyadic shells. For `b ≤ r < D`, `r^{-4} ≤ (2^j b)^{-4}` on the shell `2^j b ≤ r < 2^{j+1} b`, `j ≤ J` with `2^J b ≤ D < 2^{J+1} b`,
and `1 ≤ ⟨u⟩`, so the integrand is at most `∑_j (2^j b)^{-4} ⟨u⟩ 1_{r ≤ 2 (2^j b)}`; the shell estimate `occ_shell` with `h = 2^j b` gives
`C (2^j b)^{-1}`, and the geometric series is at most `2 C b^{-1} = 2 C N^{2/3}`. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

/-! ## The statements -/

/-- The statement of `occ_shell` (blueprint E8, without the hypothesis `OccStar`): time spent by a pair at short distances. -/
def OccShellStatement (I : Interaction) : Prop :=
  ∀ (T : ℝ≥0) (c : StopConsts), c.Ok I T →
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (ζ : Sp N → ℝ≥0∞), N0 ≤ N →
      IsGoodStop I T N fIn W c ζ → ∀ (i j : Fin N), i ≠ j → ∀ h : ℝ, bR N ≤ h → h ≤ Dd N →
        ∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
            ENNReal.ofReal (jb ((solAt I p.2 p.1.1 u.toNNReal i).2 - (solAt I p.2 p.1.1 u.toNNReal j).2)) *
              (if rd I.geom (solAt I p.2 p.1.1 u.toNNReal i).1 (solAt I p.2 p.1.1 u.toNNReal j).1 ≤ 2 * h then 1 else 0)
            else 0)) ∂(PP fIn N W) ≤ ENNReal.ofReal (C * h ^ 3)

/-- The statement of `occ_pair` (blueprint E8, without the hypothesis `OccStar`). -/
def OccPairStatement (I : Interaction) : Prop :=
  ∀ (T : ℝ≥0) (c : StopConsts), c.Ok I T →
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (ζ : Sp N → ℝ≥0∞), N0 ≤ N →
      IsGoodStop I T N fIn W c ζ → ∀ (i j : Fin N), i ≠ j →
        ∫⁻ p, pairOccupation I T (bR N) (Dd N) i j p.1.1 p.2 (ζ p) ∂(PP fIn N W)
          ≤ ENNReal.ofReal (C * (N : ℝ) ^ (2 / 3 : ℝ))

/-! ## The observable and the integrand of `pairOccupation` -/

/-- The observable `⟨u⟩ 1_{r ≤ 2h}` of the pair `(i,j)` at the configuration `z`. -/
noncomputable def shellObs (I : Interaction) {N : ℕ} (h : ℝ) (i j : Fin N) (z : Config N) : ℝ≥0∞ :=
  ENNReal.ofReal (jb ((z i).2 - (z j).2)) * (if rd I.geom (z i).1 (z j).1 ≤ 2 * h then 1 else 0)

/-- The integrand of `pairOccupation`, at the real time `t`. -/
noncomputable def occInt (I : Interaction) {N : ℕ} (b D : ℝ) (i j : Fin N) (z0 : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ) : ℝ≥0∞ :=
  open Classical in
  if h : (t.toNNReal : ℝ≥0∞) < lifetime I w z0 then
    let r : ℝ := Metric.infDist ((solOf I h t i).1 - (solOf I h t j).1) I.geom.periods
    if b ≤ r ∧ r < D then ENNReal.ofReal (r ^ (-4 : ℤ)) else 0
  else 0

theorem pairOccupation_eq (I : Interaction) (T : ℝ≥0) {N : ℕ} (b D : ℝ) (i j : Fin N) (z0 : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) (ζ : ℝ≥0∞) :
    pairOccupation I T b D i j z0 w ζ =
      ∫⁻ t in {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < ζ}, occInt I b D i j z0 w t := rfl

/-- `1 ≤ ⟨u⟩`. -/
theorem one_le_jb (v : Pos) : 1 ≤ jb v := by
  unfold jb
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg ‖v‖]

/-- A dyadic exponent: `2^J b ≤ D < 2^{J+1} b` when `b ≤ D`. -/
theorem exists_dyadic {b D : ℝ} (hb : 0 < b) (hbD : b ≤ D) : ∃ J : ℕ, 2 ^ J * b ≤ D ∧ D < 2 ^ (J + 1) * b := by
  obtain ⟨J, h1, h2⟩ := exists_nat_pow_near (x := D / b) (y := (2 : ℝ)) (by rwa [le_div_iff₀ hb, one_mul]) one_lt_two
  refine ⟨J, ?_, ?_⟩
  · rwa [le_div_iff₀ hb] at h1
  · rwa [div_lt_iff₀ hb] at h2

/-- **The dyadic decomposition**: for `t < lifetime`, the integrand is at most the sum over the shells. -/
theorem occInt_le (I : Interaction) {N : ℕ} {b D : ℝ} (hb : 0 < b) {J : ℕ} (hJ : D < 2 ^ (J + 1) * b)
    (i j : Fin N) (z0 : Config N) (w : Fin N → C(ℝ≥0, Pos)) {t : ℝ} (ht : 0 ≤ t)
    (hl : (t.toNNReal : ℝ≥0∞) < lifetime I w z0) :
    occInt I b D i j z0 w t ≤ ∑ m ∈ Finset.range (J + 1),
      ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) * shellObs I ((2 : ℝ) ^ m * b) i j (solAt I w z0 t.toNNReal) := by
  have hz : solOf I hl t = solAt I w z0 t.toNNReal := by
    unfold solAt
    rw [dite_eq_left hl, Real.coe_toNNReal t ht]
  unfold occInt
  rw [dite_eq_left hl]
  simp only []
  rw [hz]
  set r : ℝ := Metric.infDist ((solAt I w z0 t.toNNReal i).1 - (solAt I w z0 t.toNNReal j).1) I.geom.periods with hr
  by_cases hbr : b ≤ r ∧ r < D
  · rw [ite_eq_left hbr]
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := r / b) (y := (2 : ℝ))
      (by rw [le_div_iff₀ hb, one_mul]; exact hbr.1) one_lt_two
    rw [le_div_iff₀ hb] at hm1
    rw [div_lt_iff₀ hb] at hm2
    have hmJ : m < J + 1 := by
      by_contra hcon
      push Not at hcon
      have : (2 : ℝ) ^ (J + 1) * b ≤ 2 ^ m * b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcon) hb.le
      linarith [hbr.2]
    refine le_trans ?_ (Finset.single_le_sum (f := fun m : ℕ => ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) *
      shellObs I ((2 : ℝ) ^ m * b) i j (solAt I w z0 t.toNNReal)) (fun _ _ => zero_le) (Finset.mem_range.2 hmJ))
    have hpos : 0 < (2 : ℝ) ^ m * b := by positivity
    have hobs : 1 ≤ shellObs I ((2 : ℝ) ^ m * b) i j (solAt I w z0 t.toNNReal) := by
      unfold shellObs
      have hrd : rd I.geom (solAt I w z0 t.toNNReal i).1 (solAt I w z0 t.toNNReal j).1 ≤ 2 * ((2 : ℝ) ^ m * b) := by
        change r ≤ _
        rw [pow_succ] at hm2
        linarith
      rw [ite_eq_left hrd, mul_one, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_jb _)
    calc ENNReal.ofReal (r ^ (-4 : ℤ)) ≤ ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [zpow_neg, zpow_neg]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hm1 _)
      _ = ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_right hobs _
  · rw [ite_eq_right hbr]
    exact zero_le

/-! ## Measurability -/

theorem measurable_rd_pair (G : Geometry) : Measurable (fun q : Pos × Pos => rd G q.1 q.2) := by
  unfold rd
  exact ((Metric.continuous_infDist_pt G.periods).comp (continuous_fst.sub continuous_snd)).measurable

theorem measurable_jb : Measurable jb := by
  unfold jb
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_norm.pow_const 2)))

theorem measurable_shellObs (I : Interaction) {N : ℕ} (h : ℝ) (i j : Fin N) : Measurable (shellObs I h i j) := by
  unfold shellObs
  have hsub : Measurable (fun z : Config N => (z i).2 - (z j).2) :=
    ((measurable_snd.comp (measurable_pi_apply i))).sub (measurable_snd.comp (measurable_pi_apply j))
  have hjb : Measurable (fun z : Config N => jb ((z i).2 - (z j).2)) := measurable_jb.comp hsub
  have h1 : Measurable (fun z : Config N => (z i).1) := measurable_fst.comp (measurable_pi_apply i)
  have h2 : Measurable (fun z : Config N => (z j).1) := measurable_fst.comp (measurable_pi_apply j)
  have hrd : Measurable (fun z : Config N => rd I.geom (z i).1 (z j).1) := by
    have := (measurable_rd_pair I.geom).comp (h1.prodMk h2)
    exact this
  have hset : MeasurableSet {z : Config N | rd I.geom (z i).1 (z j).1 ≤ 2 * h} :=
    measurableSet_le hrd measurable_const
  exact (ENNReal.measurable_ofReal.comp hjb).mul (Measurable.ite hset measurable_const measurable_const)

/-- The shell integrand, jointly measurable in `(p, t)`, for a good stop. -/
theorem measurable_shell_integrand {I : Interaction} {T : ℝ≥0} {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {c : StopConsts} {ζ : Sp N → ℝ≥0∞} (hζ : IsGoodStop I T N fIn W c ζ) (h : ℝ) (i j : Fin N) :
    Measurable (fun q : Sp N × ℝ => if (q.2.toNNReal : ℝ≥0∞) < ζ q.1 then
      shellObs I h i j (solAt I q.1.2 q.1.1.1 q.2.toNNReal) else 0) := by
  have hS := stopped_measurable I hζ.le_life hζ.lt_life hζ.adapted
  have hq : Measurable (fun q : Sp N × ℝ => (q.2.toNNReal, q.1)) :=
    (measurable_snd.real_toNNReal).prodMk measurable_fst
  have hSq := hS.comp hq
  have heq : (fun q : Sp N × ℝ => if (q.2.toNNReal : ℝ≥0∞) < ζ q.1 then
      shellObs I h i j (solAt I q.1.2 q.1.1.1 q.2.toNNReal) else 0) =
      fun q : Sp N × ℝ => if (q.2.toNNReal : ℝ≥0∞) < ζ q.1 then
        shellObs I h i j (solAt I q.1.2 q.1.1.1 (min (q.2.toNNReal : ℝ≥0∞) (ζ q.1)).toNNReal) else 0 := by
    funext q
    by_cases hlt : (q.2.toNNReal : ℝ≥0∞) < ζ q.1
    · rw [ite_eq_left hlt, ite_eq_left hlt, min_eq_left hlt.le, ENNReal.toNNReal_coe]
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  rw [heq]
  refine Measurable.ite ?_ ((measurable_shellObs I h i j).comp hSq) measurable_const
  exact measurableSet_lt (measurable_snd.real_toNNReal.coe_nnreal_ennreal) (hζ.meas.comp measurable_fst)

/-! ## The pair occupation -/

/-- The sum over the shells of `c_m · (shell integral)`, as a function of the sample. -/
theorem pairOccupation_le_shells {I : Interaction} {T : ℝ≥0} {N : ℕ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {c : StopConsts} {ζ : Sp N → ℝ≥0∞} (hζ : IsGoodStop I T N fIn W c ζ) {b D : ℝ} (hb : 0 < b) {J : ℕ}
    (hJ : D < 2 ^ (J + 1) * b) (i j : Fin N) (p : Sp N) :
    pairOccupation I T b D i j p.1.1 p.2 (ζ p) ≤ ∑ m ∈ Finset.range (J + 1),
      ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) *
        ∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
          shellObs I ((2 : ℝ) ^ m * b) i j (solAt I p.2 p.1.1 u.toNNReal) else 0) := by
  rw [pairOccupation_eq]
  have hmeas : ∀ m : ℕ, Measurable (fun u : ℝ => (if (u.toNNReal : ℝ≥0∞) < ζ p then
      shellObs I ((2 : ℝ) ^ m * b) i j (solAt I p.2 p.1.1 u.toNNReal) else 0)) := fun m =>
    (measurable_shell_integrand hζ ((2 : ℝ) ^ m * b) i j).comp measurable_prodMk_left
  have hS : MeasurableSet {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < ζ p} := by
    refine (measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_le measurable_id measurable_const).inter
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const))
  calc ∫⁻ t in {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < ζ p}, occInt I b D i j p.1.1 p.2 t
      ≤ ∫⁻ t in {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < ζ p}, ∑ m ∈ Finset.range (J + 1),
        ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) * (if (t.toNNReal : ℝ≥0∞) < ζ p then
          shellObs I ((2 : ℝ) ^ m * b) i j (solAt I p.2 p.1.1 t.toNNReal) else 0) := by
        refine setLIntegral_mono' hS fun t ht => ?_
        obtain ⟨h0, -, hz⟩ := ht
        have hz' : (t.toNNReal : ℝ≥0∞) < ζ p := hz
        have hl : (t.toNNReal : ℝ≥0∞) < lifetime I p.2 p.1.1 := hz'.trans_le (hζ.le_life p)
        refine (occInt_le I hb hJ i j p.1.1 p.2 h0 hl).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [ite_eq_left hz']
    _ ≤ ∫⁻ t in Icc (0 : ℝ) T, ∑ m ∈ Finset.range (J + 1),
        ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) * (if (t.toNNReal : ℝ≥0∞) < ζ p then
          shellObs I ((2 : ℝ) ^ m * b) i j (solAt I p.2 p.1.1 t.toNNReal) else 0) := by
        refine lintegral_mono_set fun t ht => ?_
        exact ⟨ht.1, ht.2.1⟩
    _ = _ := by
        rw [lintegral_finsetSum _ fun m _ => (hmeas m).const_mul _]
        refine Finset.sum_congr rfl fun m _ => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The geometric series: `∑_{m ≤ J} (2^m b)^{-4} C (2^m b)^3 ≤ 2 C / b`. -/
theorem shell_series {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (J : ℕ) :
    ∑ m ∈ Finset.range (J + 1), ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) *
        ENNReal.ofReal (C * ((2 : ℝ) ^ m * b) ^ 3) ≤ ENNReal.ofReal (2 * C * b⁻¹) := by
  have hterm : ∀ m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ m * b) ^ (-4 : ℤ)) * ENNReal.ofReal (C * ((2 : ℝ) ^ m * b) ^ 3) =
      ENNReal.ofReal (C * b⁻¹ * (1 / 2) ^ m) := by
    intro m
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hh : (0 : ℝ) < (2 : ℝ) ^ m * b := by positivity
    have h2 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [zpow_neg, zpow_ofNat]
    field_simp
    linear_combination (-C) * h2
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  have := sum_geometric_two_le (J + 1)
  nlinarith [inv_pos.2 hb, mul_nonneg hC (inv_pos.2 hb).le]

/-- **The pair occupation from the shell estimate.** -/
theorem occ_pair_of {I : Interaction} (h : OccShellStatement I) : OccPairStatement I := by
  intro T c hc
  obtain ⟨C, N0, hC⟩ := h T c hc
  refine ⟨2 * max C 0, max N0 1, ?_⟩
  intro N fIn W ζ hN hζ i j hij
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN0 : N0 ≤ N := (le_max_left _ _).trans hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hbpos : 0 < bR N := Real.rpow_pos_of_pos (by linarith) _
  have hbD : bR N ≤ Dd N := Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic hbpos hbD
  have hmG : ∀ m : ℕ, Measurable (fun p : Sp N => ∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
      shellObs I ((2 : ℝ) ^ m * bR N) i j (solAt I p.2 p.1.1 u.toNNReal) else 0)) := fun m =>
    (measurable_shell_integrand hζ ((2 : ℝ) ^ m * bR N) i j).lintegral_prod_right'
  calc ∫⁻ p, pairOccupation I T (bR N) (Dd N) i j p.1.1 p.2 (ζ p) ∂(PP fIn N W)
      ≤ ∫⁻ p, ∑ m ∈ Finset.range (J + 1), ENNReal.ofReal (((2 : ℝ) ^ m * bR N) ^ (-4 : ℤ)) *
        (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
          shellObs I ((2 : ℝ) ^ m * bR N) i j (solAt I p.2 p.1.1 u.toNNReal) else 0)) ∂(PP fIn N W) :=
        lintegral_mono fun p => pairOccupation_le_shells hζ hbpos hJ2 i j p
    _ = ∑ m ∈ Finset.range (J + 1), ENNReal.ofReal (((2 : ℝ) ^ m * bR N) ^ (-4 : ℤ)) *
        ∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, (if (u.toNNReal : ℝ≥0∞) < ζ p then
          shellObs I ((2 : ℝ) ^ m * bR N) i j (solAt I p.2 p.1.1 u.toNNReal) else 0)) ∂(PP fIn N W) := by
        rw [lintegral_finsetSum _ fun m _ => (hmG m).const_mul _]
        refine Finset.sum_congr rfl fun m _ => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ∑ m ∈ Finset.range (J + 1), ENNReal.ofReal (((2 : ℝ) ^ m * bR N) ^ (-4 : ℤ)) *
        ENNReal.ofReal (max C 0 * ((2 : ℝ) ^ m * bR N) ^ 3) := by
        refine Finset.sum_le_sum fun m hm => mul_le_mul_right ?_ _
        have hm' : m ≤ J := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        have h1 : bR N ≤ (2 : ℝ) ^ m * bR N :=
          le_mul_of_one_le_left hbpos.le (one_le_pow₀ (by norm_num))
        have h2 : (2 : ℝ) ^ m * bR N ≤ Dd N :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm') hbpos.le).trans hJ1
        have := hC N fIn W ζ hN0 hζ i j hij ((2 : ℝ) ^ m * bR N) h1 h2
        refine this.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ ENNReal.ofReal (2 * max C 0 * (bR N)⁻¹) := shell_series hbpos (le_max_right _ _) J
    _ = ENNReal.ofReal (2 * max C 0 * (N : ℝ) ^ (2 / 3 : ℝ)) := by
        congr 2
        unfold bR
        rw [Real.rpow_neg (by linarith), inv_inv]
    _ = _ := by rw [mul_assoc]

end VPFPChaos.Endgame
