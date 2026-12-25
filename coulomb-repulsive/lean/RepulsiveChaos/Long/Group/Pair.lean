module
public import RepulsiveChaos.Long.Group.Tent

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical
/-- First-order and second-order (Taylor) bounds for an ordered interval with base point `a`. -/
theorem taylor_ordered {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (R W A : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hR : ContinuousOn R (Icc a b)) (hRd : ∀ s ∈ Ioo a b, HasDerivAt R (W s) s)
    (hW : ContinuousOn W (Icc a b)) (hWd : ∀ s ∈ Ioo a b, HasDerivAt W (A s) s)
    (hA : ContinuousOn A (Icc a b)) :
    ‖W b - W a‖ ≤ ∫ s in a..b, ‖A s‖ ∧
    ‖R b - R a - (b - a) • W a‖ ≤ ∫ s in a..b, (b - s) * ‖A s‖ := by
  have hWint : ∫ s in a..b, A s = W b - W a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hW hWd
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hA))
  have h1 : ‖W b - W a‖ ≤ ∫ s in a..b, ‖A s‖ := by
    rw [← hWint]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hRint : ∫ s in a..b, W s = R b - R a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hR hRd
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hW))
  have hc : ∀ s : ℝ, HasDerivAt (fun x : ℝ => b - x) (-1) s := fun s => by
    simpa using (hasDerivAt_id s).const_sub b
  have hF : ∀ s ∈ Ioo a b, HasDerivAt (fun x : ℝ => (b - x) • W x) ((b - s) • A s + (-1 : ℝ) • W s) s :=
    fun s hs => (hc s).smul (hWd s hs)
  have hFc : ContinuousOn (fun x : ℝ => (b - x) • W x) (Icc a b) :=
    ((continuousOn_const.sub continuousOn_id)).smul hW
  have hG1 : ContinuousOn (fun x : ℝ => (b - x) • A x) (Icc a b) :=
    ((continuousOn_const.sub continuousOn_id)).smul hA
  have hG2 : ContinuousOn (fun x : ℝ => (-1 : ℝ) • W x) (Icc a b) := continuousOn_const.smul hW
  have hFint : ∫ s in a..b, ((b - s) • A s + (-1 : ℝ) • W s) = (fun x : ℝ => (b - x) • W x) b -
      (fun x : ℝ => (b - x) • W x) a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc hF
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hG1.add hG2))
  rw [intervalIntegral.integral_add (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hG1))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hG2))] at hFint
  have hneg : ∫ s in a..b, (-1 : ℝ) • W s = -∫ s in a..b, W s := by
    simp [intervalIntegral.integral_neg]
  rw [hneg, hRint] at hFint
  have hval : R b - R a - (b - a) • W a = ∫ s in a..b, (b - s) • A s := by
    simp only [sub_self, zero_smul, zero_sub] at hFint
    have h2 : (∫ s in a..b, (b - s) • A s) =
        ((∫ s in a..b, (b - s) • A s) + -(R b - R a)) + (R b - R a) :=
      (neg_add_cancel_right _ _).symm
    rw [h2, hFint]
    abel
  refine ⟨h1, ?_⟩
  rw [hval]
  calc ‖∫ s in a..b, (b - s) • A s‖ ≤ ∫ s in a..b, ‖(b - s) • A s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ s in a..b, (b - s) * ‖A s‖ := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hab] at hs
        simp only [norm_smul]
        rw [Real.norm_of_nonneg (by linarith [hs.2])]


/-- Weighted integral of an acceleration bound on `[c,u]`. -/
theorem weighted_accel_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E) (w P m : ℝ → ℝ) {c u CF β : ℝ} (hcu : c ≤ u)
    (hA : ContinuousOn A (Icc c u)) (hm : ContinuousOn m (Icc c u))
    (hCF : 0 ≤ CF) (hP : ∀ s ∈ Icc c u, 0 ≤ P s)
    (hforce : ∀ s ∈ Icc c u, ‖A s‖ ≤ CF * P s)
    (hm0 : ∀ s ∈ Icc c u, 0 ≤ m s) (hmw : ∀ s ∈ Icc c u, m s ≤ 4 * w s)
    (hwP : IntervalIntegrable (fun s => w s * P s) volume c u)
    (hbud : ∫ s in c..u, w s * P s ≤ β) :
    ∫ s in c..u, m s * ‖A s‖ ≤ 4 * CF * β := by
  have hint1 : IntervalIntegrable (fun s => m s * ‖A s‖) volume c u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcu]
    exact hm.mul hA.norm
  have hint2 : IntervalIntegrable (fun s => 4 * CF * (w s * P s)) volume c u :=
    hwP.const_mul _
  calc ∫ s in c..u, m s * ‖A s‖ ≤ ∫ s in c..u, 4 * CF * (w s * P s) := by
        apply intervalIntegral.integral_mono_on hcu hint1 hint2
        intro s hs
        have h1 := hforce s hs
        have h2 := hP s hs
        have h3 := hm0 s hs
        have h4 := hmw s hs
        have h5 : m s * ‖A s‖ ≤ m s * (CF * P s) := mul_le_mul_of_nonneg_left h1 h3
        have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg hCF h2)
        nlinarith
    _ = 4 * CF * ∫ s in c..u, w s * P s := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ 4 * CF * β := mul_le_mul_of_nonneg_left hbud (by linarith)

/-- Bootstrap core on a right half interval `[c,b]` of length at most `3U`. -/
theorem right_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X W A : ℝ → E) (w P d : ℝ → ℝ) {c b U Cd CF β : ℝ}
    (hU : 0 < U) (hbc : b - c ≤ 3 * U) (hCd : 0 < Cd)
    (hX : ContinuousOn X (Icc c b)) (hXd : ∀ s ∈ Ioo c b, HasDerivAt X (W s) s)
    (hW : ContinuousOn W (Icc c b)) (hWd : ∀ s ∈ Ioo c b, HasDerivAt W (A s) s)
    (hA : ContinuousOn A (Icc c b))
    (hX0 : ‖X c‖ ≤ Cd) (hW0 : U * ‖W c‖ ≤ Cd)
    (hP : ∀ s ∈ Icc c b, 0 ≤ P s) (hCF : 0 ≤ CF)
    (hforce : ∀ s ∈ Icc c b, ‖X s‖ ≤ 4 * Cd + 3 → ‖A s‖ ≤ CF * P s)
    (hd : ∀ u ∈ Icc c b, 0 ≤ d u ∧ d u ≤ b - u)
    (hw : ∀ s ∈ Icc c b, b - s ≤ 4 * w s)
    (hwnn : ∀ s, 0 ≤ w s * P s) (hwint : Integrable (fun s => w s * P s))
    (hbudG : ∫ s, w s * P s ≤ β)
    (hβ : 4 * CF * β ≤ 1) :
    ∀ u ∈ Icc c b, ‖X u‖ ≤ 4 * Cd + 1 ∧ d u * ‖W u‖ ≤ 3 * Cd + 1 := by
  have hwP : ∀ u ∈ Icc c b, IntervalIntegrable (fun s => w s * P s) volume c u :=
    fun u _ => hwint.intervalIntegrable
  have hbud : ∀ u ∈ Icc c b, ∫ s in c..u, w s * P s ≤ β := fun u hu => by
    rw [intervalIntegral.integral_of_le hu.1]
    exact (MeasureTheory.setIntegral_le_integral hwint (Filter.Eventually.of_forall hwnn)).trans hbudG
  have hsub : ∀ u ∈ Icc c b, ∀ s ∈ Icc c u, s ∈ Icc c b := fun u hu s hs =>
    ⟨hs.1, hs.2.trans hu.2⟩
  have hsubI : ∀ u ∈ Icc c b, Ioo c u ⊆ Ioo c b := fun u hu s hs =>
    ⟨hs.1, lt_of_lt_of_le hs.2 hu.2⟩
  have hXc : ∀ u ∈ Icc c b, ContinuousOn X (Icc c u) := fun u hu =>
    hX.mono (fun s hs => hsub u hu s hs)
  have hWc : ∀ u ∈ Icc c b, ContinuousOn W (Icc c u) := fun u hu =>
    hW.mono (fun s hs => hsub u hu s hs)
  have hAc : ∀ u ∈ Icc c b, ContinuousOn A (Icc c u) := fun u hu =>
    hA.mono (fun s hs => hsub u hu s hs)
  -- bootstrap
  have hboot : ∀ u ∈ Icc c b, ‖X u‖ ≤ 4 * Cd + 1 := by
    have hg : ContinuousOn (fun x => ‖X x‖) (Icc c b) := hX.norm
    have := continuity_bootstrap (t0 := c) (t1 := b) (C0 := 4 * Cd) (R0 := 4 * Cd + 3)
      (fun x => ‖X x‖) hg (by simpa using hX0.trans (by linarith)) (by linarith) ?_
    · intro u hu
      have := this u hu
      linarith
    · intro u hu hR0
      have hcu : c ≤ u := hu.1
      have hfA : ∀ s ∈ Icc c u, ‖A s‖ ≤ CF * P s := fun s hs =>
        hforce s (hsub u hu s hs) (hR0 s hs)
      obtain ⟨-, hT⟩ := taylor_ordered X W A hcu (hXc u hu)
        (fun s hs => hXd s (hsubI u hu hs)) (hWc u hu)
        (fun s hs => hWd s (hsubI u hu hs)) (hAc u hu)
      have hbd := weighted_accel_int A w P (fun s => u - s) hcu (hAc u hu)
        (continuousOn_const.sub continuousOn_id) hCF
        (fun s hs => hP s (hsub u hu s hs)) hfA
        (fun s hs => by linarith [hs.2]) (fun s hs => by
          have := hw s (hsub u hu s hs); linarith [hu.2, hs.2])
        (hwP u hu) (hbud u hu)
      have hdec : ‖X u‖ ≤ ‖X c‖ + (u - c) * ‖W c‖ + ‖X u - X c - (u - c) • W c‖ := by
        have e : X u = X c + (u - c) • W c + (X u - X c - (u - c) • W c) := by abel
        calc ‖X u‖ = ‖X c + (u - c) • W c + (X u - X c - (u - c) • W c)‖ := by rw [← e]
          _ ≤ ‖X c + (u - c) • W c‖ + ‖X u - X c - (u - c) • W c‖ := norm_add_le _ _
          _ ≤ ‖X c‖ + ‖(u - c) • W c‖ + ‖X u - X c - (u - c) • W c‖ := by
              gcongr; exact norm_add_le _ _
          _ = ‖X c‖ + (u - c) * ‖W c‖ + ‖X u - X c - (u - c) • W c‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1])]
      have hwc : (u - c) * ‖W c‖ ≤ 3 * Cd := by
        have h1 : u - c ≤ 3 * U := by linarith [hu.2]
        have h2 : 0 ≤ ‖W c‖ := norm_nonneg _
        nlinarith
      have hT' := hT.trans (by linarith : (∫ s in c..u, (u - s) * ‖A s‖) ≤ 1)
      linarith [hbd, hβ]
  intro u hu
  refine ⟨hboot u hu, ?_⟩
  obtain ⟨hd0, hdb⟩ := hd u hu
  obtain ⟨hW1, -⟩ := taylor_ordered X W A hu.1 (hXc u hu)
    (fun s hs => hXd s (hsubI u hu hs)) (hWc u hu)
    (fun s hs => hWd s (hsubI u hu hs)) (hAc u hu)
  have hbd : ∫ s in c..u, d u * ‖A s‖ ≤ 4 * CF * β :=
    weighted_accel_int A w P (fun _ => d u) hu.1 (hAc u hu) continuousOn_const hCF
      (fun s hs => hP s (hsub u hu s hs))
      (fun s hs => hforce s (hsub u hu s hs)
        (by linarith [hboot s (hsub u hu s hs)]))
      (fun s _ => hd0) (fun s hs => by
        have := hw s (hsub u hu s hs); linarith [hu.2, hs.2, (hd u hu).2])
      (hwP u hu) (hbud u hu)
  have hWu : ‖W u‖ ≤ ‖W c‖ + ∫ s in c..u, ‖A s‖ := by
    have := norm_sub_norm_le (W u) (W c)
    linarith [hW1]
  have hdW : d u * ‖W u‖ ≤ d u * ‖W c‖ + ∫ s in c..u, d u * ‖A s‖ := by
    rw [intervalIntegral.integral_const_mul]
    have := mul_le_mul_of_nonneg_left hWu hd0
    nlinarith
  have hdc : d u * ‖W c‖ ≤ 3 * Cd := by
    have h1 : d u ≤ 3 * U := by linarith [hu.1, hu.2, hdb]
    have h2 : 0 ≤ ‖W c‖ := norm_nonneg _
    nlinarith
  linarith [hdW, hbd, hβ]

/-- The base of a group lies strictly inside `(0, Hs)` with room `3U` around the midpoint. -/
theorem midwindow_strict {U t Hs : ℝ} (hU : 0 < U) (c : ℤ) (ht : t = longCellMid U c)
    (hE : longCellExtended U c ⊆ Icc 0 Hs) :
    Icc (t - 3 * U) (t + 3 * U) ⊆ Ioo 0 Hs := by
  have hL : 0 < cellLength U := by unfold cellLength longTheta; positivity
  have hlo := hE (show (c:ℝ) * cellLength U - 3 * U ∈ longCellExtended U c from by
    unfold longCellExtended; exact ⟨le_rfl, by nlinarith⟩)
  have hhi := hE (show ((c:ℝ) + 1) * cellLength U + 3 * U ∈ longCellExtended U c from by
    unfold longCellExtended; exact ⟨by nlinarith, le_rfl⟩)
  intro x hx
  subst ht
  unfold longCellMid at hx
  constructor
  · nlinarith [hlo.1, hx.1]
  · nlinarith [hhi.2, hx.2]

/-- A predecessor time of a centre lies in that centre's passage. -/
theorem prev_mem_passage {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho : ℝ)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (q : Fin fam.count) (t : ℝ)
    (ht : (fam.centre q).previous = some t) :
    t ∈ Icc (fam.centre q).passage.1 (fam.centre q).passage.2 := by
  obtain ⟨-, hcl, hch⟩ := hfam
  obtain ⟨hlt, hret, hlong, hclean, -⟩ := hcl q
  obtain ⟨m, -, seq, -, hsame, hfirst, -, hstep⟩ := hch (fam.centre q).anchor
    (fam.centre q).companion (fam.centre q).passage hlt hret hlong hclean
  obtain ⟨r0, hr0⟩ := (hsame q).1 ⟨rfl, rfl, rfl⟩
  have hr0ne : r0.val ≠ 0 := by
    intro h0
    have := (hfirst r0 h0).2
    rw [hr0, ht] at this
    simp at this
  have hlt0 : r0.val < m := r0.isLt
  set r : Fin m := ⟨r0.val - 1, by omega⟩ with hr
  have hrr : r.val + 1 = r0.val := by
    rw [hr]; simp only; omega
  have hst := hstep r r0 hrr.symm
  simp only at hst
  obtain ⟨-, -, hprev⟩ := hst
  rw [hr0, ht] at hprev
  have htt : t = (fam.centre (seq r)).time := by
    simp only [Option.some.injEq] at hprev
    exact hprev
  have hpass : (fam.centre (seq r)).passage = (fam.centre q).passage :=
    ((hsame (seq r)).2 ⟨r, rfl⟩).2.2
  have hmem := (hcl (seq r)).2.2.2.2
  rw [htt, ← hpass]
  exact hmem

/-- The tent budget of the negative passage applies to every group tent point. -/
theorem tent_budget_pt {n : ℕ} (p : StressParams) (a : StressPaths n) (full : FullStress p a)
    (H s rho : ℝ) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (hNTB : negativeTentBudget p a full H s rho) (K : GroupKey) (z : Fin n × ℝ)
    (hz : z ∈ groupTentPoints p a H s fam K) :
    ell p H * (∫ u, tent z.2 (tentHeight p a H s z.2 z.1) u * prefixFullM p a full H s u z.1)
      ≤ negativeLimit p := by
  obtain ⟨q, -, hz1, hz2⟩ := groupTentPoints_mem p a H s fam K z hz
  obtain ⟨hlt, hret, hlong, -, hmem⟩ := hfam.2.1 q
  have hmemz : z.2 ∈ Icc (fam.centre q).passage.1 (fam.centre q).passage.2 := by
    rcases hz2 with h | ⟨t, ht, h⟩
    · rw [h]; exact hmem
    · rw [h]; exact prev_mem_passage p a H s rho fam hfam q t ht
  have key := hNTB _ _ _ hlt hret hlong z.2 hmemz
  rw [← hz1] at key
  exact key

/-- The base of a group is attained at an extreme tent on each side. -/
theorem group_hull_extremes {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n)
    (hfam : fam.Valid p a H s rho) (K : GroupKey) (hK : K ∈ groupKeys p a H s fam) :
    (∃ z ∈ groupTentPoints p a H s fam K,
      z.2 + tentHeight p a H s z.2 z.1 = groupHi p a H s fam K) ∧
    (∃ z ∈ groupTentPoints p a H s fam K,
      z.2 - tentHeight p a H s z.2 z.1 = groupLo p a H s fam K) := by
  unfold groupKeys at hK
  obtain ⟨q0, -, hq0K⟩ := Finset.mem_image.1 hK
  have hz0 : ((fam.centre q0).anchor, (fam.centre q0).time) ∈ groupTentPoints p a H s fam K := by
    unfold groupTentPoints
    rw [Finset.mem_biUnion]
    refine ⟨q0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq0K⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(fam.centre q0).time, ?_, rfl⟩
    unfold centreTimes
    cases (fam.centre q0).previous <;> simp
  have hS : (groupTentPoints p a H s fam K).Nonempty := ⟨_, hz0⟩
  have hU0 : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hb := fun z hz => group_tent_point_bounds p a ha H s rho hH hs fam hfam K z hz
  have hAB : longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4 ≤
      longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4 := by linarith
  have hA : ∀ k ∈ groupTentPoints p a H s fam K, k.2 - tentHeight p a H s k.2 k.1 ≤
      longCellMid (heightUnit K.scale) K.cell - 3 * heightUnit K.scale / 4 := by
    intro k hk
    obtain ⟨h1, h2, -⟩ := hb k hk
    linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hB : ∀ k ∈ groupTentPoints p a H s fam K,
      longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale / 4 ≤
        k.2 + tentHeight p a H s k.2 k.1 := by
    intro k hk
    obtain ⟨h1, h2, -⟩ := hb k hk
    linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
  have hr : ∀ k ∈ groupTentPoints p a H s fam K, 0 ≤ tentHeight p a H s k.2 k.1 := by
    intro k hk
    obtain ⟨-, h2, -⟩ := hb k hk
    linarith
  have hbase : groupBase p a H s fam K = Icc ((groupTentPoints p a H s fam K).inf' hS
      (fun k => k.2 - tentHeight p a H s k.2 k.1))
      ((groupTentPoints p a H s fam K).sup' hS (fun k => k.2 + tentHeight p a H s k.2 k.1)) :=
    union_Icc_eq (groupTentPoints p a H s fam K) hS (fun k => k.2)
      (fun k => tentHeight p a H s k.2 k.1) hAB hr hA hB
  have hle : (groupTentPoints p a H s fam K).inf' hS (fun k => k.2 - tentHeight p a H s k.2 k.1) ≤
      (groupTentPoints p a H s fam K).sup' hS (fun k => k.2 + tentHeight p a H s k.2 k.1) :=
    (Finset.inf'_le (fun k : Fin n × ℝ => k.2 - tentHeight p a H s k.2 k.1) hz0).trans
      ((hA _ hz0).trans (hAB.trans ((hB _ hz0).trans
        (Finset.le_sup' (fun k : Fin n × ℝ => k.2 + tentHeight p a H s k.2 k.1) hz0))))
  have hlo : groupLo p a H s fam K = (groupTentPoints p a H s fam K).inf' hS
      (fun k => k.2 - tentHeight p a H s k.2 k.1) := by
    unfold groupLo
    rw [hbase]
    exact csInf_Icc hle
  have hhi : groupHi p a H s fam K = (groupTentPoints p a H s fam K).sup' hS
      (fun k => k.2 + tentHeight p a H s k.2 k.1) := by
    unfold groupHi
    rw [hbase]
    exact csSup_Icc hle
  obtain ⟨zR, hzR, hzReq⟩ := Finset.exists_mem_eq_sup' hS
    (fun k : Fin n × ℝ => k.2 + tentHeight p a H s k.2 k.1)
  obtain ⟨zL, hzL, hzLeq⟩ := Finset.exists_mem_eq_inf' hS
    (fun k : Fin n × ℝ => k.2 - tentHeight p a H s k.2 k.1)
  exact ⟨⟨zR, hzR, by rw [hhi]; exact hzReq.symm⟩, ⟨zL, hzL, by rw [hlo]; exact hzLeq.symm⟩⟩

/-- Depth of the right extreme tent: for `t* ≤ σ ≤ b = t_s + h` with `a = t_s - h ≤ t* - 3U/4`,
the tent weight dominates `b - σ`. -/
theorem tent_dom_right {ts h U t σ : ℝ} (hU : 0 < U) (hts : |ts - t| ≤ U / 16)
    (hh : 9 * U / 10 ≤ h) (hB : ts + h ≤ t + 3 * U) (htσ : t ≤ σ) (hσB : σ ≤ ts + h) :
    ts + h - σ ≤ 4 * tent ts h σ ∧ 0 ≤ tent ts h σ := by
  have h1 := (abs_le.1 hts).1
  have h2 := (abs_le.1 hts).2
  unfold tent
  rcases le_total ts σ with hc | hc
  · have habs : |σ - ts| = σ - ts := abs_of_nonneg (by linarith)
    rw [habs]
    have : h - (σ - ts) = ts + h - σ := by ring
    rw [this]
    constructor
    · have : 0 ≤ ts + h - σ := by linarith
      rw [max_eq_right this]
      linarith
    · exact le_max_left _ _
  · have habs : |σ - ts| = ts - σ := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [habs]
    have : h - (ts - σ) = σ - (ts - h) := by ring
    rw [this]
    have hpos : 0 ≤ σ - (ts - h) := by linarith
    rw [max_eq_right hpos]
    constructor
    · linarith
    · exact hpos

/-- Depth of the left extreme tent: for `ts - h ≤ σ ≤ t*`, the tent weight dominates `σ - (ts - h)`. -/
theorem tent_dom_left {ts h U t σ : ℝ} (hU : 0 < U) (hts : |ts - t| ≤ U / 16)
    (hh : 9 * U / 10 ≤ h) (hA : t - 3 * U ≤ ts - h) (hσt : σ ≤ t) (hσA : ts - h ≤ σ) :
    σ - (ts - h) ≤ 4 * tent ts h σ ∧ 0 ≤ tent ts h σ := by
  have h1 := (abs_le.1 hts).1
  have h2 := (abs_le.1 hts).2
  unfold tent
  rcases le_total σ ts with hc | hc
  · have habs : |σ - ts| = ts - σ := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [habs]
    have : h - (ts - σ) = σ - (ts - h) := by ring
    rw [this]
    have hpos : 0 ≤ σ - (ts - h) := by linarith
    rw [max_eq_right hpos]
    constructor
    · linarith
    · exact hpos
  · have habs : |σ - ts| = σ - ts := abs_of_nonneg (by linarith)
    rw [habs]
    have : h - (σ - ts) = ts + h - σ := by ring
    rw [this]
    have hpos : 0 ≤ ts + h - σ := by linarith
    rw [max_eq_right hpos]
    constructor
    · nlinarith
    · exact hpos

/-- The bootstrap core in window form: the data are `C^1` on `(t-3U, t+3U)`. -/
theorem half_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X W A : ℝ → E) (w P d : ℝ → ℝ) {t U B Cd CF β : ℝ} (hU : 0 < U) (htB : t ≤ B)
    (hB3 : B < t + 3 * U) (hCd : 0 < Cd)
    (hXc : ContinuousOn X (Icc (t - 3 * U) (t + 3 * U)))
    (hXd : ∀ s ∈ Ioo (t - 3 * U) (t + 3 * U), HasDerivAt X (W s) s)
    (hWd : ∀ s ∈ Ioo (t - 3 * U) (t + 3 * U), HasDerivAt W (A s) s)
    (hAc : ContinuousOn A (Icc (t - 3 * U) (t + 3 * U)))
    (hX0 : ‖X t‖ ≤ Cd) (hW0 : U * ‖W t‖ ≤ Cd)
    (hP : ∀ s, 0 ≤ P s) (hCF : 0 ≤ CF)
    (hforce : ∀ s ∈ Icc t B, ‖X s‖ ≤ 4 * Cd + 3 → ‖A s‖ ≤ CF * P s)
    (hd : ∀ u ∈ Icc t B, 0 ≤ d u ∧ d u ≤ B - u)
    (hw : ∀ s ∈ Icc t B, B - s ≤ 4 * w s)
    (hwnn : ∀ s, 0 ≤ w s * P s) (hwint : Integrable (fun s => w s * P s))
    (hbudG : ∫ s, w s * P s ≤ β) (hβ : 4 * CF * β ≤ 1) :
    ∀ u ∈ Icc t B, ‖X u‖ ≤ 4 * Cd + 1 ∧ d u * ‖W u‖ ≤ 3 * Cd + 1 := by
  have hsub : Icc t B ⊆ Ioo (t - 3 * U) (t + 3 * U) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine right_core X W A w P d (c := t) (b := B) hU (by linarith) hCd
    (hXc.mono (Icc_subset_Icc (by linarith) (by linarith)))
    (fun s hs => hXd s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun x hx => (hWd x (hsub hx)).continuousAt.continuousWithinAt)
    (fun s hs => hWd s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (hAc.mono (Icc_subset_Icc (by linarith) (by linarith)))
    hX0 hW0 (fun s _ => hP s) hCF hforce hd hw hwnn hwint hbudG hβ

/-- Every group tent point carries its anchor among the group labels. -/
theorem tent_anchor_label {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ)
    (fam : CentreFamily n) (K : GroupKey) (z : Fin n × ℝ)
    (hz : z ∈ groupTentPoints p a H s fam K) : z.1 ∈ groupLabels p a H s fam K := by
  obtain ⟨q, hq, hz1, -⟩ := groupTentPoints_mem p a H s fam K z hz
  unfold groupLabels
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, by simp [hz1]⟩

/-- The expanded cell of a group lies in `[0, Hs]` (from `cleanLong` at a centre of the group). -/
theorem group_cell_extended {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (K : GroupKey)
    (hK : K ∈ groupKeys p a H s fam) :
    longCellExtended (heightUnit K.scale) K.cell ⊆ Icc 0 (H * s) := by
  unfold groupKeys at hK
  obtain ⟨q0, -, hq0K⟩ := Finset.mem_image.1 hK
  have hcq0 := centre_key_facts p a H s fam K q0 hq0K
  obtain ⟨-, -, -, hclean, hmem⟩ := hfam.2.1 q0
  have h := (hclean.2 (fam.centre q0).time hmem).1
  rw [← hcq0.1, ← hcq0.2] at h
  exact h

/-- Right extreme tent: bound for the pair `(i,k)` on `[t, hi]` where `hi = ts + h`. -/
theorem pair_right_core {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s rho : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (i k : Fin n) (t U hi ts Cd CF : ℝ) (d : ℝ → ℝ)
    (hU : 0 < U) (hCd : 0 < Cd) (hCF : 0 ≤ CF) (hts : |ts - t| ≤ U / 16)
    (hh : 9 * U / 10 ≤ tentHeight p a H s ts i) (hzR : ts + tentHeight p a H s ts i = hi)
    (hi_lt : hi < t + 3 * U) (htle : t ≤ hi)
    (hwin : Icc (t - 3 * U) (t + 3 * U) ⊆ Ioo 0 (H * s))
    (hsubHs : Icc t hi ⊆ Icc 0 (H * s))
    (hd : ∀ u ∈ Icc t hi, 0 ≤ d u ∧ d u ≤ hi - u)
    (hX0 : scaledR a H t i k ≤ Cd) (hW0 : U * ‖scaledW a H t i k‖ ≤ Cd)
    (hF : ∀ σ ∈ Icc 0 (H * s), scaledR a H σ i k ≤ 4 * Cd + 3 →
      ‖scaledAccel p a H σ i - scaledAccel p a H σ k‖ ≤ CF * (ell p H * prefixFullM p a full H s σ i))
    (hβ : 4 * CF * negativeLimit p ≤ 1)
    (hbud : ell p H * (∫ u, tent ts (tentHeight p a H s ts i) u * prefixFullM p a full H s u i)
      ≤ negativeLimit p) :
    ∀ u ∈ Icc t hi, scaledR a H u i k ≤ 4 * Cd + 1 ∧ d u * ‖scaledW a H u i k‖ ≤ 3 * Cd + 1 := by
  have hH0 : 0 < H := speed_pos hH
  have hell : 0 < ell p H := ell_pos ha H hH0
  obtain ⟨hC, hD, hDD, hAc⟩ := relX_chord_facts p a ha full hfull H s t (3 * U) hH hs
    (by linarith) hwin i k
  have hbudI : ∫ σ, tent ts (tentHeight p a H s ts i) σ * (ell p H * prefixFullM p a full H s σ i)
      ≤ negativeLimit p := by
    have e : ∫ σ, tent ts (tentHeight p a H s ts i) σ * (ell p H * prefixFullM p a full H s σ i)
        = ell p H * ∫ σ, tent ts (tentHeight p a H s ts i) σ * prefixFullM p a full H s σ i := by
      rw [← integral_const_mul]
      congr 1
      funext σ
      ring
    rw [e]
    exact hbud
  have hwint : Integrable (fun σ => tent ts (tentHeight p a H s ts i) σ *
      (ell p H * prefixFullM p a full H s σ i)) := by
    have := (tentM_integrable p a full hfull H s ts (tentHeight p a H s ts i) hH0 hs i).const_mul
      (ell p H)
    convert this using 1
    funext σ
    ring
  have hwnn : ∀ σ, 0 ≤ tent ts (tentHeight p a H s ts i) σ *
      (ell p H * prefixFullM p a full H s σ i) := by
    intro σ
    apply mul_nonneg
    · unfold tent; exact le_max_left _ _
    · exact mul_nonneg hell.le (prefixFullM_nonneg p a full H s σ i)
  have hw : ∀ σ ∈ Icc t hi, hi - σ ≤ 4 * tent ts (tentHeight p a H s ts i) σ := by
    intro σ hσ
    have := tent_dom_right (ts := ts) (h := tentHeight p a H s ts i) (U := U) (t := t) (σ := σ)
      hU hts hh (by linarith) hσ.1 (by linarith [hσ.2])
    rw [hzR] at this
    exact this.1
  have hPnn : ∀ σ, 0 ≤ ell p H * prefixFullM p a full H s σ i := fun σ =>
    mul_nonneg hell.le (prefixFullM_nonneg p a full H s σ i)
  exact half_pair (fun τ => relX a (τ / H) i k) (fun τ => scaledW a H τ i k)
    (fun τ => scaledAccel p a H τ i - scaledAccel p a H τ k)
    (fun σ => tent ts (tentHeight p a H s ts i) σ) (fun σ => ell p H * prefixFullM p a full H s σ i)
    d hU htle hi_lt hCd hC hD hDD hAc hX0 hW0 hPnn hCF
    (fun σ hσ hR => hF σ (hsubHs hσ) hR) hd hw hwnn hwint hbudI hβ

/-- Right extreme tent bound for the group: pairs `(anchor of the extreme tent, k)` on `[t*, hi]`. -/
theorem pair_right_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s rho : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hNTB : negativeTentBudget p a full H s rho)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (K : GroupKey)
    (hK : K ∈ groupKeys p a H s fam) (Cd CF : ℝ) (hCd : 0 < Cd) (hCF : 0 ≤ CF)
    (hdiam : ∀ i ∈ groupLabels p a H s fam K, ∀ j ∈ groupLabels p a H s fam K,
      scaledR a H (longCellMid (heightUnit K.scale) K.cell) i j +
        heightUnit K.scale * ‖scaledW a H (longCellMid (heightUnit K.scale) K.cell) i j‖ ≤ Cd)
    (hF : ∀ i j σ, σ ∈ Icc 0 (H * s) → scaledR a H σ i j ≤ 4 * Cd + 3 →
      ‖scaledAccel p a H σ i - scaledAccel p a H σ j‖ ≤ CF * (ell p H * prefixFullM p a full H s σ i))
    (hβ : 4 * CF * negativeLimit p ≤ 1)
    (z : Fin n × ℝ) (hz : z ∈ groupTentPoints p a H s fam K)
    (hzR : z.2 + tentHeight p a H s z.2 z.1 = groupHi p a H s fam K) :
    ∀ k ∈ groupLabels p a H s fam K, ∀ u ∈ Icc (longCellMid (heightUnit K.scale) K.cell)
        (groupHi p a H s fam K),
      scaledR a H u z.1 k ≤ 4 * Cd + 1 ∧
        groupDepth p a H s fam K u * ‖scaledW a H u z.1 k‖ ≤ 3 * Cd + 1 := by
  intro k hk
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  obtain ⟨h1, h2, h3⟩ := group_tent_point_bounds p a ha H s rho hH hs fam hfam K z hz
  obtain ⟨hbase, hb1, -, hb3⟩ := group_base_geometry_core p a ha H s rho hH hs fam hfam K hK
  have htb : longCellMid (heightUnit K.scale) K.cell ∈ groupBase p a H s fam K :=
    hb1 ⟨by linarith, by linarith⟩
  rw [hbase] at htb
  obtain ⟨hlo, hhi⟩ := htb
  have hiS : groupHi p a H s fam K < longCellMid (heightUnit K.scale) K.cell + 3 * heightUnit K.scale := by
    rw [← hzR]
    have := (abs_le.1 h1).2
    linarith
  have hsubHs : Icc (longCellMid (heightUnit K.scale) K.cell) (groupHi p a H s fam K) ⊆
      Icc 0 (H * s) := by
    intro x hx
    apply hb3
    rw [hbase]
    exact ⟨by linarith [hx.1], hx.2⟩
  have hd : ∀ u ∈ Icc (longCellMid (heightUnit K.scale) K.cell) (groupHi p a H s fam K),
      0 ≤ groupDepth p a H s fam K u ∧ groupDepth p a H s fam K u ≤ groupHi p a H s fam K - u := by
    intro u hu
    unfold groupDepth
    exact ⟨le_min (by linarith [hu.1]) (by linarith [hu.2]), min_le_right _ _⟩
  have hwin := midwindow_strict hU K.cell rfl (group_cell_extended p a ha H s rho fam hfam K hK)
  have hdz := hdiam z.1 (tent_anchor_label p a H s fam K z hz) k hk
  have hR0 := scaledR_nonneg a H (longCellMid (heightUnit K.scale) K.cell) z.1 k
  have hW0' : heightUnit K.scale * ‖scaledW a H (longCellMid (heightUnit K.scale) K.cell) z.1 k‖ ≤ Cd := by
    linarith [hdz]
  have hbud := tent_budget_pt p a full H s rho fam hfam hNTB K z hz
  have hWnn := mul_nonneg hU.le (norm_nonneg (scaledW a H (longCellMid (heightUnit K.scale) K.cell) z.1 k))
  have hX0' : scaledR a H (longCellMid (heightUnit K.scale) K.cell) z.1 k ≤ Cd := by linarith [hdz]
  exact pair_right_core p a ha full hfull H s rho hH hs z.1 k
    (longCellMid (heightUnit K.scale) K.cell) (heightUnit K.scale) (groupHi p a H s fam K)
    z.2 Cd CF (fun u => groupDepth p a H s fam K u) hU hCd hCF h1 h2 hzR hiS
    (by linarith [hhi]) hwin hsubHs hd hX0' hW0' (fun σ hσ hR => hF z.1 k σ hσ hR) hβ hbud

/-- Left extreme tent: bound for the pair `(i,k)` on `[lo, t]` where `lo = ts - h`, by reflection. -/
theorem pair_left_core {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s rho : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (i k : Fin n) (t U lo ts Cd CF : ℝ) (d : ℝ → ℝ)
    (hU : 0 < U) (hCd : 0 < Cd) (hCF : 0 ≤ CF) (hts : |ts - t| ≤ U / 16)
    (hh : 9 * U / 10 ≤ tentHeight p a H s ts i) (hh2 : tentHeight p a H s ts i ≤ 21 * U / 10)
    (hzL : ts - tentHeight p a H s ts i = lo)
    (hlt : lo ≤ t)
    (hwin : Icc (t - 3 * U) (t + 3 * U) ⊆ Ioo 0 (H * s))
    (hsubHs : Icc lo t ⊆ Icc 0 (H * s))
    (hd : ∀ σ ∈ Icc lo t, 0 ≤ d σ ∧ d σ ≤ σ - lo)
    (hX0 : scaledR a H t i k ≤ Cd) (hW0 : U * ‖scaledW a H t i k‖ ≤ Cd)
    (hF : ∀ σ ∈ Icc 0 (H * s), scaledR a H σ i k ≤ 4 * Cd + 3 →
      ‖scaledAccel p a H σ i - scaledAccel p a H σ k‖ ≤ CF * (ell p H * prefixFullM p a full H s σ i))
    (hβ : 4 * CF * negativeLimit p ≤ 1)
    (hbud : ell p H * (∫ u, tent ts (tentHeight p a H s ts i) u * prefixFullM p a full H s u i)
      ≤ negativeLimit p) :
    ∀ σ ∈ Icc lo t, scaledR a H σ i k ≤ 4 * Cd + 1 ∧
      d σ * ‖scaledW a H σ i k‖ ≤ 3 * Cd + 1 := by
  have hH0 : 0 < H := speed_pos hH
  have hell : 0 < ell p H := ell_pos ha H hH0
  obtain ⟨hC, hD, hDD, hAc⟩ := relX_chord_facts p a ha full hfull H s t (3 * U) hH hs
    (by linarith) hwin i k
  have hbudI : ∫ σ, tent ts (tentHeight p a H s ts i) σ * (ell p H * prefixFullM p a full H s σ i)
      ≤ negativeLimit p := by
    have e : ∫ σ, tent ts (tentHeight p a H s ts i) σ * (ell p H * prefixFullM p a full H s σ i)
        = ell p H * ∫ σ, tent ts (tentHeight p a H s ts i) σ * prefixFullM p a full H s σ i := by
      rw [← integral_const_mul]
      congr 1
      funext σ
      ring
    rw [e]
    exact hbud
  have hwintF : Integrable (fun σ => tent ts (tentHeight p a H s ts i) σ *
      (ell p H * prefixFullM p a full H s σ i)) := by
    have := (tentM_integrable p a full hfull H s ts (tentHeight p a H s ts i) hH0 hs i).const_mul
      (ell p H)
    convert this using 1
    funext σ
    ring
  have hwnnF : ∀ σ, 0 ≤ tent ts (tentHeight p a H s ts i) σ *
      (ell p H * prefixFullM p a full H s σ i) := by
    intro σ
    apply mul_nonneg
    · unfold tent; exact le_max_left _ _
    · exact mul_nonneg hell.le (prefixFullM_nonneg p a full H s σ i)
  have hPnn : ∀ σ, 0 ≤ ell p H * prefixFullM p a full H s σ i := fun σ =>
    mul_nonneg hell.le (prefixFullM_nonneg p a full H s σ i)
  -- reflected data about t
  have hX'c : ContinuousOn (fun τ => relX a ((2 * t - τ) / H) i k) (Icc (t - 3 * U) (t + 3 * U)) :=
    hC.comp (continuous_const.sub continuous_id).continuousOn
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hX'd : ∀ τ ∈ Ioo (t - 3 * U) (t + 3 * U),
      HasDerivAt (fun τ => relX a ((2 * t - τ) / H) i k)
        (-scaledW a H (2 * t - τ) i k) τ := fun τ hτ =>
    HasDerivAt.comp_const_sub (2 * t) τ
      (hD (2 * t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  have hW'd : ∀ τ ∈ Ioo (t - 3 * U) (t + 3 * U),
      HasDerivAt (fun τ => -scaledW a H (2 * t - τ) i k)
        (scaledAccel p a H (2 * t - τ) i - scaledAccel p a H (2 * t - τ) k) τ := fun τ hτ => by
    have h := (HasDerivAt.comp_const_sub (2 * t) τ
      (hDD (2 * t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)).neg
    rw [neg_neg] at h
    exact h
  have hA'c : ContinuousOn (fun τ => scaledAccel p a H (2 * t - τ) i - scaledAccel p a H (2 * t - τ) k)
      (Icc (t - 3 * U) (t + 3 * U)) :=
    hAc.comp (continuous_const.sub continuous_id).continuousOn
      (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have e0 : (2 * t - t) = t := by ring
  have hB3 : 2 * t - lo < t + 3 * U := by
    have := (abs_le.1 hts).1
    linarith [(abs_le.1 hts).2]
  have hlo3 : t - 3 * U ≤ lo := by
    have := (abs_le.1 hts).1
    linarith
  have hfin := half_pair (fun τ => relX a ((2 * t - τ) / H) i k)
    (fun τ => -scaledW a H (2 * t - τ) i k)
    (fun τ => scaledAccel p a H (2 * t - τ) i - scaledAccel p a H (2 * t - τ) k)
    (fun τ => tent ts (tentHeight p a H s ts i) (2 * t - τ))
    (fun τ => ell p H * prefixFullM p a full H s (2 * t - τ) i)
    (fun τ => d (2 * t - τ)) hU (by linarith) hB3 hCd hX'c hX'd hW'd hA'c
    (by show ‖relX a ((2 * t - t) / H) i k‖ ≤ Cd; rw [e0]; exact hX0)
    (by show U * ‖-scaledW a H (2 * t - t) i k‖ ≤ Cd; rw [e0, norm_neg]; exact hW0)
    (fun τ => mul_nonneg hell.le (prefixFullM_nonneg p a full H s (2 * t - τ) i)) hCF
    (fun τ hτ hR => hF (2 * t - τ) (hsubHs ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) hR)
    (fun τ hτ => by
      obtain ⟨h1, h2⟩ := hd (2 * t - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      exact ⟨h1, by linarith [h2]⟩)
    (fun τ hτ => by
      have := tent_dom_left (ts := ts) (h := tentHeight p a H s ts i) (U := U) (t := t)
        (σ := 2 * t - τ) hU hts hh (by linarith [hlo3, hzL]) (by linarith [hτ.1])
        (by rw [hzL]; linarith [hτ.2])
      rw [hzL] at this
      linarith [this.1])
    (fun τ => mul_nonneg (by unfold tent; exact le_max_left _ _) (hPnn _))
    (hwintF.comp_sub_left (2 * t))
    (by
      have e : ∫ τ, tent ts (tentHeight p a H s ts i) (2 * t - τ) *
          (ell p H * prefixFullM p a full H s (2 * t - τ) i)
          = ∫ σ, tent ts (tentHeight p a H s ts i) σ *
            (ell p H * prefixFullM p a full H s σ i) :=
        integral_sub_left_eq_self (fun σ => tent ts (tentHeight p a H s ts i) σ *
          (ell p H * prefixFullM p a full H s σ i)) volume (2 * t)
      rw [e]
      exact hbudI)
    hβ
  intro σ hσ
  have hτ : 2 * t - σ ∈ Icc t (2 * t - lo) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  obtain ⟨h1, h2⟩ := hfin (2 * t - σ) hτ
  have e2 : 2 * t - (2 * t - σ) = σ := by ring
  simp only [e2, norm_neg] at h1 h2
  exact ⟨h1, h2⟩

/-- Left extreme tent bound for the group: pairs `(anchor of the left extreme tent, k)` on `[lo, t*]`. -/
theorem pair_left_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s rho : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hNTB : negativeTentBudget p a full H s rho)
    (fam : CentreFamily n) (hfam : fam.Valid p a H s rho) (K : GroupKey)
    (hK : K ∈ groupKeys p a H s fam) (Cd CF : ℝ) (hCd : 0 < Cd) (hCF : 0 ≤ CF)
    (hdiam : ∀ i ∈ groupLabels p a H s fam K, ∀ j ∈ groupLabels p a H s fam K,
      scaledR a H (longCellMid (heightUnit K.scale) K.cell) i j +
        heightUnit K.scale * ‖scaledW a H (longCellMid (heightUnit K.scale) K.cell) i j‖ ≤ Cd)
    (hF : ∀ i j σ, σ ∈ Icc 0 (H * s) → scaledR a H σ i j ≤ 4 * Cd + 3 →
      ‖scaledAccel p a H σ i - scaledAccel p a H σ j‖ ≤ CF * (ell p H * prefixFullM p a full H s σ i))
    (hβ : 4 * CF * negativeLimit p ≤ 1)
    (z : Fin n × ℝ) (hz : z ∈ groupTentPoints p a H s fam K)
    (hzL : z.2 - tentHeight p a H s z.2 z.1 = groupLo p a H s fam K) :
    ∀ k ∈ groupLabels p a H s fam K, ∀ u ∈ Icc (groupLo p a H s fam K)
        (longCellMid (heightUnit K.scale) K.cell),
      scaledR a H u z.1 k ≤ 4 * Cd + 1 ∧
        groupDepth p a H s fam K u * ‖scaledW a H u z.1 k‖ ≤ 3 * Cd + 1 := by
  intro k hk
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  obtain ⟨h1, h2, h3⟩ := group_tent_point_bounds p a ha H s rho hH hs fam hfam K z hz
  obtain ⟨hbase, hb1, -, hb3⟩ := group_base_geometry_core p a ha H s rho hH hs fam hfam K hK
  have htb : longCellMid (heightUnit K.scale) K.cell ∈ groupBase p a H s fam K :=
    hb1 ⟨by linarith, by linarith⟩
  rw [hbase] at htb
  obtain ⟨hlo, hhi⟩ := htb
  have hsubHs : Icc (groupLo p a H s fam K) (longCellMid (heightUnit K.scale) K.cell) ⊆
      Icc 0 (H * s) := by
    intro x hx
    apply hb3
    rw [hbase]
    exact ⟨hx.1, by linarith [hx.2]⟩
  have hd : ∀ σ ∈ Icc (groupLo p a H s fam K) (longCellMid (heightUnit K.scale) K.cell),
      0 ≤ groupDepth p a H s fam K σ ∧ groupDepth p a H s fam K σ ≤ σ - groupLo p a H s fam K := by
    intro σ hσ
    unfold groupDepth
    exact ⟨le_min (by linarith [hσ.1]) (by linarith [hσ.2, hhi]), min_le_left _ _⟩
  have hwin := midwindow_strict hU K.cell rfl (group_cell_extended p a ha H s rho fam hfam K hK)
  have hdz := hdiam z.1 (tent_anchor_label p a H s fam K z hz) k hk
  have hR0 := scaledR_nonneg a H (longCellMid (heightUnit K.scale) K.cell) z.1 k
  have hWnn := mul_nonneg hU.le (norm_nonneg (scaledW a H (longCellMid (heightUnit K.scale) K.cell) z.1 k))
  have hX0' : scaledR a H (longCellMid (heightUnit K.scale) K.cell) z.1 k ≤ Cd := by linarith [hdz]
  have hW0' : heightUnit K.scale * ‖scaledW a H (longCellMid (heightUnit K.scale) K.cell) z.1 k‖ ≤ Cd := by
    linarith [hdz]
  have hbud := tent_budget_pt p a full H s rho fam hfam hNTB K z hz
  exact pair_left_core p a ha full hfull H s rho hH hs z.1 k
    (longCellMid (heightUnit K.scale) K.cell) (heightUnit K.scale) (groupLo p a H s fam K) z.2 Cd CF
    (fun σ => groupDepth p a H s fam K σ) hU hCd hCF h1 h2 h3
    hzL hlo hwin hsubHs hd hX0' hW0' (fun σ hσ hR => hF z.1 k σ hσ hR) hβ hbud

theorem scaledR_symm {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    scaledR a H τ i j = scaledR a H τ j i := by
  unfold scaledR relR relX
  rw [← norm_neg, neg_sub]

theorem scaledW_norm_symm {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    ‖scaledW a H τ i j‖ = ‖scaledW a H τ j i‖ := by
  rw [← norm_neg]
  congr 1
  unfold scaledW
  abel

theorem scaledW_tri {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j l : Fin n) :
    scaledW a H τ i l = scaledW a H τ i j + scaledW a H τ j l := by
  unfold scaledW
  abel

/-- (GT8) Pairwise comparability on the whole base: `R + d_G |W| ≤ C` for all labels and all base points. -/
theorem group_pair_comparison (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho : ℝ, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ i ∈ groupLabels p a H s fam K, ∀ j ∈ groupLabels p a H s fam K,
      ∀ u ∈ groupBase p a H s fam K,
        scaledR a H u i j + groupDepth p a H s fam K u * ‖scaledW a H u i j‖ ≤ C := by
  obtain ⟨Cd, hCd, Nd, hdiamAll⟩ := group_diameter_assembly D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨CF, hCF, hFall⟩ := full_relative_force (4 * Cd + 3) (by linarith)
  refine ⟨2 * (7 * Cd + 2), by linarith, max Nd ⌈Real.exp (4 * CF)⌉₊, ?_⟩
  intro n p a hfix hN hsd full hfv H s rho hspeed hs hrho hNTB fam hfam K hK i hi j hj u hu
  have hNd : Nd ≤ p.N := le_trans (le_max_left _ _) hN
  have hNe : ⌈Real.exp (4 * CF)⌉₊ ≤ p.N := le_trans (le_max_right _ _) hN
  have hexp : Real.exp (4 * CF) ≤ (p.N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNe)
  have hNpos : (0:ℝ) < p.N := lt_of_lt_of_le (Real.exp_pos _) hexp
  have hlogN : 4 * CF ≤ logScale p.N := by
    have h1 : 4 * CF = Real.log (Real.exp (4 * CF)) := (Real.log_exp _).symm
    have h2 : Real.log (Real.exp (4 * CF)) ≤ Real.log (p.N : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hexp
    have h3 : Real.log (p.N : ℝ) ≤ Real.log (2 * (p.N : ℝ)) :=
      Real.log_le_log hNpos (by linarith)
    unfold logScale
    linarith
  have hL0 : 0 < logScale p.N := by
    have : 0 < CF := hCF
    linarith
  have hβ : 4 * CF * negativeLimit p ≤ 1 := by
    unfold negativeLimit
    have h := mul_le_mul_of_nonneg_right hlogN (inv_nonneg.2 hL0.le)
    rwa [mul_inv_cancel₀ hL0.ne'] at h
  have hF : ∀ i j σ, σ ∈ Icc 0 (H * s) → scaledR a H σ i j ≤ 4 * Cd + 3 →
      ‖scaledAccel p a H σ i - scaledAccel p a H σ j‖ ≤
        CF * (ell p H * prefixFullM p a full H s σ i) := by
    intro i j σ hσH hR
    have := hFall p a hsd full hfv H s σ hspeed hs hσH i j hR
    rwa [mul_assoc] at this
  have hdiam := hdiamAll p a hfix hNd full H s rho ⟨hsd, hfv, hspeed, hs, hrho, hNTB⟩ fam hfam K hK
  dsimp only at hdiam
  obtain ⟨-, hdiam⟩ := hdiam
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  obtain ⟨hbEq, hb1, -, -⟩ := group_base_geometry_core p a hsd H s rho hspeed hs fam hfam K hK
  have htmem : longCellMid (heightUnit K.scale) K.cell ∈ groupBase p a H s fam K :=
    hb1 ⟨by linarith, by linarith⟩
  rw [hbEq] at htmem
  obtain ⟨hloT, hhiT⟩ := htmem
  obtain ⟨⟨zR, hzR, hzRe⟩, ⟨zL, hzL, hzLe⟩⟩ := group_hull_extremes p a hsd H s rho hspeed hs fam hfam K hK
  rw [hbEq] at hu
  have hR := pair_right_bound p a hsd full hfv H s rho hspeed hs hNTB fam hfam K hK Cd CF hCd hCF.le
    hdiam hF hβ zR hzR hzRe
  have hL := pair_left_bound p a hsd full hfv H s rho hspeed hs hNTB fam hfam K hK Cd CF hCd hCF.le
    hdiam hF hβ zL hzL hzLe
  have hd0 : 0 ≤ groupDepth p a H s fam K u := by
    unfold groupDepth
    exact le_min (by linarith [hu.1]) (by linarith [hu.2])
  rcases le_total u (longCellMid (heightUnit K.scale) K.cell) with hut | hut
  · have hu2 : u ∈ Icc (groupLo p a H s fam K) (longCellMid (heightUnit K.scale) K.cell) :=
      ⟨hu.1, hut⟩
    have hpi := hL i hi u hu2
    have hpj := hL j hj u hu2
    have tri := lof_scaledR_tri a H u i zL.1 j
    rw [scaledR_symm a H u i zL.1] at tri
    have hW := scaledW_tri a H u i zL.1 j
    have hWn : ‖scaledW a H u i j‖ ≤ ‖scaledW a H u i zL.1‖ + ‖scaledW a H u zL.1 j‖ := by
      rw [hW]; exact norm_add_le _ _
    have h1 := mul_le_mul_of_nonneg_left hWn hd0
    rw [mul_add, scaledW_norm_symm a H u i zL.1] at h1
    linarith [hpi.1, hpj.1, hpi.2, hpj.2, tri, h1]
  · have hu2 : u ∈ Icc (longCellMid (heightUnit K.scale) K.cell) (groupHi p a H s fam K) :=
      ⟨hut, hu.2⟩
    have hpi := hR i hi u hu2
    have hpj := hR j hj u hu2
    have tri := lof_scaledR_tri a H u i zR.1 j
    rw [scaledR_symm a H u i zR.1] at tri
    have hW := scaledW_tri a H u i zR.1 j
    have hWn : ‖scaledW a H u i j‖ ≤ ‖scaledW a H u i zR.1‖ + ‖scaledW a H u zR.1 j‖ := by
      rw [hW]; exact norm_add_le _ _
    have h1 := mul_le_mul_of_nonneg_left hWn hd0
    rw [mul_add, scaledW_norm_symm a H u i zR.1] at h1
    linarith [hpi.1, hpj.1, hpi.2, hpj.2, tri, h1]

end RepulsiveChaos
