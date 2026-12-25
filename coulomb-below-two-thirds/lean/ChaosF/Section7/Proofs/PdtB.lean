module

public import ChaosF.Section7.Proofs.PdtA
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section6.Proofs.TestedFamily

/-! # The data along the path on the inner steps: the times and the restart without the path -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7 Set MeasureTheory

/-- The averaging interval of the inner step `j`. -/
noncomputable def pdt_F (P : Prof) (E : Env) (Kt KR : Pos → Pos) (N : ℕ) (te : ℝ) (j : ℕ) : Pred :=
  ⟨E, Kt, KR, P, startOf (avgLen E.T N) (j / nInner E.T N / nAvg E.T N),
    endOf (avgLen E.T N) te (j / nInner E.T N / nAvg E.T N)⟩

/-- The restart of the inner step `j` with no excluded labels: the tests depend only on the times. -/
noncomputable def pdt_L (E : Env) (N : ℕ) (te : ℝ) (j : ℕ) : Restart N :=
  ⟨⟨startOf (innerLen E.T N) j, endOf (innerLen E.T N) te j, scH N, scd N, ∅, likelihoodScale N⟩,
    endOf (outerLen E.T N) te (j / nInner E.T N), sch1 N, scH N,
    inMark (startOf (innerLen E.T N) j) (endOf (innerLen E.T N) te j)⟩

theorem pdt_times {T te : ℝ} {N j : ℕ} (hN : 2 ≤ N) (hnI : 1 ≤ nInner T N) (hnA : 1 ≤ nAvg T N)
    (hl : 0 < innerLen T N) (hlh : innerLen T N ≤ scH N) (hO : outerLen T N ≤ sch1 N)
    (hA : avgLen T N ≤ scTau N) (hOeq : outerLen T N = nInner T N * innerLen T N)
    (hte : 0 ≤ te) (hj : j < nSteps (innerLen T N) te) :
    let α := startOf (avgLen T N) (j / nInner T N / nAvg T N)
    let θ := endOf (avgLen T N) te (j / nInner T N / nAvg T N)
    let a := startOf (innerLen T N) j
    let b := endOf (innerLen T N) te j
    let T' := endOf (outerLen T N) te (j / nInner T N)
    0 ≤ α ∧ α ≤ a ∧ a ≤ b ∧ b ≤ T' ∧ T' ≤ θ ∧ θ ≤ te ∧ b - a ≤ scH N ∧ T' - a ≤ sch1 N ∧
      θ - α ≤ scTau N := by
  have hjl : (j:ℝ) * innerLen T N < te := by
    have h := Nat.lt_ceil.mp hj
    exact (lt_div_iff₀ hl).mp h
  set l := innerLen T N with hldef
  set i := j / nInner T N with hi
  set k := i / nAvg T N with hk
  have hi1 : i * nInner T N ≤ j := Nat.div_mul_le_self _ _
  have hi2 : j + 1 ≤ (i + 1) * nInner T N := by
    have : j < i * nInner T N + nInner T N := Nat.lt_div_mul_add (by omega)
    rw [add_mul, one_mul]
    omega
  have hk1 : k * nAvg T N ≤ i := Nat.div_mul_le_self _ _
  have hk2 : i + 1 ≤ (k + 1) * nAvg T N := by
    have : i < k * nAvg T N + nAvg T N := Nat.lt_div_mul_add (by omega)
    rw [add_mul, one_mul]
    omega
  have hAeq : avgLen T N = nAvg T N * outerLen T N := rfl
  have hO0 : 0 ≤ outerLen T N := by rw [hOeq]; positivity
  have c1 : (i:ℝ) * nInner T N ≤ j := by exact_mod_cast hi1
  have c2 : (j:ℝ) + 1 ≤ ((i:ℝ) + 1) * nInner T N := by exact_mod_cast hi2
  have c3 : (k:ℝ) * nAvg T N ≤ i := by exact_mod_cast hk1
  have c4 : (i:ℝ) + 1 ≤ ((k:ℝ) + 1) * nAvg T N := by exact_mod_cast hk2
  have eA (x : ℝ) : x * avgLen T N = (x * nAvg T N) * outerLen T N := by rw [hAeq]; ring
  have eO (x : ℝ) : x * outerLen T N = (x * nInner T N) * l := by rw [hOeq]; ring
  have h1 : (k:ℝ) * avgLen T N ≤ (i:ℝ) * outerLen T N := by
    rw [eA]; exact mul_le_mul_of_nonneg_right c3 hO0
  have h2 : (i:ℝ) * outerLen T N ≤ j * l := by
    rw [eO]; exact mul_le_mul_of_nonneg_right c1 hl.le
  have h3 : ((j:ℝ) + 1) * l ≤ ((i:ℝ) + 1) * outerLen T N := by
    rw [eO]; exact mul_le_mul_of_nonneg_right c2 hl.le
  have h4 : ((i:ℝ) + 1) * outerLen T N ≤ ((k:ℝ) + 1) * avgLen T N := by
    rw [eA]; exact mul_le_mul_of_nonneg_right c4 hO0
  have hab : (j:ℝ) * l ≤ min (((j:ℝ) + 1) * l) te :=
    le_min (by nlinarith only [hl]) hjl.le
  simp only [startOf, endOf]
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (by rw [hAeq]; exact mul_nonneg (Nat.cast_nonneg _) hO0),
    h1.trans h2, hab, min_le_min_right _ h3, min_le_min_right _ h4, min_le_right _ _, ?_, ?_, ?_⟩
  · have := min_le_left (((j:ℝ) + 1) * l) te
    linarith only [this, hlh]
  · have := min_le_left (((i:ℝ) + 1) * outerLen T N) te
    linarith only [this, h2, hO]
  · have := min_le_left (((k:ℝ) + 1) * avgLen T N) te
    linarith only [this, hA]

theorem pdt_pPlus_ge (h : ℝ) (N : ℕ) (hh : 0 ≤ h) : likelihoodScale N ≤ pPlus h N := by
  have hp : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hc0 : 0 ≤ hc h N := by
    unfold hc scD scW powScale
    exact le_min hh (by positivity)
  unfold pPlus muPlus
  exact le_mul_of_one_le_right hp (le_add_of_nonneg_right (div_nonneg hh hc0))

theorem pdt_logScale_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have h : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  change 1 ≤ Real.log (2 * (N : ℝ))
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h

theorem pdt_p_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ likelihoodScale N := by
  unfold likelihoodScale
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])

theorem pdt_tested_mono {N : ℕ} {E : Env} {a : ℝ} {mt : ℕ} {Q Q' : (ℝ → Config N) → ℝ → Prop} (h : Tested E a mt Q)
    (hQ : ∀ te ∈ obsMesh E.T N, ∀ Z : ℝ → Config N, E.Solution Z → Q Z te → Q' Z te) : Tested E a mt Q' := by
  obtain ⟨T, G, hc, ht, h⟩ := h
  exact ⟨T, G, hc, ht, fun te hte Z hZ hm => hQ te hte Z hZ (h te hte Z hZ hm)⟩

/-- The reference paths, and so the prices, only depend on the times and the scales of the step. -/
theorem pdt_path_congr {N : ℕ} {E : Env} {I I' : Step N} (ha : I.a = I'.a) (hb : I.b = I'.b)
    (back : Bool) (u : ℝ) (z : Phase) : I.path E back u z = I'.path E back u z := by
  unfold Step.path Step.from'
  rw [ha, hb]

theorem pdt_pr_congr {N : ℕ} {E : Env} {I I' : Step N} (ha : I.a = I'.a) (hb : I.b = I'.b)
    (back : Bool) (z z' : Phase) : I.pr E back z z' = I'.pr E back z z' := by
  unfold Step.pr
  simp only [pdt_path_congr ha hb, ha, hb]

theorem pdt_pu_congr {N : ℕ} {E : Env} {I I' : Step N} (ha : I.a = I'.a) (hb : I.b = I'.b)
    (hh : I.h = I'.h) (back : Bool) (z z' : Phase) : I.pu E back z z' = I'.pu E back z z' := by
  unfold Step.pu
  rw [pdt_pr_congr ha hb, hh]

theorem pdt_pb_congr {N : ℕ} {E : Env} {I I' : Step N} (ha : I.a = I'.a) (hb : I.b = I'.b)
    (hh : I.h = I'.h) (back : Bool) (z z' : Phase) : I.pb E back z z' = I'.pb E back z z' := by
  unfold Step.pb
  rw [pdt_pr_congr ha hb, pdt_pu_congr ha hb hh]

theorem pdt_near_congr {N : ℕ} {E : Env} {I I' : Step N} (ha : I.a = I'.a) (hb : I.b = I'.b)
    (hh : I.h = I'.h) (back : Bool) (z z' : Phase) : I.near E back z z' = I'.near E back z z' := by
  unfold Step.near
  rw [pdt_pr_congr ha hb, hh]

theorem pdt_Bker_congr {N : ℕ} {E : Env} {I I' : Step N} (ha : I.a = I'.a) (hb : I.b = I'.b)
    (hh : I.h = I'.h) (back : Bool) (r : ℝ) (z z' : Phase) : I.Bker E back r z z' = I'.Bker E back r z z' := by
  unfold Step.Bker
  simp only [pdt_path_congr ha hb, ha, hb, hh]

theorem pdt_prices_congr {N : ℕ} {E : Env} {I I' : Step N} (ha : I'.a = I.a) (hb : I'.b = I.b)
    (hh : I'.h = I.h) (hd : I'.d = I.d) (back : Bool) {Λ : ℝ} {S : Finset (Fin N)} {Z : Config N}
    (h : I.Prices E back Λ S Z) : I'.Prices E back Λ S Z := by
  have hn : I'.near E back = I.near E back := by
    funext z z'; exact pdt_near_congr ha hb hh back z z'
  have hpr : I'.pr E back = I.pr E back := by
    funext z z'; exact pdt_pr_congr ha hb back z z'
  have hpu : I'.pu E back = I.pu E back := by
    funext z z'; exact pdt_pu_congr ha hb hh back z z'
  have hpb : I'.pb E back = I.pb E back := by
    funext z z'; exact pdt_pb_congr ha hb hh back z z'
  refine ⟨h.speed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hn] using h.degree
  · simpa only [hn, hpu, hpb, hh] using h.sum₁
  · simpa only [hn, hpr, hpb, hh, hd] using h.sum₂
  · simpa only [hn, hpu, hpb, hh] using h.max₁
  · simpa only [hn, hpu, hpb] using h.max₂
  · simpa only [hn, hpr, hpb, hh, hd] using h.max₃

theorem pdt_mark_ok (a b h' : ℝ) (hab : a ≤ b) (hh : 0 ≤ h') :
    (∀ t, inMark a b t ∈ Icc (0:ℝ) 1) ∧ (∀ t ∈ Icc a b, inMark a b t = 1) ∧
      (∀ t, t < a - 3 * h' ∨ b + 3 * h' < t → inMark a b t = 0) ∧ Measurable (inMark a b) := by
  refine ⟨fun t => ?_, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · unfold inMark; split <;> norm_num
  · unfold inMark; rw [ite_eq_left ht]
  · unfold inMark
    refine ite_eq_right fun hm => ?_
    rcases ht with ht | ht
    · linarith only [ht, hm.1, hh]
    · linarith only [ht, hm.2, hh]
  · unfold inMark
    exact Measurable.ite measurableSet_Icc measurable_const measurable_const

end ChaosF.Proofs
