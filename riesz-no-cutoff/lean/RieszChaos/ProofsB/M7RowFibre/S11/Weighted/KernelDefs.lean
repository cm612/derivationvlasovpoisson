module

public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs
public import RieszChaos.ProofsB.S11Scale
public import RieszChaos.ProofsB.S7.S7Main


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators InnerProductSpace


namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7



noncomputable def m7rf_fiberRelGood (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ := by
  classical
  exact if fiberGoodRow α T f χ row flow n s N i j Z z then
    fiberRel α χ row flow n s N i j u Z z
  else 0

lemma m7rf_fiberRelGood_eq_of_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : fiberGoodRow α T f χ row flow n s N i j Z z) :
    m7rf_fiberRelGood α χ row flow n s N i j u Z z =
      fiberRel α χ row flow n s N i j u Z z := by
  classical
  simp [m7rf_fiberRelGood, hz]

lemma m7rf_fiberRelGood_eq_zero_of_not_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : ¬ fiberGoodRow α T f χ row flow n s N i j Z z) :
    m7rf_fiberRelGood α χ row flow n s N i j u Z z = 0 := by
  classical
  simp [m7rf_fiberRelGood, hz]

lemma m7rf_fiberRelGood_nonneg (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) :
    0 ≤ m7rf_fiberRelGood α χ row flow n s N i j u Z z := by
  classical
  unfold m7rf_fiberRelGood
  split_ifs
  · exact fiberRel_nonneg α χ row flow n s N i j u Z z
  · exact le_rfl

lemma m7rf_continuousOn_fiberRel (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) :
    ContinuousOn (fiberRel α χ row flow n s N i j u Z)
      {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} := by
  unfold fiberRel
  exact ((hS5.continuous_X.mono hS5.good_subset_S).sub
    continuous_const.continuousOn).norm

lemma m7rf_measurable_fiberRelGood (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) :
    Measurable (m7rf_fiberRelGood α χ row flow n s N i j u Z) := by
  classical
  have hpiece : m7rf_fiberRelGood α χ row flow n s N i j u Z =
      ({z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z}).piecewise
        (fiberRel α χ row flow n s N i j u Z) (fun _ => (0 : ℝ)) := by
    funext z
    by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z <;>
      simp [m7rf_fiberRelGood, hz]
  rw [hpiece]
  exact (m7rf_continuousOn_fiberRel α χ row flow n s N i j u Z hS5).measurable_piecewise
    continuous_const.continuousOn hS5.measurable_good


noncomputable def m7rf_fiberK (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  if m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ 2 * signRstar row N then
    (signA row N + m7rf_fiberRelGood α χ row flow n s N i j u Z z) ^ (-l + (row.d : ℝ))
  else 0


noncomputable def m7rf_fiberKSum (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  u * m7rf_fiberK 3 α χ row flow n s N i j u Z z +
    m7rf_fiberK 2 α χ row flow n s N i j u Z z

lemma m7rf_fiberK_nonneg (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) (hN : 1 ≤ N) :
    0 ≤ m7rf_fiberK l α χ row flow n s N i j u Z z := by
  unfold m7rf_fiberK
  split_ifs
  · refine Real.rpow_nonneg ?_ _
    linarith [m7rf_fiberRelGood_nonneg α χ row flow n s N i j u Z z, signA_pos row hN]
  · exact le_rfl

lemma m7rf_fiberK_le_const (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) (hN : 1 ≤ N)
    (hl : (row.d : ℝ) < l) :
    m7rf_fiberK l α χ row flow n s N i j u Z z ≤
      (signA row N) ^ (-l + (row.d : ℝ)) := by
  unfold m7rf_fiberK
  split_ifs with h
  · have hapos : 0 < signA row N := signA_pos row hN
    have hrel : 0 ≤ m7rf_fiberRelGood α χ row flow n s N i j u Z z :=
      m7rf_fiberRelGood_nonneg α χ row flow n s N i j u Z z
    have hbase : signA row N ≤ signA row N + m7rf_fiberRelGood α χ row flow n s N i j u Z z := by
      linarith
    have hexp : -l + (row.d : ℝ) ≤ 0 := by linarith
    exact Real.rpow_le_rpow_of_nonpos hapos hbase hexp
  · have hapos : 0 < signA row N := signA_pos row hN
    exact (Real.rpow_pos_of_pos hapos _).le


lemma m7rf_measurable_fiberK (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) (hN : 1 ≤ N) :
    Measurable (m7rf_fiberK l α χ row flow n s N i j u Z) := by
  classical
  have hY : Measurable (m7rf_fiberRelGood α χ row flow n s N i j u Z) :=
    m7rf_measurable_fiberRelGood α χ row flow n s N i j u Z hS5
  have hset : MeasurableSet
      {z : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ 2 * signRstar row N} :=
    measurableSet_le hY measurable_const
  have hpow_meas : Measurable (fun z : Phase =>
      (signA row N + m7rf_fiberRelGood α χ row flow n s N i j u Z z) ^ (-l + (row.d : ℝ))) := by
    have hbase : Measurable (fun z : Phase =>
        signA row N + m7rf_fiberRelGood α χ row flow n s N i j u Z z) :=
      measurable_const.add hY
    have hEq : (fun z : Phase =>
        (signA row N + m7rf_fiberRelGood α χ row flow n s N i j u Z z) ^ (-l + (row.d : ℝ))) =
        fun z : Phase => Real.exp (Real.log (signA row N + m7rf_fiberRelGood α χ row flow n s N i j u Z z) *
          (-l + (row.d : ℝ))) := by
      funext z
      rw [Real.rpow_def_of_pos]
      have hpos : (0 : ℝ) < signA row N := signA_pos row hN
      linarith [m7rf_fiberRelGood_nonneg α χ row flow n s N i j u Z z]
    rw [hEq]
    exact Real.continuous_exp.measurable.comp
      ((Real.measurable_log.comp hbase).mul measurable_const)
  unfold m7rf_fiberK
  exact Measurable.ite hset hpow_meas measurable_const

end RieszChaos.ProofsB.S11
