module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import RieszChaos.Proofs.BeApplyCent
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.KernelDefs
public import RieszChaos.ProofsB.M7RowFibre.S7.S7Bounds
public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core
public import RieszChaos.ProofsB.S11.Weighted.Bounds01
public import RieszChaos.ProofsB.S11.Weighted.Sums


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace


namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7




noncomputable def m7rf_fiberGoodSingle (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'}).indicator
    (m7rf_fiberK l α χ row flow n s N i j u Z) z


noncomputable def m7rf_fiberGoodK (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'}).indicator
    (m7rf_fiberKSum α χ row flow n s N i j u Z) z

lemma m7rf_fiberGoodSingle_eq_of_mem {l : ℝ} {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : fiberGoodRow α T f χ row flow n s N i j Z z) :
    m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z =
      m7rf_fiberK l α χ row flow n s N i j u Z z :=
  Set.indicator_of_mem hz _

lemma m7rf_fiberGoodSingle_eq_zero_of_not_mem {l : ℝ} {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : ¬ fiberGoodRow α T f χ row flow n s N i j Z z) :
    m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z = 0 :=
  Set.indicator_of_notMem hz _

lemma m7rf_fiberGoodK_eq_of_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : fiberGoodRow α T f χ row flow n s N i j Z z) :
    m7rf_fiberGoodK α χ row flow n s N i j u Z z =
      m7rf_fiberKSum α χ row flow n s N i j u Z z :=
  Set.indicator_of_mem hz _

lemma m7rf_fiberGoodK_eq_zero_of_not_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : ¬ fiberGoodRow α T f χ row flow n s N i j Z z) :
    m7rf_fiberGoodK α χ row flow n s N i j u Z z = 0 :=
  Set.indicator_of_notMem hz _

lemma m7rf_fiberGoodK_eq_combination {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase} :
    m7rf_fiberGoodK α χ row flow n s N i j u Z z =
      u * m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z +
        m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z := by
  classical
  by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z
  · have hK := m7rf_fiberGoodK_eq_of_mem (u := u) (Z := Z) hz
    have h3 := m7rf_fiberGoodSingle_eq_of_mem (l := (3 : ℝ)) (u := u) (Z := Z) hz
    have h2 := m7rf_fiberGoodSingle_eq_of_mem (l := (2 : ℝ)) (u := u) (Z := Z) hz
    rw [hK, h3, h2]
    rfl
  · have hK := m7rf_fiberGoodK_eq_zero_of_not_mem (u := u) (Z := Z) hz
    have h3 := m7rf_fiberGoodSingle_eq_zero_of_not_mem (l := (3 : ℝ)) (u := u) (Z := Z) hz
    have h2 := m7rf_fiberGoodSingle_eq_zero_of_not_mem (l := (2 : ℝ)) (u := u) (Z := Z) hz
    rw [hK, h3, h2]
    ring

lemma m7rf_fiberKSum_nonneg {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase} (hN : 1 ≤ N) (hu : 0 ≤ u) :
    0 ≤ m7rf_fiberKSum α χ row flow n s N i j u Z z := by
  unfold m7rf_fiberKSum
  exact add_nonneg (mul_nonneg hu (m7rf_fiberK_nonneg 3 α χ row flow n s N i j u Z z hN))
    (m7rf_fiberK_nonneg 2 α χ row flow n s N i j u Z z hN)

lemma m7rf_fiberGoodK_nonneg {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase} (hN : 1 ≤ N) (hu : 0 ≤ u) :
    0 ≤ m7rf_fiberGoodK α χ row flow n s N i j u Z z := by
  unfold m7rf_fiberGoodK
  exact Set.indicator_nonneg (fun _ _ => m7rf_fiberKSum_nonneg hN hu) z

lemma m7rf_measurable_fiberGoodSingle (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) (hN : 1 ≤ N) :
    Measurable (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z) := by
  unfold m7rf_fiberGoodSingle
  exact (m7rf_measurable_fiberK l α χ row flow n s N i j u Z hS5 hN).indicator hS5.measurable_good

lemma m7rf_measurable_fiberGoodK (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) (hN : 1 ≤ N) :
    Measurable (m7rf_fiberGoodK α χ row flow n s N i j u Z) := by
  have h3 : Measurable (m7rf_fiberKSum α χ row flow n s N i j u Z) := by
    unfold m7rf_fiberKSum
    exact ((m7rf_measurable_fiberK 3 α χ row flow n s N i j u Z hS5 hN).const_mul u).add
      (m7rf_measurable_fiberK 2 α χ row flow n s N i j u Z hS5 hN)
  unfold m7rf_fiberGoodK
  exact h3.indicator hS5.measurable_good



lemma m7rf_fiberGood_inter_fiberRelGood_le {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {r : ℝ} :
    ({z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} ∩
        {z : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ r}) =
      {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
        fiberRel α χ row flow n s N i j u Z z ≤ r} := by
  ext z
  classical
  by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z
  · simp [hz, m7rf_fiberRelGood_eq_of_mem hz]
  · simp [hz]

lemma m7rf_measure_fiberGood_fiberRelGood_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) (u : ℝ) (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    oneParticleMeasure (f s)
      ({z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} ∩
        {z : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ r}) ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
  rw [m7rf_fiberGood_inter_fiberRelGood_le]
  exact m7rf_oneParticleMeasure_fiber_r3_le hf hN hs u Z hS5 hr hCdec0 hCdec



lemma m7rf_ofReal_fiberGoodSingle_eq {l : ℝ} {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} :
    (fun z : Phase => ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)) =
      fun z : Phase => ENNReal.ofReal
          ((signA row N + m7rf_fiberRelGood α χ row flow n s N i j u Z z) ^ (-(l - (row.d : ℝ)))) *
        ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z' ≤
            2 * signRstar row N}).indicator (fun _ => (1 : ℝ≥0∞)) z := by
  classical
  funext z
  by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z
  · rw [m7rf_fiberGoodSingle_eq_of_mem hz]
    have hY := m7rf_fiberRelGood_eq_of_mem (α := α) (row := row) (flow := flow) (u := u)
      (Z := Z) (n := n) (s := s) (N := N) (i := i) (j := j) hz
    rw [hY]
    unfold m7rf_fiberK
    by_cases hle : m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ 2 * signRstar row N
    · have hmem : z ∈ ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z' ≤ 2 * signRstar row N}) :=
        ⟨hz, hle⟩
      rw [if_pos hle, Set.indicator_of_mem hmem, mul_one]
      apply congrArg ENNReal.ofReal
      rw [hY]
      congr 1
      ring
    · have hnot : z ∉ ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z' ≤ 2 * signRstar row N}) :=
        fun h => hle h.2
      rw [if_neg hle, ENNReal.ofReal_zero, Set.indicator_of_notMem hnot, mul_zero]
  · have hnot : z ∉ ({z' : Phase | fiberGoodRow α T f χ row flow n s N i j Z z'} ∩
        {z' : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z' ≤ 2 * signRstar row N}) :=
      fun h => hz h.1
    rw [m7rf_fiberGoodSingle_eq_zero_of_not_mem hz, ENNReal.ofReal_zero,
      Set.indicator_of_notMem hnot, mul_zero]


end RieszChaos.ProofsB.S11
