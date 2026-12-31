module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import RieszChaos.Proofs.BeApplyCent
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Bounds01
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.KernelDefs
public import RieszChaos.ProofsB.M7RowFibre.S7.S7Core
public import RieszChaos.ProofsB.S11.Weighted.Bounds01
public import RieszChaos.ProofsB.S11.Weighted.Bounds02
public import RieszChaos.ProofsB.S11.Weighted.Sums


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace


namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7
lemma m7rf_lintegral_fiberGoodSingle_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    {l : ℝ} (hl : (row.d : ℝ) < l) :
    (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)
        ∂(oneParticleMeasure (f s))) ≤
      ENNReal.ofReal
        (8 * (20 * Cdec * dirichletI2) *
          (∑' m : ℕ, (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(l - (row.d : ℝ))) *
            ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3)) := by
  classical
  set μ : Measure Phase := oneParticleMeasure (f s) with hμ
  set G : Set Phase := {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} with hGdef
  set Y : Phase → ℝ := m7rf_fiberRelGood α χ row flow n s N i j u Z with hYdef
  set a : ℝ := signA row N with hadef
  set R : ℝ := signRstar row N with hRdef
  set L : ℝ := 2 * R with hLdef
  set β : ℝ := l - (row.d : ℝ) with hβdef
  have ha : 0 < a := by rw [hadef]; exact signA_pos row hN
  have hRpos : 0 < R := by rw [hRdef]; exact signRstar_pos row hN
  have hL : 0 < L := by rw [hLdef]; linarith
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hGmeas : MeasurableSet G := hS5.measurable_good
  have hYmeas : Measurable Y := by
    rw [hYdef]; exact m7rf_measurable_fiberRelGood α χ row flow n s N i j u Z hS5
  have hYnn : ∀ z, 0 ≤ Y z := by
    intro z; rw [hYdef]; exact m7rf_fiberRelGood_nonneg α χ row flow n s N i j u Z z
  have hzero : μ (G ∩ {z : Phase | Y z ≤ 0}) = 0 := by
    have h0 := m7rf_measure_fiberGood_fiberRelGood_le (hf := hf) (row := row) (flow := flow)
      (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j) hN hs u Z hS5
      hCdec0 hCdec (r := 0) le_rfl
    have hEq : ({z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} ∩
        {z : Phase | m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ 0}) =
        G ∩ {z : Phase | Y z ≤ 0} := by rw [hGdef, hYdef]
    rw [hEq] at h0
    have hzero_rhs : ENNReal.ofReal ((20 * Cdec * dirichletI2) * (0 : ℝ) ^ 3) = 0 := by simp
    rw [hzero_rhs] at h0
    exact le_antisymm h0 bot_le
  -- rewrite the lintegral in the form of the generic lemma
  have hrint : (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) ∂μ)
      = ∫⁻ z : Phase, ENNReal.ofReal ((a + Y z) ^ (-β)) *
          (G ∩ {z : Phase | Y z ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
    rw [show (fun z : Phase => ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)) =
        fun z : Phase => ENNReal.ofReal ((a + Y z) ^ (-β)) *
          (G ∩ {z : Phase | Y z ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z from
      m7rf_ofReal_fiberGoodSingle_eq]
  rw [hrint]
  have hlin := lintegral_ofReal_rpow_indicator_le_tsum (μ := μ) (G := G) hGmeas hYmeas hYnn
    (a := a) (L := L) (β := β) ha hL hβ hzero
  refine hlin.trans ?_
  -- bound each S7 measure
  have hterm_le : ∀ k : ℕ,
      ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
        μ (G ∩ {z : Phase | Y z ≤ L * (1 / 2 : ℝ) ^ k}) ≤
      ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
        ((20 * Cdec * dirichletI2) * (L * (1 / 2 : ℝ) ^ k) ^ 3)) := by
    intro k
    have hr : 0 ≤ L * (1 / 2 : ℝ) ^ k := by positivity
    have hmeas := m7rf_measure_fiberGood_fiberRelGood_le (hf := hf) (row := row) (flow := flow)
      (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j) hN hs u Z hS5
      hCdec0 hCdec hr
    have hmeas' : μ (G ∩ {z : Phase | Y z ≤ L * (1 / 2 : ℝ) ^ k}) ≤
        ENNReal.ofReal ((20 * Cdec * dirichletI2) * (L * (1 / 2 : ℝ) ^ k) ^ 3) := by
      rw [hGdef, hYdef]
      exact hmeas
    have hc_nonneg : 0 ≤ (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) :=
      Real.rpow_nonneg (by positivity) _
    calc ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
          μ (G ∩ {z : Phase | Y z ≤ L * (1 / 2 : ℝ) ^ k})
        ≤ ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
            ENNReal.ofReal ((20 * Cdec * dirichletI2) * (L * (1 / 2 : ℝ) ^ k) ^ 3) :=
          mul_le_mul' le_rfl hmeas'
      _ = ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
            ((20 * Cdec * dirichletI2) * (L * (1 / 2 : ℝ) ^ k) ^ 3)) := by
          rw [ENNReal.ofReal_mul hc_nonneg]
  refine (ENNReal.tsum_le_tsum hterm_le).trans ?_
  -- identify the real sum and compare with the shifted dyadic sum
  set K3 : ℝ := 20 * Cdec * dirichletI2 with hK3
  have hK3nonneg : 0 ≤ K3 := by
    rw [hK3]; exact mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg
  set F : ℕ → ℝ := fun n => (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ 3 with hF
  have hFsumm : Summable F := by
    rw [hF, hβdef]
    exact summable_dyadic_rpow_mul_cube ha hL.le hβ
  have hFs : Summable (fun k : ℕ => F (k + 1)) := (summable_nat_add_iff 1).2 hFsumm
  have hg_eq : ∀ k : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) * (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3) =
        8 * K3 * F (k + 1) := by
    intro k
    have hLk : L * (1 / 2 : ℝ) ^ k = 2 * (L * (1 / 2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ]; ring
    rw [hLk, hF]
    ring
  have hg_nonneg : ∀ k : ℕ, 0 ≤ (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
      (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3) := by
    intro k
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (mul_nonneg hK3nonneg (by positivity))
  have hg_summ : Summable (fun k : ℕ =>
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) * (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) := by
    have h := (hFs.mul_left (8 * K3)).congr (fun k => (hg_eq k).symm)
    simpa using h
  have htsum_eq : (∑' k : ℕ, ENNReal.ofReal
        ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
          (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3))) =
      ENNReal.ofReal (∑' k : ℕ,
        (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) *
          (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) :=
    (ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summ).symm
  rw [htsum_eq]
  apply ENNReal.ofReal_le_ofReal
  have hsum_g : (∑' k : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) * (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3)) =
      8 * K3 * ∑' k : ℕ, F (k + 1) := by
    calc (∑' k : ℕ,
          (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) * (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3))
        = ∑' k : ℕ, 8 * K3 * F (k + 1) := by
            apply tsum_congr; intro k; exact hg_eq k
      _ = 8 * K3 * ∑' k : ℕ, F (k + 1) := tsum_mul_left
  have hshift_le : (∑' k : ℕ, F (k + 1)) ≤ ∑' n : ℕ, F n := by
    have hsplit := hFsumm.sum_add_tsum_nat_add 1
    have hF0 : 0 ≤ F 0 := by
      rw [hF]; have hLnonneg : 0 ≤ L := hL.le
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    simp only [Finset.range_one, Finset.sum_singleton] at hsplit
    linarith
  calc (∑' k : ℕ,
        (a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β) * (K3 * (L * (1 / 2 : ℝ) ^ k) ^ 3))
      = 8 * K3 * ∑' k : ℕ, F (k + 1) := hsum_g
    _ ≤ 8 * K3 * ∑' n : ℕ, F n := by
        exact mul_le_mul_of_nonneg_left hshift_le (by positivity)
    _ = 8 * (20 * Cdec * dirichletI2) *
        (∑' m : ℕ, (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(l - (row.d : ℝ))) *
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) := by
        rw [hK3, hF, hadef, hLdef, hβdef]



lemma m7rf_fiberGoodSingle_nonneg (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) (hN : 1 ≤ N) :
    0 ≤ m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z := by
  by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z
  · rw [m7rf_fiberGoodSingle_eq_of_mem hz]
    exact m7rf_fiberK_nonneg l α χ row flow n s N i j u Z z hN
  · rw [m7rf_fiberGoodSingle_eq_zero_of_not_mem hz]

lemma m7rf_fiberGoodSingle_le_const (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) (hN : 1 ≤ N)
    (hl : (row.d : ℝ) < l) :
    m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z ≤
      (signA row N) ^ (-l + (row.d : ℝ)) := by
  by_cases hz : fiberGoodRow α T f χ row flow n s N i j Z z
  · rw [m7rf_fiberGoodSingle_eq_of_mem hz]
    exact m7rf_fiberK_le_const l α χ row flow n s N i j u Z z hN hl
  · rw [m7rf_fiberGoodSingle_eq_zero_of_not_mem hz]
    exact (Real.rpow_pos_of_pos (signA_pos row hN) _).le

lemma m7rf_integrable_fiberGoodSingle (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (hf : StrongProfile α T f)
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    (hl : (row.d : ℝ) < l) :
    Integrable (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z) (oneParticleMeasure (f s)) := by
  haveI : IsFiniteMeasure (oneParticleMeasure (f s)) :=
    isFiniteMeasure_oneParticleMeasure_of_strong hf hs
  have hmeas : AEStronglyMeasurable (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z)
      (oneParticleMeasure (f s)) :=
    (m7rf_measurable_fiberGoodSingle l α χ row flow n s N i j u Z hS5 hN).aestronglyMeasurable
  refine Integrable.of_bound hmeas ((signA row N) ^ (-l + (row.d : ℝ))) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (m7rf_fiberGoodSingle_nonneg l α χ row flow n s N i j u Z z hN)]
  exact m7rf_fiberGoodSingle_le_const l α χ row flow n s N i j u Z z hN hl

lemma m7rf_integrable_fiberGoodK (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (hf : StrongProfile α T f)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z) :
    Integrable (m7rf_fiberGoodK α χ row flow n s N i j u Z) (oneParticleMeasure (f s)) := by
  have hd := predictionRow_d_lt_one hrow
  have h3 : Integrable (m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z)
      (oneParticleMeasure (f s)) :=
    m7rf_integrable_fiberGoodSingle 3 α χ row flow n s N i j u Z hf hN hs hS5 (by linarith)
  have h2 : Integrable (m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z)
      (oneParticleMeasure (f s)) :=
    m7rf_integrable_fiberGoodSingle 2 α χ row flow n s N i j u Z hf hN hs hS5 (by linarith)
  have hEq : m7rf_fiberGoodK α χ row flow n s N i j u Z =
      fun z : Phase => u * m7rf_fiberGoodSingle 3 α χ row flow n s N i j u Z z +
        m7rf_fiberGoodSingle 2 α χ row flow n s N i j u Z z := by
    funext z; exact m7rf_fiberGoodK_eq_combination
  rw [hEq]
  exact (h3.const_mul u).add h2



lemma m7rf_integral_fiberGoodSingle_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    {l : ℝ} (hl : (row.d : ℝ) < l) :
    (∫ z : Phase, m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
        ∂(oneParticleMeasure (f s))) ≤
      8 * (20 * Cdec * dirichletI2) *
        (∑' m : ℕ, (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(l - (row.d : ℝ))) *
          ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) := by
  have hint := m7rf_integrable_fiberGoodSingle l α χ row flow n s N i j u Z hf hN hs hS5 hl
  have hnn : 0 ≤ᵐ[oneParticleMeasure (f s)]
      m7rf_fiberGoodSingle l α χ row flow n s N i j u Z :=
    Filter.Eventually.of_forall fun z => m7rf_fiberGoodSingle_nonneg l α χ row flow n s N i j u Z z hN
  have hof : ENNReal.ofReal (∫ z : Phase, m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z
        ∂(oneParticleMeasure (f s))) =
      ∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z)
        ∂(oneParticleMeasure (f s)) :=
    ofReal_integral_eq_lintegral_ofReal hint hnn
  have hli := m7rf_lintegral_fiberGoodSingle_le (hf := hf) (row := row) (flow := flow)
    (χ := χ) (n := n) (s := s) (N := N) (i := i) (j := j)
    hN hs (u := u) (Z := Z) hS5 hCdec0 hCdec hl
  have hsum_nn : 0 ≤ ∑' m : ℕ,
      (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(l - (row.d : ℝ))) *
        ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3 := by
    apply tsum_nonneg
    intro m
    have hqpos : 0 ≤ (2 * signRstar row N) * (1 / 2 : ℝ) ^ m := by
      have hR := signRstar_nonneg row hN
      positivity
    exact mul_nonneg
      (Real.rpow_nonneg (by linarith [signA_pos row hN]) _)
      (pow_nonneg hqpos 3)
  have hBnn : 0 ≤ 8 * (20 * Cdec * dirichletI2) *
      (∑' m : ℕ, (signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ (-(l - (row.d : ℝ))) *
        ((2 * signRstar row N) * (1 / 2 : ℝ) ^ m) ^ 3) := by
    exact mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) hCdec0) dirichletI2_nonneg)) hsum_nn
  apply (ENNReal.ofReal_le_ofReal_iff hBnn).mp
  rw [hof]
  exact hli


end RieszChaos.ProofsB.S11
