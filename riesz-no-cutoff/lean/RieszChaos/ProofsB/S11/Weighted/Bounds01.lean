module

public import RieszChaos.ProofsB.S11.Weighted.Sums
public import RieszChaos.Proofs.BeApplyCent
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# S11 expectation estimates for the truncated relative kernels

This module proves the two expectation estimates for the truncated relative
kernels `k_l = (a + |Y^*|)^{-l+d} 1_{|Y^*| <= 2 R_*}`, `l = 2, 3`, on the
good event `G` of TeX 1676--1685:

* `fiber_expect_bound`: `E_j 1_G (u k_3 + k_2) ≲_* (u + R_*) R_*^d`;
* `fiber_weighted_expect_bound`:
  `E_j 1_G (u k_3 + k_2) |K(x_j - ζ)| ≲_* R_*^d (a + u)^{-1+d}`,

together with integrability of the integrands.  The unweighted estimate uses
the one-particle `r^3` bound of S7; the force-weighted estimate combines the
two-parameter `eq:twopred` bound of S7 with the dyadic shell decomposition of
`|K(x_j - ζ)|`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## Good-event restrictions of the fibre kernels -/

/-- `G.indicator (k_l)` on the fibre of particle `j`. -/
noncomputable def fiberGoodSingle (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'}).indicator
    (fiberK l α χ row flow n s N i j u Z) z

/-- `G.indicator (u k_3 + k_2)` on the fibre of particle `j`. -/
noncomputable def fiberGoodK (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N) (z : Phase) : ℝ :=
  ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'}).indicator
    (fiberKSum α χ row flow n s N i j u Z) z

lemma fiberGoodSingle_eq_of_mem {l : ℝ} {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z) :
    fiberGoodSingle l α χ row flow n s N i j u Z z =
      fiberK l α χ row flow n s N i j u Z z :=
  Set.indicator_of_mem hz _

lemma fiberGoodSingle_eq_zero_of_not_mem {l : ℝ} {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    {N : ℕ} {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : ¬ fiberGood α T f χ row flow n s N i j Z z) :
    fiberGoodSingle l α χ row flow n s N i j u Z z = 0 :=
  Set.indicator_of_notMem hz _

lemma fiberGoodK_eq_of_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : fiberGood α T f χ row flow n s N i j Z z) :
    fiberGoodK α χ row flow n s N i j u Z z =
      fiberKSum α χ row flow n s N i j u Z z :=
  Set.indicator_of_mem hz _

lemma fiberGoodK_eq_zero_of_not_mem {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase}
    (hz : ¬ fiberGood α T f χ row flow n s N i j Z z) :
    fiberGoodK α χ row flow n s N i j u Z z = 0 :=
  Set.indicator_of_notMem hz _

lemma fiberGoodK_eq_combination {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase} :
    fiberGoodK α χ row flow n s N i j u Z z =
      u * fiberGoodSingle 3 α χ row flow n s N i j u Z z +
        fiberGoodSingle 2 α χ row flow n s N i j u Z z := by
  classical
  by_cases hz : fiberGood α T f χ row flow n s N i j Z z
  · have hK := fiberGoodK_eq_of_mem (u := u) (Z := Z) hz
    have h3 := fiberGoodSingle_eq_of_mem (l := (3 : ℝ)) (u := u) (Z := Z) hz
    have h2 := fiberGoodSingle_eq_of_mem (l := (2 : ℝ)) (u := u) (Z := Z) hz
    rw [hK, h3, h2]
    rfl
  · have hK := fiberGoodK_eq_zero_of_not_mem (u := u) (Z := Z) hz
    have h3 := fiberGoodSingle_eq_zero_of_not_mem (l := (3 : ℝ)) (u := u) (Z := Z) hz
    have h2 := fiberGoodSingle_eq_zero_of_not_mem (l := (2 : ℝ)) (u := u) (Z := Z) hz
    rw [hK, h3, h2]
    ring

lemma fiberKSum_nonneg {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase} (hN : 1 ≤ N) (hu : 0 ≤ u) :
    0 ≤ fiberKSum α χ row flow n s N i j u Z z := by
  unfold fiberKSum
  exact add_nonneg (mul_nonneg hu (fiberK_nonneg 3 α χ row flow n s N i j u Z z hN))
    (fiberK_nonneg 2 α χ row flow n s N i j u Z z hN)

lemma fiberGoodK_nonneg {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {z : Phase} (hN : 1 ≤ N) (hu : 0 ≤ u) :
    0 ≤ fiberGoodK α χ row flow n s N i j u Z z := by
  unfold fiberGoodK
  exact Set.indicator_nonneg (fun _ _ => fiberKSum_nonneg hN hu) z

lemma measurable_fiberGoodSingle (l : ℝ) (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z) (hN : 1 ≤ N) :
    Measurable (fiberGoodSingle l α χ row flow n s N i j u Z) := by
  unfold fiberGoodSingle
  exact (measurable_fiberK l α χ row flow n s N i j u Z hS5 hN).indicator hS5.measurable_good

lemma measurable_fiberGoodK (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ) (N : ℕ)
    (i j : Fin N) (u : ℝ) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z) (hN : 1 ≤ N) :
    Measurable (fiberGoodK α χ row flow n s N i j u Z) := by
  have h3 : Measurable (fiberKSum α χ row flow n s N i j u Z) := by
    unfold fiberKSum
    exact ((measurable_fiberK 3 α χ row flow n s N i j u Z hS5 hN).const_mul u).add
      (measurable_fiberK 2 α χ row flow n s N i j u Z hS5 hN)
  unfold fiberGoodK
  exact h3.indicator hS5.measurable_good

/-! ## Finite measure and distribution bounds on the fibre -/

lemma isFiniteMeasure_oneParticleMeasure_of_strong {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    IsFiniteMeasure (oneParticleMeasure (f s)) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hint : Integrable (f s) (volume : Measure Phase) :=
    hf.toBaseProfile.classical.integrable s hsprof
  have hnn : 0 ≤ᵐ[(volume : Measure Phase)] f s :=
    Filter.Eventually.of_forall fun z => (hf.toBaseProfile.positive s hsprof z).le
  rw [isFiniteMeasure_iff]
  rw [oneParticleMeasure_apply MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.ofReal_lt_top

lemma fiberGood_inter_fiberRelGood_le {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} {r : ℝ} :
    ({z : Phase | fiberGood α T f χ row flow n s N i j Z z} ∩
        {z : Phase | fiberRelGood α χ row flow n s N i j u Z z ≤ r}) =
      {z : Phase | fiberGood α T f χ row flow n s N i j Z z ∧
        fiberRel α χ row flow n s N i j u Z z ≤ r} := by
  ext z
  classical
  by_cases hz : fiberGood α T f χ row flow n s N i j Z z
  · simp [hz, fiberRelGood_eq_of_mem hz]
  · simp [hz]

lemma measure_fiberGood_fiberRelGood_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) (u : ℝ) (Z : Config N)
    (hS5 : S5FiberInput α T f χ row flow n s N i j u Z)
    {Cdec : ℝ} (hCdec0 : 0 ≤ Cdec)
    (hCdec : ∀ z : Phase, f s z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ))
    {r : ℝ} (hr : 0 ≤ r) :
    oneParticleMeasure (f s)
      ({z : Phase | fiberGood α T f χ row flow n s N i j Z z} ∩
        {z : Phase | fiberRelGood α χ row flow n s N i j u Z z ≤ r}) ≤
      ENNReal.ofReal ((20 * Cdec * dirichletI2) * r ^ 3) := by
  rw [fiberGood_inter_fiberRelGood_le]
  exact oneParticleMeasure_fiber_r3_le hf hN hs u Z hS5 hr hCdec0 hCdec

/-! ## Dyadic integration of an `(a+Y)^{-β}` factor -/

lemma ofReal_rpow_le_tsum_indicator {a L β y : ℝ} (ha : 0 < a) (hL : 0 < L) (hβ : 0 < β)
    (hy0 : 0 < y) (hyL : y ≤ L) :
    ENNReal.ofReal ((a + y) ^ (-β)) ≤
      ∑' k : ℕ, ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
        Set.indicator {u : ℝ | u ≤ L * (1 / 2 : ℝ) ^ k} (fun _ => (1 : ℝ≥0∞)) y := by
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < (1 : ℝ) := by rw [hq]; norm_num
  have hex : ∃ k : ℕ, L * q ^ (k + 1) < y := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hy0 hL) hq1
    refine ⟨n, ?_⟩
    have hqle : q ^ (n + 1) ≤ q ^ n :=
      pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ n)
    have hlt : L * q ^ n < y := by
      have h := mul_lt_mul_of_pos_left hn hL
      rwa [mul_div_cancel₀ _ hL.ne'] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hqle hL.le) hlt
  set k : ℕ := Nat.find hex with hkdef
  have hkspec : L * q ^ (k + 1) < y := Nat.find_spec hex
  have hkmin : ∀ m < k, ¬ L * q ^ (m + 1) < y := fun m hm => Nat.find_min hex hm
  have hyk : y ≤ L * q ^ k := by
    by_cases hk0 : k = 0
    · rw [hk0]; simpa [q] using hyL
    · have hkge : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have h := not_lt.mp (hkmin (k - 1) (by omega))
      have hk1 : k - 1 + 1 = k := by omega
      simpa [hk1] using h
  have hposbase : 0 < a + L * q ^ (k + 1) := by
    have : 0 ≤ L * q ^ (k + 1) := mul_nonneg hL.le (pow_nonneg hq0 (k + 1))
    linarith
  have hbase : a + L * q ^ (k + 1) ≤ a + y := by linarith
  have hrpow : (a + y) ^ (-β) ≤ (a + L * q ^ (k + 1)) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hposbase hbase (by linarith)
  have hmem : y ∈ {u : ℝ | u ≤ L * q ^ k} := by simpa using hyk
  have hind : Set.indicator {u : ℝ | u ≤ L * q ^ k} (fun _ => (1 : ℝ≥0∞)) y = 1 :=
    Set.indicator_of_mem hmem _
  have hterm : ENNReal.ofReal ((a + L * q ^ (k + 1)) ^ (-β)) *
      Set.indicator {u : ℝ | u ≤ L * q ^ k} (fun _ => (1 : ℝ≥0∞)) y =
      ENNReal.ofReal ((a + L * q ^ (k + 1)) ^ (-β)) := by rw [hind, mul_one]
  calc ENNReal.ofReal ((a + y) ^ (-β))
      ≤ ENNReal.ofReal ((a + L * q ^ (k + 1)) ^ (-β)) := ENNReal.ofReal_le_ofReal hrpow
    _ = ENNReal.ofReal ((a + L * q ^ (k + 1)) ^ (-β)) *
          Set.indicator {u : ℝ | u ≤ L * q ^ k} (fun _ => (1 : ℝ≥0∞)) y := by rw [hterm]
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-β)) *
          Set.indicator {u : ℝ | u ≤ L * (1 / 2 : ℝ) ^ j} (fun _ => (1 : ℝ≥0∞)) y := by
        exact le_tsum (fun j : ℕ => ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-β)) *
          Set.indicator {u : ℝ | u ≤ L * (1 / 2 : ℝ) ^ j} (fun _ => (1 : ℝ≥0∞)) y) k

lemma lintegral_ofReal_rpow_indicator_le_tsum
    {μ : Measure Phase} {G : Set Phase} (hG : MeasurableSet G)
    {Y : Phase → ℝ} (hY : Measurable Y) (hYnn : ∀ z, 0 ≤ Y z)
    {a L β : ℝ} (ha : 0 < a) (hL : 0 < L) (hβ : 0 < β)
    (hzero : μ (G ∩ {z : Phase | Y z ≤ 0}) = 0) :
    (∫⁻ z : Phase, ENNReal.ofReal ((a + Y z) ^ (-β)) *
        (G ∩ {z : Phase | Y z ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ) ≤
      ∑' k : ℕ, ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
        μ (G ∩ {z : Phase | Y z ≤ L * (1 / 2 : ℝ) ^ k}) := by
  classical
  let S : ℕ → Set Phase := fun k => G ∩ {z : Phase | Y z ≤ L * (1 / 2 : ℝ) ^ k}
  have hSmeas : ∀ k, MeasurableSet (S k) := fun k =>
    hG.inter (measurableSet_le hY measurable_const)
  have hae : ∀ᵐ z ∂μ,
      ENNReal.ofReal ((a + Y z) ^ (-β)) *
        (G ∩ {z : Phase | Y z ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z ≤
      ∑' k : ℕ, ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
        (S k).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    have hzero_ae : ∀ᵐ z ∂μ, z ∉ G ∩ {z : Phase | Y z ≤ 0} :=
      measure_eq_zero_iff_ae_notMem.mp hzero
    filter_upwards [hzero_ae] with z hz
    by_cases hGz : z ∈ G
    · have hYpos : 0 < Y z := by
        by_contra h
        have hle0 : Y z ≤ 0 := le_of_not_gt h
        exact hz ⟨hGz, hle0⟩
      by_cases hYL : Y z ≤ L
      · have hmemG : z ∈ G ∩ {z : Phase | Y z ≤ L} := ⟨hGz, hYL⟩
        rw [Set.indicator_of_mem hmemG, mul_one]
        have h := ofReal_rpow_le_tsum_indicator ha hL hβ hYpos hYL
        refine h.trans (le_of_eq ?_)
        apply tsum_congr
        intro k
        have hS_eq : (S k).indicator (fun _ : Phase => (1 : ℝ≥0∞)) z =
            Set.indicator {u : ℝ | u ≤ L * (1 / 2 : ℝ) ^ k}
              (fun _ => (1 : ℝ≥0∞)) (Y z) := by
          by_cases hzS : z ∈ S k
          · have hy : Y z ≤ L * (1 / 2 : ℝ) ^ k := hzS.2
            rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hy]
          · have hy : ¬ Y z ≤ L * (1 / 2 : ℝ) ^ k := fun hy => hzS ⟨hGz, hy⟩
            rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hy]
        rw [hS_eq]
      · have hnot : z ∉ G ∩ {z : Phase | Y z ≤ L} := fun h => hYL h.2
        rw [Set.indicator_of_notMem hnot, mul_zero]
        exact zero_le
    · have hnot : z ∉ G ∩ {z : Phase | Y z ≤ L} := fun h => hGz h.1
      rw [Set.indicator_of_notMem hnot, mul_zero]
      exact zero_le
  calc (∫⁻ z : Phase, ENNReal.ofReal ((a + Y z) ^ (-β)) *
        (G ∩ {z : Phase | Y z ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ)
      ≤ ∫⁻ z : Phase, ∑' k : ℕ,
          ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
            (S k).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := lintegral_mono_ae hae
    _ = ∑' k : ℕ, ∫⁻ z : Phase,
          ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
            (S k).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
        rw [lintegral_tsum]
        intro k
        exact (measurable_const.mul
          (measurable_const.indicator (hSmeas k))).aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) * μ (S k) := by
        apply tsum_congr
        intro k
        have hm : Measurable ((S k).indicator (fun _ : Phase => (1 : ℝ≥0∞))) :=
          measurable_const.indicator (hSmeas k)
        rw [lintegral_const_mul _ hm, lintegral_indicator_const (hSmeas k) 1, one_mul]

/-! ## The single-kernel lintegral bound -/

lemma ofReal_fiberGoodSingle_eq {l : ℝ} {α : ℝ} {T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {Z : Config N} :
    (fun z : Phase => ENNReal.ofReal (fiberGoodSingle l α χ row flow n s N i j u Z z)) =
      fun z : Phase => ENNReal.ofReal
          ((signA row N + fiberRelGood α χ row flow n s N i j u Z z) ^ (-(l - (row.d : ℝ)))) *
        ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | fiberRelGood α χ row flow n s N i j u Z z' ≤
            2 * signRstar row N}).indicator (fun _ => (1 : ℝ≥0∞)) z := by
  classical
  funext z
  by_cases hz : fiberGood α T f χ row flow n s N i j Z z
  · rw [fiberGoodSingle_eq_of_mem hz]
    have hY := fiberRelGood_eq_of_mem (α := α) (row := row) (flow := flow) (u := u)
      (Z := Z) (n := n) (s := s) (N := N) (i := i) (j := j) hz
    rw [hY]
    unfold fiberK
    by_cases hle : fiberRelGood α χ row flow n s N i j u Z z ≤ 2 * signRstar row N
    · have hmem : z ∈ ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | fiberRelGood α χ row flow n s N i j u Z z' ≤ 2 * signRstar row N}) :=
        ⟨hz, hle⟩
      rw [if_pos hle, Set.indicator_of_mem hmem, mul_one]
      apply congrArg ENNReal.ofReal
      rw [hY]
      congr 1
      ring
    · have hnot : z ∉ ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'} ∩
          {z' : Phase | fiberRelGood α χ row flow n s N i j u Z z' ≤ 2 * signRstar row N}) :=
        fun h => hle h.2
      rw [if_neg hle, ENNReal.ofReal_zero, Set.indicator_of_notMem hnot, mul_zero]
  · have hnot : z ∉ ({z' : Phase | fiberGood α T f χ row flow n s N i j Z z'} ∩
        {z' : Phase | fiberRelGood α χ row flow n s N i j u Z z' ≤ 2 * signRstar row N}) :=
      fun h => hz h.1
    rw [fiberGoodSingle_eq_zero_of_not_mem hz, ENNReal.ofReal_zero,
      Set.indicator_of_notMem hnot, mul_zero]


end RieszChaos.ProofsB.S11
