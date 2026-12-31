module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Weighted03

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S11.Weighted.Weighted03`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7
lemma m7rf_lintegral_fiberGoodSingle_ball_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (Z : Config N)
    (hS5 : m7rf_S5FiberInput α T f χ row flow n s N i j u Z)
    {l : ℝ} (hl : (row.d : ℝ) < l) (ζ : Pos) {c : ℝ} (hc : 0 ≤ c) {Ctp : ℝ}
    (hCtp : ∀ {r : ℝ}, 0 ≤ r →
      oneParticleMeasure (lawD s)
        {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
          fiberRel α χ row flow n s N i j u Z z ≤ r ∧
          ‖position z - ζ‖ ≤ c} ≤
        ENNReal.ofReal (Ctp * min (r ^ 3) (min (c ^ 3) (r ^ 3 * c ^ 3 / u ^ 3)))) :
    (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
        ({z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} ∩
          {z : Phase | ‖position z - ζ‖ ≤ c}).indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂(oneParticleMeasure (lawD s))) ≤
      ∑' k : ℕ, ENNReal.ofReal
          ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(l - (row.d : ℝ)))) *
        ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3)
          (min (c ^ 3) (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) := by
  classical
  set μ : Measure Phase := oneParticleMeasure (lawD s) with hμ
  set G : Set Phase := {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z} with hGdef
  set Y : Phase → ℝ := m7rf_fiberRelGood α χ row flow n s N i j u Z with hYdef
  set B : Set Phase := {z : Phase | ‖position z - ζ‖ ≤ c} with hBdef
  set a : ℝ := signA row N with hadef
  set R : ℝ := signRstar row N with hRdef
  set L : ℝ := 2 * R with hLdef
  set β : ℝ := l - (row.d : ℝ) with hβdef
  have ha : 0 < a := by rw [hadef]; exact signA_pos row hN
  have hRpos : 0 < R := by rw [hRdef]; exact signRstar_pos row hN
  have hL : 0 < L := by rw [hLdef]; linarith
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hBmeas : MeasurableSet B := by
    have hset : B = position ⁻¹' Metric.closedBall ζ c := by
      ext z; simp [B, Metric.mem_closedBall, dist_eq_norm]
    rw [hset]
    exact Metric.isClosed_closedBall.measurableSet.preimage continuous_fst.measurable
  have hG'meas : MeasurableSet (G ∩ B) := hS5.measurable_good.inter hBmeas
  have hYmeas : Measurable Y := by
    rw [hYdef]; exact m7rf_measurable_fiberRelGood α χ row flow n s N i j u Z hS5
  have hYnn : ∀ z, 0 ≤ Y z := by
    intro z; rw [hYdef]; exact m7rf_fiberRelGood_nonneg α χ row flow n s N i j u Z z
  have hset_eq : ∀ r : ℝ, (G ∩ B) ∩ {z : Phase | Y z ≤ r} =
      {z : Phase | fiberGoodRow α T f χ row flow n s N i j Z z ∧
        fiberRel α χ row flow n s N i j u Z z ≤ r ∧ ‖position z - ζ‖ ≤ c} := by
    intro r
    ext z
    constructor
    · intro hz
      rcases hz with ⟨⟨hGz, hBz⟩, hYz⟩
      have hfg : fiberGoodRow α T f χ row flow n s N i j Z z := by simpa [G] using hGz
      have hball : ‖position z - ζ‖ ≤ c := by simpa [B] using hBz
      have hrel : fiberRel α χ row flow n s N i j u Z z ≤ r := by
        have hYeq : Y z = fiberRel α χ row flow n s N i j u Z z :=
          m7rf_fiberRelGood_eq_of_mem hfg
        have hYz' : Y z ≤ r := by simpa using hYz
        rw [hYeq] at hYz'
        exact hYz'
      exact ⟨hfg, hrel, hball⟩
    · intro hz
      rcases hz with ⟨hfg, hrel, hball⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show fiberGoodRow α T f χ row flow n s N i j Z z
        exact hfg
      · show ‖position z - ζ‖ ≤ c
        exact hball
      · show m7rf_fiberRelGood α χ row flow n s N i j u Z z ≤ r
        rw [m7rf_fiberRelGood_eq_of_mem hfg]
        exact hrel
  have hzero : μ ((G ∩ B) ∩ {z : Phase | Y z ≤ 0}) = 0 := by
    have h0 := hCtp (r := 0) le_rfl
    rw [← hset_eq 0] at h0
    have hc3 : (0 : ℝ) ≤ c ^ 3 := by positivity
    have hinner : min (c ^ 3) ((0 : ℝ) ^ 3 * c ^ 3 / u ^ 3) = 0 := by
      have hzero : ((0 : ℝ) ^ 3 * c ^ 3 / u ^ 3) = 0 := by simp
      rw [hzero, min_eq_right hc3]
    have hz : ENNReal.ofReal (Ctp * min (0 ^ 3)
        (min (c ^ 3) (0 ^ 3 * c ^ 3 / u ^ 3))) = 0 := by
      have hzero0 : min ((0 : ℝ) ^ 3) (0 : ℝ) = 0 := by norm_num
      rw [hinner, hzero0, mul_zero, ENNReal.ofReal_zero]
    rw [hz] at h0
    exact le_antisymm h0 bot_le
  
  have hpt : ∀ z : Phase,
      ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
          (G ∩ B).indicator (fun _ => (1 : ℝ≥0∞)) z =
      ENNReal.ofReal ((a + Y z) ^ (-β)) *
          ((G ∩ B) ∩ {z' : Phase | Y z' ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    intro z
    have h1 := congrFun (m7rf_ofReal_fiberGoodSingle_eq (l := l) (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) (u := u) (Z := Z) (n := n) (s := s) (N := N)
      (i := i) (j := j)) z
    rw [h1]
    simp only [hadef, hLdef, hRdef, hβdef, ← hYdef, ← hGdef, ← hBdef]
    by_cases hGz : z ∈ G
    · have hGz' : fiberGoodRow α T f χ row flow n s N i j Z z := hGz
      by_cases hBz : z ∈ B
      · by_cases hYz : Y z ≤ L
        · have hm1 : z ∈ G ∩ {z' : Phase | Y z' ≤ L} := ⟨hGz, hYz⟩
          have hm2 : z ∈ G ∩ B := ⟨hGz, hBz⟩
          have hm3 : z ∈ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := ⟨hm2, hYz⟩
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2,
            Set.indicator_of_mem hm3]
          simp
        · have hn1 : z ∉ G ∩ {z' : Phase | Y z' ≤ L} := fun h => hYz h.2
          have hn3 : z ∉ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := fun h => hYz h.2
          rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn3]
          simp
      · have hn2 : z ∉ G ∩ B := fun h => hBz h.2
        have hn3 : z ∉ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := fun h => hBz h.1.2
        rw [Set.indicator_of_notMem hn2, Set.indicator_of_notMem hn3]
        simp
    · have hn1 : z ∉ G ∩ {z' : Phase | Y z' ≤ L} := fun h => hGz h.1
      have hn2 : z ∉ G ∩ B := fun h => hGz h.1
      have hn3 : z ∉ (G ∩ B) ∩ {z' : Phase | Y z' ≤ L} := fun h => hGz h.1.1
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2,
        Set.indicator_of_notMem hn3]
      simp
  have hrewrite : (∫⁻ z : Phase, ENNReal.ofReal (m7rf_fiberGoodSingle l α χ row flow n s N i j u Z z) *
        (G ∩ B).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ) =
      ∫⁻ z : Phase, ENNReal.ofReal ((a + Y z) ^ (-β)) *
        ((G ∩ B) ∩ {z' : Phase | Y z' ≤ L}).indicator (fun _ => (1 : ℝ≥0∞)) z ∂μ := by
    apply lintegral_congr; intro z; exact hpt z
  rw [hrewrite]
  have hlin := lintegral_ofReal_rpow_indicator_le_tsum (μ := μ) (G := G ∩ B) hG'meas hYmeas hYnn
    (a := a) (L := L) (β := β) ha hL hβ hzero
  refine hlin.trans ?_
  apply tsum_le_tsum
  intro k
  have hr : 0 ≤ L * (1 / 2 : ℝ) ^ k := by positivity
  have hmeask := hCtp (r := L * (1 / 2 : ℝ) ^ k) hr
  rw [← hset_eq (L * (1 / 2 : ℝ) ^ k)] at hmeask
  calc ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
        μ ((G ∩ B) ∩ {z : Phase | Y z ≤ L * (1 / 2 : ℝ) ^ k})
      ≤ ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
          ENNReal.ofReal (Ctp * min ((L * (1 / 2 : ℝ) ^ k) ^ 3)
            (min (c ^ 3) ((L * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) :=
        mul_le_mul' le_rfl hmeask
    _ = ENNReal.ofReal ((a + L * (1 / 2 : ℝ) ^ (k + 1)) ^ (-β)) *
          ENNReal.ofReal (Ctp * min ((L * (1 / 2 : ℝ) ^ k) ^ 3)
            (min (c ^ 3) ((L * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) := rfl
    _ = ENNReal.ofReal
          ((signA row N + (2 * signRstar row N) * (1 / 2 : ℝ) ^ (k + 1)) ^ (-(l - (row.d : ℝ)))) *
        ENNReal.ofReal (Ctp * min (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3)
          (min (c ^ 3) (((2 * signRstar row N) * (1 / 2 : ℝ) ^ k) ^ 3 * c ^ 3 / u ^ 3))) := by
        rw [hadef, hLdef, hRdef, hβdef]

end RieszChaos.ProofsB.S11
