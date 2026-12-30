module

public import RieszChaos.ProofsB.Cut.SwcMarginal

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set S11
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- Conditional prediction fibre estimates on a chosen measurable event imply
the corresponding restricted switch-edge bound. The omitted-label
integration comes before both support-row integrals. -/
theorem cut_swc_restricted_edge_marginal (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
    {i j : Fin N} (hij : i ≠ j) {e : Fin N × Bool} (he : e ∈ cut_twoVisitFactors i j)
    (u : ℝ) (E : Set (Config N)) (hE : MeasurableSet E) (A₀ A₁ : ℝ≥0∞) :
    let l := cut_twoVisitMark i j e.2
    let k := e.1
    let q := cut_swc_omitted i j e
    let μ := vlasovMeasure (D.F N) s
    let ρ := productLaw (D.F N) s N
    let P := E.indicator (fun Z : Config N =>
      ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u Z|)
    let G (Z : Config N) :=
      ENNReal.ofReal ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Z l).1,v) (Z k)) (Z l).2‖
    let F (Z : Config N) := ENNReal.ofReal
      (‖predictionDeltaNoJ D.α D.g s N q Z l‖ + ‖predictionDeltaNoJ D.α D.g s N q Z k‖)
    let K (Z : Config N) := ENNReal.ofReal
      (‖rieszKernel D.α (position (Z l) - position (Z q))‖ +
        ‖rieszKernel D.α (position (Z k) - position (Z q))‖)
    Measurable P → Measurable G → Measurable F → Measurable K →
    (∀ Z, (∫⁻ z : Phase, P (Function.update Z q z) ∂μ) ≤ A₀) →
    (∀ Z, (∫⁻ z : Phase, K (Function.update Z q z) * P (Function.update Z q z) ∂μ) ≤ A₁) →
    (∫⁻ Z in E, ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ∂ρ) ≤
      A₀ * (∫⁻ Z, G Z * F Z ∂ρ) + (N : ℝ≥0∞)⁻¹ * (A₁ * ∫⁻ Z, G Z ∂ρ) := by
  classical
  intro l k q μ ρ P G F K hP hG hF hK hA₀ hA₁
  let : IsProbabilityMeasure μ := D.prob N hN s hs
  have hGq (Z : Config N) (z : Phase) : G (Function.update Z q z) = G Z :=
    congrArg ENNReal.ofReal (cut_swc_speed_and_soft_invariant D s hij he Z z).1
  have hFq (Z : Config N) (z : Phase) : F (Function.update Z q z) = F Z := by
    obtain ⟨_, hl, hk⟩ := cut_swc_speed_and_soft_invariant D s hij he Z z
    simp only [F]
    rw [hl, hk]
  have hM₀ := cut_swc_lintegral_fiber (μ := μ) q hP (hG.mul hF)
    (fun Z z => by
      change G (Function.update Z q z) * F (Function.update Z q z) = G Z * F Z
      rw [hGq, hFq]) hA₀
  have hM₁ := cut_swc_lintegral_fiber (μ := μ) q (hK.mul hP) hG hGq hA₁
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let B (Z : Config N) := (G Z * F Z) * P Z
  let J (Z : Config N) := G Z * (K Z * P Z)
  have hB : Measurable B := (hG.mul hF).mul hP
  rw [← lintegral_indicator hE]
  have hpoint (Z : Config N) : E.indicator (fun W =>
      ENNReal.ofReal (cut_swc_edge D n s i j e u W)) Z ≤
      B Z + (N : ℝ≥0∞)⁻¹ * J Z := by
    by_cases hZ : Z ∈ E
    · rw [indicator_of_mem hZ]
      have hPZ : P Z = ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u Z| :=
        indicator_of_mem hZ _
      refine (ENNReal.ofReal_le_ofReal (cut_swc_edge_split D n s hij he u Z)).trans_eq ?_
      rw [ENNReal.ofReal_add (by unfold cut_swc_edge_weight; positivity) (by unfold cut_swc_edge_weight; positivity)]
      rw [ENNReal.ofReal_mul (by unfold cut_swc_edge_weight; positivity),
        ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
        ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by unfold cut_swc_edge_weight; positivity)]
      unfold cut_swc_edge_weight
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      rw [← hPZ]
      change (P Z * G Z) * F Z + (N : ℝ≥0∞)⁻¹ * ((P Z * G Z) * K Z) = B Z + (N : ℝ≥0∞)⁻¹ * J Z
      unfold B J
      ac_rfl
    · rw [indicator_of_notMem hZ]
      exact bot_le
  refine (lintegral_mono hpoint).trans ?_
  have hJ : Measurable J := hG.mul (hK.mul hP)
  rw [lintegral_add_left hB, lintegral_const_mul _ hJ]
  exact add_le_add hM₀ (mul_le_mul_of_nonneg_left hM₁ bot_le)

end RieszChaos.ProofsB
