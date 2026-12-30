module

public import RieszChaos.ProofsB.Cut.SwcSplit
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory S11
open scoped ENNReal BigOperators

/-- Integrate the omitted label first and retain any measurable weight
independent of that label. -/
theorem cut_swc_lintegral_fiber {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    (q : Fin N) {A G : Config N → ℝ≥0∞} (hA : Measurable A) (hG : Measurable G)
    (hGq : ∀ Z z, G (Function.update Z q z) = G Z) {C : ℝ≥0∞}
    (hC : ∀ Z, (∫⁻ z : Phase, A (Function.update Z q z) ∂μ) ≤ C) :
    (∫⁻ Z, G Z * A Z ∂(Measure.pi fun _ : Fin N => μ)) ≤
      C * (∫⁻ Z, G Z ∂(Measure.pi fun _ : Fin N => μ)) := by
  classical
  have hprod : Measurable (fun Z => G Z * A Z) := hG.mul hA
  have hCprod : Measurable (fun Z => G Z * C) := hG.mul_const C
  have H := lintegral_le_of_lmarginal_le (μ := fun _ : Fin N => μ) {q} hprod hCprod
  refine (H ?_).trans_eq ((lintegral_mul_const C hG).trans (mul_comm _ _))
  rw [lmarginal_singleton, lmarginal_singleton]
  intro Z
  simp only [hGq]
  have hm : Measurable (fun z : Phase => A (Function.update Z q z)) :=
    hA.comp (measurable_update Z (a := q))
  rw [lintegral_const_mul _ hm, lintegral_const,
    measure_univ, mul_one]
  exact mul_le_mul_of_nonneg_left (hC Z) bot_le

private theorem cut_swc_omit_invariant {α : ℝ} {g : ℝ → Phase → ℝ} {s : ℝ}
    {N : ℕ} {q p : Fin N} (hp : p ≠ q) (Z : Config N) (z : Phase) :
    predictionDeltaNoJ α g s N q (Function.update Z q z) p =
      predictionDeltaNoJ α g s N q Z p := by
  unfold predictionDeltaNoJ newtonAccelNoJ
  rw [Function.update_of_ne hp]
  congr 2
  exact Finset.sum_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

/-- The two switch endpoints and the rows with the omitted force deleted
are unchanged when only the omitted prediction label is replaced. -/
theorem cut_swc_speed_and_soft_invariant (D : CutTrial) {N : ℕ} (s : ℝ)
    {i j : Fin N} (hij : i ≠ j) {e : Fin N × Bool} (he : e ∈ cut_twoVisitFactors i j)
    (Z : Config N) (z : Phase) :
    let l := cut_twoVisitMark i j e.2
    let k := e.1
    let q := cut_swc_omitted i j e
    let U := Function.update Z q z
    let F (Y : Config N) :=
      ‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N ((Y l).1,v) (Y k)) (Y l).2‖
    F U = F Z ∧
      predictionDeltaNoJ D.α D.g s N q U l = predictionDeltaNoJ D.α D.g s N q Z l ∧
      predictionDeltaNoJ D.α D.g s N q U k = predictionDeltaNoJ D.α D.g s N q Z k := by
  intro l k q U F
  obtain ⟨hlq, _, hqk⟩ := cut_swc_edge_distinct hij he
  change l ≠ q at hlq
  change q ≠ k at hqk
  exact ⟨by simp only [F, U, Function.update_of_ne hlq, Function.update_of_ne hqk.symm],
    cut_swc_omit_invariant hlq Z z, cut_swc_omit_invariant hqk.symm Z z⟩

set_option maxHeartbeats 500000 in
/-- Conditional prediction fibre estimates imply the actual soft and bare
switch-edge bound at one offset. The two support-row integrals left on the
right involve only marks other than the prediction label. -/
theorem cut_swc_edge_marginal (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T)
    {i j : Fin N} (hij : i ≠ j) {e : Fin N × Bool} (he : e ∈ cut_twoVisitFactors i j)
    (u : ℝ) (A₀ A₁ : ℝ≥0∞) :
    let l := cut_twoVisitMark i j e.2
    let k := e.1
    let q := cut_swc_omitted i j e
    let μ := vlasovMeasure (D.F N) s
    let ρ := productLaw (D.F N) s N
    let P (Z : Config N) := ENNReal.ofReal |cutEta D.χ D.row N u * cut_raw D n N s i j u Z|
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
    (∫⁻ Z, ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ∂ρ) ≤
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
  have hpoint (Z : Config N) : ENNReal.ofReal (cut_swc_edge D n s i j e u Z) ≤
      B Z + (N : ℝ≥0∞)⁻¹ * J Z := by
    refine (ENNReal.ofReal_le_ofReal (cut_swc_edge_split D n s hij he u Z)).trans_eq ?_
    rw [ENNReal.ofReal_add (by unfold cut_swc_edge_weight; positivity) (by unfold cut_swc_edge_weight; positivity)]
    rw [ENNReal.ofReal_mul (by unfold cut_swc_edge_weight; positivity),
      ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), ENNReal.ofReal_inv_of_pos hNpos,
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by unfold cut_swc_edge_weight; positivity)]
    unfold cut_swc_edge_weight
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    change (P Z * G Z) * F Z + (N : ℝ≥0∞)⁻¹ * ((P Z * G Z) * K Z) = B Z + (N : ℝ≥0∞)⁻¹ * J Z
    unfold B J
    ac_rfl
  refine (lintegral_mono hpoint).trans ?_
  have hJ : Measurable J := hG.mul (hK.mul hP)
  rw [lintegral_add_left hB, lintegral_const_mul _ hJ]
  exact add_le_add hM₀ (mul_le_mul_of_nonneg_left hM₁ bot_le)

end RieszChaos.ProofsB
