module

public import RieszChaos.ProofsB.Cut.ForestPairBudget
public import RieszChaos.ProofsB.Cut.TrpForestDistinct

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem cut_forest_pair_full {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Set Ω) (hG : MeasurableSet G) (x y f : Ω → ℝ) (hx : Measurable x)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ |x z| * |y z|)
    (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {A : ℝ≥0∞} (hA : A ≠ ⊤) (q m : ℕ) (hm : m ≤ 4) {η : ℝ} (hη : 0 < η)
    (u : ℝ) {K B : ℝ} (hB : 0 ≤ B)
    (hK : (cut_forest_coeff A m).toReal + (B + B) ≤ K)
    (h1 : (∫⁻ z in Gᶜ, ENNReal.ofReal ((x z)^2) ∂μ) ≤
      ENNReal.ofReal (B * (N:ℝ)^(-cut_forest_pair_power r q)))
    (h2 : (∫⁻ z in Gᶜ, ENNReal.ofReal ((y z)^2) ∂μ) ≤
      ENNReal.ofReal (B * (N:ℝ)^(-cut_forest_pair_power r q)))
    (hg : (∫⁻ z in G, ENNReal.ofReal (f z) ∂μ) ≤
      cut_triple_marked_coeff A N (η/4) m * (cut_forest_rate r N (some u))^2 *
        (cut_forest_rate r N none)^q) :
    (∫ z, f z ∂μ) ≤ K * (N:ℝ)^η * signRstar r N ^ (2 + 2 * (r.d:ℝ)) * signM r N ^ q := by
  let U := (N:ℝ)^(-cut_forest_pair_power r q)
  have hU : 0 ≤ U := Real.rpow_nonneg (by positivity) _
  have ht := cut_forest_pair_tail (μ.restrict Gᶜ) x y f hx (fun z => (hf z).2)
    (mul_nonneg hB hU) h1 h2
  have hh := hg.trans (cut_forest_pair_budget r hN hA q m hm hη u)
  refine (cut_tri_tail_split μ G hG f (fun z => (hf z).1)
    (by positivity) (by positivity) hh ht).trans ?_
  have hpow : 1 ≤ (N:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hN) hη.le
  rw [mul_assoc (K * _),← cut_forest_pair_power_eq r hN,← add_mul,← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ hU
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (zero_le_one.trans hpow))
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (add_nonneg hB hB) hpow)

end RieszChaos.ProofsB
