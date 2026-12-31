module

public import RieszChaos.ProofsB.VarConc.VarConcW1
public import RieszChaos.ProofsB.VarConc.VarConcW2
public import RieszChaos.ProofsB.VarConc.VarConcW3
public import RieszChaos.ProofsB.VarConc.VarConcK5

/-! # W4a: helper estimates for the proof of `concentration_weak_chaos`

Absolute-error bound through a probability tail, the mean bound of the one-particle means,
the marginal integral identity, and the `Fin k` form of the product bound of W1. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

/-- `E|c - m| ≤ δ + 2 P{δ < |c - m|}` for a continuous `c` with `|c| ≤ 1` and `|m| ≤ 1`. -/
lemma concw_abs_integral_le {N : ℕ} (P : Measure (Config N)) [IsProbabilityMeasure P]
    {c : Config N → ℝ} (hc : Continuous c) (hc1 : ∀ Z, |c Z| ≤ 1) {m : ℝ} (hm : |m| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ Z, |c Z - m| ∂P ≤ δ + 2 * P.real {Z | δ < |c Z - m|} := by
  have hcm : Continuous (fun Z => |c Z - m|) := (hc.sub continuous_const).abs
  have hS : MeasurableSet {Z : Config N | δ < |c Z - m|} :=
    measurableSet_lt measurable_const hcm.measurable
  have hint : Integrable (fun Z => |c Z - m|) P :=
    concw_integrable P hcm (C := 2) fun Z => by
      rw [abs_abs]
      have := abs_sub (c Z) m
      linarith [hc1 Z]
  calc ∫ Z, |c Z - m| ∂P
      ≤ ∫ Z, (δ + Set.indicator {Z : Config N | δ < |c Z - m|} (fun _ => (2 : ℝ)) Z) ∂P := by
        refine integral_mono hint
          ((integrable_const δ).add ((integrable_const (2 : ℝ)).indicator hS)) fun Z => ?_
        by_cases hZ : δ < |c Z - m|
        · rw [Set.indicator_of_mem (show Z ∈ {Z : Config N | δ < |c Z - m|} from hZ)]
          have := abs_sub (c Z) m
          linarith [hc1 Z, abs_nonneg (c Z - m)]
        · rw [Set.indicator_of_notMem (show Z ∉ {Z : Config N | δ < |c Z - m|} from hZ)]
          linarith [not_lt.1 hZ]
    _ = δ + 2 * P.real {Z | δ < |c Z - m|} := by
        rw [integral_add (integrable_const δ) ((integrable_const (2 : ℝ)).indicator hS),
          integral_const, integral_indicator_const _ hS]
        simp [smul_eq_mul, mul_comm]

/-- The one-particle means are bounded by one on `[0, T]`. -/
lemma concw_vlasov_abs_le {T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile 2 T f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (φ : Phase →ᵇ ℝ) (hφ : ‖φ‖ ≤ 1) :
    |∫ z, φ z ∂vlasovMeasure f t| ≤ 1 := by
  haveI : IsProbabilityMeasure (vlasovMeasure f t) := conc_one_isProb hf (concw_sub_profile ht)
  have h := norm_integral_le_of_norm_le_const (μ := vlasovMeasure f t) (C := 1)
    (Eventually.of_forall fun z => (φ.norm_coe_le_norm z).trans hφ)
  simpa [Real.norm_eq_abs] using h

/-- The marginal integral is the integral over the particle law of the restriction. -/
lemma concw_marginal_integral {N k : ℕ} (S : ℝ → Config N → Config N) (fin : Phase → ℝ)
    (t : ℝ) (hk : k ≤ N) {Ψ : Config k → ℝ} (hΨ : Continuous Ψ) :
    ∫ Z, Ψ Z ∂marginalLaw S fin t k hk
      = ∫ Z, Ψ (fun i : Fin k => Z (Fin.castLE hk i)) ∂particleLaw S fin t := by
  unfold marginalLaw firstKMarginal
  rw [integral_map (measurable_pi_iff.2 fun i => measurable_pi_apply _).aemeasurable
    hΨ.aestronglyMeasurable]

/-- The product bound of W1 for families indexed by `Fin k`. -/
lemma concw_fin_bound {N k : ℕ} (hN : 0 < N) (P : Measure (Config N)) [IsProbabilityMeasure P]
    (hinv : ∀ σ : Equiv.Perm (Fin N), P.map (concPerm σ) = P)
    (φ : Fin k → Phase →ᵇ ℝ) (hφ : ∀ i, ‖φ i‖ ≤ 1) (m : Fin k → ℝ) (hm : ∀ i, |m i| ≤ 1)
    (hk : k ≤ N) :
    |(∫ Z, ∏ i : Fin k, φ i (Z (Fin.castLE hk i)) ∂P) - ∏ i, m i|
      ≤ ∑ i : Fin k, (2 * ((i : ℕ) : ℝ) / (N : ℝ) + ∫ Z, |concMean (φ i) Z - m i| ∂P) := by
  let φ' : ℕ → Phase →ᵇ ℝ := fun n => if h : n < k then φ ⟨n, h⟩ else 0
  let m' : ℕ → ℝ := fun n => if h : n < k then m ⟨n, h⟩ else 0
  have hφ' : ∀ n, ‖φ' n‖ ≤ 1 := fun n => by
    simp only [φ']
    split_ifs
    · exact hφ _
    · simp
  have hm' : ∀ n, |m' n| ≤ 1 := fun n => by
    simp only [m']
    split_ifs
    · exact hm _
    · simp
  have key := concw_products_bound hN P hinv φ' hφ' m' hm' k hk
  have hφi : ∀ i : Fin k, φ' (i : ℕ) = φ i := fun i => by
    simp only [φ', dif_pos i.isLt]
  have hmi : ∀ i : Fin k, m' (i : ℕ) = m i := fun i => by
    simp only [m', dif_pos i.isLt]
  simpa only [hφi, hmi] using key

end RieszChaos.ProofsB
