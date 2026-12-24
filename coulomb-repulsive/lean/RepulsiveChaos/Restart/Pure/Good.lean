module
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set

/-- (RT6) `SampleGood` is stable under finite intersection with polynomially many sets: if `G_k`, `k ∈ ι` (`|ι| ≤ N^m`), are `SampleGood δ c₀ C₀ μ` then the intersection is `SampleGood δ c C μ`
for `c < c₀` and `C = C₀`, `N ≥ N₀` (`N^m ≤ exp((c₀ - c) p)`, `Measure.iUnion_le`-type union bound). -/
theorem sampleGood_inter (δ c₀ C₀ c : ℝ) (m : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hC₀ : 0 < C₀) (hc : 0 < c) (hcc : c < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure (Config N)) {ι : Type} (I : Finset ι) (G : ι → Set (Config N)),
      I.card ≤ N^m → (∀ k ∈ I, SampleGood δ c₀ C₀ μ (G k)) →
      SampleGood δ c C₀ μ (⋂ k ∈ I, G k) := by
  set θ : ℝ := 1/6 - δ/8 with hθ
  have hθpos : 0 < θ := by rw [hθ]; linarith
  set d : ℝ := c₀ - c with hd_def
  have hdpos : 0 < d := by rw [hd_def]; linarith
  set K : ℝ := 2*(m:ℝ)/(θ*d) with hK_def
  have hK0 : 0 ≤ K := by rw [hK_def]; positivity
  -- threshold: `K ≤ N^{θ/2}` for `N ≥ K^{2/θ}`
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, K^(2/θ) ≤ N₀ := ⟨⌈K^(2/θ)⌉₊, Nat.le_ceil _⟩
  refine ⟨max N₀ 2, fun N hN μ ι I G hcard hG => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNge : K^(2/θ) ≤ (N:ℝ) := le_trans hN₀ (by exact_mod_cast hNN₀)
  -- `K ≤ N^{θ/2}`
  have hKle : K ≤ (N:ℝ)^(θ/2) := by
    have h1 : (K^(2/θ))^(θ/2) ≤ (N:ℝ)^(θ/2) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hK0 _) hNge (by linarith)
    rw [← Real.rpow_mul hK0, show 2/θ*(θ/2) = 1 by field_simp, Real.rpow_one] at h1
    exact h1
  -- `m log N ≤ d N^θ`
  have hlog : (m:ℝ) * Real.log N ≤ d * (N:ℝ)^θ := by
    have hl := Real.log_le_rpow_div hNpos.le (show 0 < θ/2 by linarith)
    have hsq : (N:ℝ)^θ = (N:ℝ)^(θ/2) * (N:ℝ)^(θ/2) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hpow : 0 ≤ (N:ℝ)^(θ/2) := Real.rpow_nonneg hNpos.le _
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hK_eq : K * (θ*d) = 2*m := by rw [hK_def]; field_simp
    have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have h2 : (m:ℝ) * Real.log N ≤ (m:ℝ) * ((N:ℝ)^(θ/2) / (θ/2)) :=
      mul_le_mul_of_nonneg_left hl hm0
    have h3 : (m:ℝ) * ((N:ℝ)^(θ/2) / (θ/2)) = (K*d) * (N:ℝ)^(θ/2) := by
      rw [hK_def]; field_simp
    have h4 : (K*d) * (N:ℝ)^(θ/2) ≤ (d * (N:ℝ)^(θ/2)) * (N:ℝ)^(θ/2) := by
      have : K * d ≤ (N:ℝ)^(θ/2) * d := by nlinarith
      nlinarith [hpow]
    calc (m:ℝ) * Real.log N ≤ (m:ℝ) * ((N:ℝ)^(θ/2) / (θ/2)) := h2
      _ = (K*d) * (N:ℝ)^(θ/2) := h3
      _ ≤ (d * (N:ℝ)^(θ/2)) * (N:ℝ)^(θ/2) := h4
      _ = d * (N:ℝ)^θ := by rw [hsq]; ring
  -- `N^m ≤ exp(d N^θ)`
  have hpowle : (N:ℝ)^m ≤ Real.exp (d * (N:ℝ)^θ) := by
    have e1 : Real.exp ((m:ℝ) * Real.log N) = (N:ℝ)^m := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hNpos m)]
    rw [← e1]
    exact Real.exp_le_exp.mpr hlog
  unfold SampleGood at hG ⊢
  have hlam : likelihoodScale δ N = (N:ℝ)^θ := rfl
  have hinter : MeasurableSet (⋂ k ∈ I, G k) :=
    Finset.measurableSet_biInter I (fun k hk => (hG k hk).1)
  refine ⟨hinter, ?_⟩
  have hcompl : (⋂ k ∈ I, G k)ᶜ = ⋃ k ∈ I, (G k)ᶜ := by
    ext Z; simp
  rw [hcompl, hlam]
  rw [hlam] at hG
  refine (measure_biUnion_finset_le I (fun k => (G k)ᶜ)).trans ?_
  set X : ℝ := C₀ * Real.exp (-c₀ * (N:ℝ)^θ) with hX
  have hXnn : 0 ≤ X := by rw [hX]; positivity
  calc ∑ k ∈ I, μ (G k)ᶜ ≤ ∑ k ∈ I, ENNReal.ofReal X :=
        Finset.sum_le_sum (fun k hk => (hG k hk).2)
    _ = ENNReal.ofReal ((I.card:ℝ) * X) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (C₀ * Real.exp (-c * (N:ℝ)^θ)) := by
        apply ENNReal.ofReal_le_ofReal
        have hcard' : (I.card : ℝ) ≤ (N:ℝ)^m := by exact_mod_cast hcard
        have hexp : Real.exp (d * (N:ℝ)^θ) * Real.exp (-c₀ * (N:ℝ)^θ)
            = Real.exp (-c * (N:ℝ)^θ) := by
          rw [← Real.exp_add]; congr 1; rw [hd_def]; ring
        calc (I.card:ℝ) * X ≤ (N:ℝ)^m * X := mul_le_mul_of_nonneg_right hcard' hXnn
          _ ≤ Real.exp (d * (N:ℝ)^θ) * X := mul_le_mul_of_nonneg_right hpowle hXnn
          _ = C₀ * (Real.exp (d * (N:ℝ)^θ) * Real.exp (-c₀ * (N:ℝ)^θ)) := by rw [hX]; ring
          _ = C₀ * Real.exp (-c * (N:ℝ)^θ) := by rw [hexp]

end RepulsiveChaos
