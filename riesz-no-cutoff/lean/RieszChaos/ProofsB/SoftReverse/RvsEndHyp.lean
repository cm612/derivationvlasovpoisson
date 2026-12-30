module

public import RieszChaos.ProofsB.SoftReverse.RvsEndIn
public import RieszChaos.ProofsB.SoftReverse.RvsEndC
public import RieszChaos.ProofsB.SoftReverse.RvsEndD

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- A nonnegative sequence tending to `0` once it is eventually below every `η > 0`. -/
lemma rvsEnd_tendsto_zero (f : ℕ → ℝ) (hf0 : ∀ j, 0 ≤ f j)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, f j ≤ η) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j => lt_of_lt_of_le ha (hf0 j),
    fun b hb => (h (b / 2) (by linarith)).mono fun j hj => lt_of_le_of_lt hj (by linarith)⟩

/-- The two log-scale tail hypotheses of `rvs_tra_dist` along `φ`, from `rvsEndIn`. -/
lemma rvsEnd_rho_hyps {σ : ℝ} {β : ℝ → ℝ} {T : ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    {C : ℝ} {N₀ : ℕ}
    {K : (N : ℕ) → (t : ℝ) → Option (RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N)
        (C * (N : ℝ) ^ σ) C (C * t))}
    {ρ : (N : ℕ) → ℝ → Config N → ℝ}
    (hN : rvsEndIn σ β T fin fd S C N₀ K ρ)
    (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (hφN : ∀ j, N₀ ≤ φ j)
    (t : ℕ → ℝ) (ht : ∀ j, t j ∈ softTimeInterval T)
    (r : (j : ℕ) → RvsRevKernel (vlasovMeasure (fd (φ j)) (t j)) (softLogScale σ (φ j))
        (C * (φ j : ℝ) ^ σ) C (C * t j))
    (hr : ∀ j, K (φ j) (t j) = some (r j)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun j => (particleLaw (S (φ j)) fin (t j)
        {Z : Config (φ j) | 0 < ρ (φ j) (t j) Z ∧
          ε < |Real.log (ρ (φ j) (t j) Z) - (-RieszChaos.m (r j).𝒞 - pairKernelAverage (r j).H Z)|}).toReal)
        atTop (𝓝 0)) ∧
    Tendsto (fun j => (particleLaw (S (φ j)) fin (t j)
        {Z : Config (φ j) | (1 / 40 : ℝ) * Real.log (φ j) < Real.log (ρ (φ j) (t j) Z)}).toReal)
        atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, _, _, hρ2⟩ := hN
  constructor
  · intro ε hε
    refine rvsEnd_tendsto_zero _ (fun j => ENNReal.toReal_nonneg) (fun η hη => ?_)
    have hev := hφ.eventually ((hρ2 ε hε η hη).mono fun N hN' => hN')
    filter_upwards [hev] with j hj
    exact (hj (t j) (ht j) (r j) (hr j)).1
  · refine rvsEnd_tendsto_zero _ (fun j => ENNReal.toReal_nonneg) (fun η hη => ?_)
    have hev := hφ.eventually ((hρ2 1 one_pos η hη).mono fun N hN' => hN')
    filter_upwards [hev] with j hj
    exact (hj (t j) (ht j) (r j) (hr j)).2

/-- `happ` of `rvs_tra_dist`, from the last clause of `rvs_wir_ext`. -/
lemma rvsEnd_happ_of
    (N : ℕ) (hN : 0 < N) (x : ℝ) (hx : x ≤ (1 / (N : ℝ)) ^ 2) :
    x ≤ (N : ℝ)⁻¹ := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 / (N : ℝ)) ^ 2 ≤ (N : ℝ)⁻¹ := by
    rw [← one_div]
    have hp : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hle : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hNR
    calc (1 / (N : ℝ)) ^ 2 = (1 / (N : ℝ)) * (1 / (N : ℝ)) := by ring
      _ ≤ (1 / (N : ℝ)) * 1 := mul_le_mul_of_nonneg_left hle hp
      _ = 1 / (N : ℝ) := mul_one _
  linarith

/-- `rvsM h - m 𝒞 → 0` from `|rvsM h - m 𝒞| ≤ 1/φ`. -/
lemma rvsEnd_M_tendsto (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (a b : ℕ → ℝ)
    (hab : ∀ j, |a j - b j| ≤ 1 / (φ j : ℝ)) :
    Tendsto (fun j => a j - b j) atTop (𝓝 0) := by
  have hφR : Tendsto (fun j => (φ j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ
  have hδ : Tendsto (fun j => 1 / (φ j : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hφR
  exact squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact hab j) hδ

end RieszChaos.ProofsB
