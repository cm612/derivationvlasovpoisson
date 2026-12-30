module

public import RieszChaos.ProofsB.SoftReverse.Sdwf1Alg
public import RieszChaos.ProofsB.SoftReverse.Sdvc1Fam
public import RieszChaos.ProofsB.SoftReverse.Sdvc3Input

/-! # Assembly of `SofForwardInput` from the family of operators and the three probabilistic
clauses (prefix `sdwf_`) -/

@[expose] public section
set_option autoImplicit false

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdwf_transport_P {C d T : ℝ} {μ ν : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (e : μ = ν) (O : SdyOps C d T μ W) : (sdfcFam_transport e O).P = O.P := by
  subst e; rfl

set_option maxHeartbeats 800000 in
/-- The forward input for a given family `Φ N`, `O N`, given the fourth moment modulus (`h4`),
the continuity of the mean (`hmc`) and the remainder estimate (`hrem`). -/
theorem sdwf_input (hR : SdvProfileComparison) {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd)
    (Φ : ℕ → ℝ → ℝ → Phase → Phase)
    (hΦ : ∀ N, sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) (Φ N))
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) (hTT0 : T ≤ T0)
    (hTlim : T ≤ RieszChaos.LimJ.limT T0 B) (C₀ CO : ℝ) (hCO : 1 ≤ CO)
    (hD : ∀ N : ℕ, 1 ≤ N → SdyData C₀ (softCutoffScale σ N) T χ (fd N) (Φ N))
    (O : ∀ N : ℕ, SdyOps CO (softCutoffScale σ N) T (vlasovMeasure (fd N) 0)
      (sdyW χ (softCutoffScale σ N) (fd N) (Φ N)))
    (S : (N : ℕ) → ℝ → Config N → Config N)
    (h4 : ∃ C₄ : ℝ, ∃ N₄ : ℕ, ∀ N : ℕ, N₄ ≤ N → ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T,
      ∫ Z : Config N,
          (pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
            - pairKernelAverage (fun z w => -(O N).P 0 s z w) Z) ^ 4
            ∂(initialProductLaw (f 0) N)
        ≤ C₄ * (softLogScale σ N * |t - s|) ^ 2)
    (hmc : ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N →
      ContinuousOn (fun t => RieszChaos.m (A_t_R (O N).U t)) (Icc (0:ℝ) T) ∧
        RieszChaos.m (A_t_R (O N).U 0) = 0)
    (hrem : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ => initialProductLaw (f 0) N
          {Z : Config N | ∃ t ∈ Icc (0:ℝ) T,
            ε < |pathLogRatio (S N) (fd N) (f 0) t Z
              - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
              - RieszChaos.m (A_t_R (O N).U t)|})
        atTop (𝓝 0)) :
    SofForwardInput h T S := by
  -- the profile frame and the comparison
  obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0, IsSoftVlasovFrameOn T0 f Φ0 := by
    obtain ⟨Φ0, h0⟩ := softVlasovFrame_fields h.limitingLegacy h.hT0
    exact ⟨Φ0,
      { identity := h0.identity
        composition := h0.composition
        contDiffOn := h0.contDiffOn
        contDiffOn_backward := h0.contDiffOn_backward
        deriv := h0.deriv
        pushes_measure := h0.pushes_measure
        pushes_measure_backward := h0.pushes_measure_backward }⟩
  obtain ⟨CR, NR, hRN⟩ := hR σ T0 χ B f fd h Φ0 hΦ0 Φ (fun N _ => hΦ N) T hT hTT0
    C₀ hD
  obtain ⟨Na, hNa⟩ : ∃ Na : ℕ, Na = max 1 NR := ⟨_, rfl⟩
  have hNa1 : 1 ≤ Na := hNa ▸ le_max_left _ _
  have hNaR : NR ≤ Na := hNa ▸ le_max_right _ _
  have hDa : ∀ N : ℕ, Na ≤ N → SdyData C₀ (softCutoffScale σ N) T χ (fd N) (Φ N) :=
    fun N hN => hD N (hNa1.trans hN)
  have hRa : ∀ N : ℕ, Na ≤ N → ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      |sdyW χ (softCutoffScale σ N) (fd N) (Φ N) s z z' - sdyW χ (softCutoffScale σ N) f Φ0 s z z'|
        ≤ CR * (softCutoffScale σ N * sdyE 3 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N) * sdyE 2 (softCutoffScale σ N) (sdyX (Φ N) s z z')
          + Real.sqrt (softCutoffScale σ N)) :=
    fun N hN => hRN N (hNaR.trans hN)
  have hdiag := sdvc_family h hΦ0 Φ hT hT1 hTT0 hTlim C₀ CR CO Na hDa hRa (fun N _ => O N)
  obtain ⟨N₁, h01, e, C₂, K, Cβ, hyp⟩ :=
    sdvc_family_hyp h hΦ0 Φ hT hT1 hTT0 hTlim C₀ CR CO Na hDa hRa (fun N _ => O N)
  have hμ := hyp.prob
  have hcov := sdfc_cov hyp
  obtain ⟨C₇, hquart⟩ := sdfc_quart hyp
  obtain ⟨Cr, hCr0, hrow⟩ := sdg_row C₀ CO
  obtain ⟨C₄, N₄, h4⟩ := h4
  obtain ⟨N₃, hmc⟩ := hmc
  obtain ⟨Nq, hNq⟩ := eventually_atTop.1 hquart
  -- the constants
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = CO + Cr + |C₇| + |C₄| := ⟨_, rfl⟩
  have h7 := abs_nonneg C₇
  have h4' := abs_nonneg C₄
  have hC1 : 1 ≤ C := by linarith
  have hCOC : CO ≤ C := by linarith
  have hCrC : Cr ≤ C := by linarith
  have h7C : C₇ ≤ C := by linarith [le_abs_self C₇]
  have h4C : C₄ ≤ C := by linarith [le_abs_self C₄]
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = max (max (max 3 N₁) Nq) (max N₃ N₄) := ⟨_, rfl⟩
  have hN3 : 3 ≤ N₀ :=
    hN₀ ▸ (le_max_left 3 N₁).trans ((le_max_left _ Nq).trans (le_max_left _ _))
  have hNN1 : N₁ ≤ N₀ :=
    hN₀ ▸ (le_max_right 3 N₁).trans ((le_max_left _ Nq).trans (le_max_left _ _))
  have hNNq : Nq ≤ N₀ := hN₀ ▸ (le_max_right _ Nq).trans (le_max_left _ _)
  have hNN3 : N₃ ≤ N₀ := hN₀ ▸ (le_max_left N₃ N₄).trans (le_max_right _ _)
  have hNN4 : N₄ ≤ N₀ := hN₀ ▸ (le_max_right N₃ N₄).trans (le_max_right _ _)
  have hN1 : ∀ N : ℕ, N₀ ≤ N → 1 ≤ N := fun N hN => by omega
  have hℓdef : ∀ N : ℕ, softLogScale σ N = Real.log (1 / softCutoffScale σ N) := fun _ => rfl
  have hℓ0 : ∀ N : ℕ, 1 ≤ N → 0 ≤ softLogScale σ N := fun N hN =>
    Real.log_nonneg (one_le_one_div (hD N hN).d_pos (hD N hN).d_le)
  have hsup : ∀ N : ℕ, CO / softCutoffScale σ N = CO * (N : ℝ) ^ σ := fun N => by
    unfold softCutoffScale
    rw [Real.rpow_neg (Nat.cast_nonneg N), div_inv_eq_mul]
  have hprob : ∀ N : ℕ, IsProbabilityMeasure (vlasovMeasure (fd N) 0) := fun N => by
    rw [e N]; exact hμ
  refine ⟨⟨C, hC1, N₀, hN3, fun N => sdwf_A (O N), fun N => sdwf_a (O N), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun N _ t ht => sdwf_A_meas (O N) ht
  · exact fun N _ t ht z w => sdwf_A_symm (O N) ht z w
  · intro N _ t ht
    rw [← e N]
    exact sdwf_A_centred (O N) ht
  · exact fun N _ z w => sdwf_A_zero (O N) hT.le z w
  · exact fun N hN => (hmc N (hNN3.trans hN)).2
  · intro N hN t ht z w
    refine (sdwf_A_sup (O N) ht z w).trans ?_
    rw [hsup N]
    exact mul_le_mul_of_nonneg_right hCOC (Real.rpow_nonneg (Nat.cast_nonneg N) σ)
  · intro N hN t ht z
    have h1 := sdwf_row hrow (hD N (hN1 N hN)) (O N) ht z
    rw [← e N]
    refine h1.trans ?_
    rw [← hℓdef]
    have hℓ := hℓ0 N (hN1 N hN)
    have ht1 : t ≤ 1 := ht.2.trans hT1
    have htℓ : 0 ≤ t * softLogScale σ N := mul_nonneg ht.1 hℓ
    calc Cr * t * (1 + softLogScale σ N) = Cr * (t + t * softLogScale σ N) := by ring
      _ ≤ Cr * (1 + t * softLogScale σ N) := mul_le_mul_of_nonneg_left (by linarith) hCr0
      _ ≤ C * (1 + t * softLogScale σ N) :=
          mul_le_mul_of_nonneg_right hCrC (by linarith)
  · intro ε hε
    filter_upwards [hcov ε hε, eventually_ge_atTop N₁] with N hN hge t ht u hu
    have := hprob N
    have := hN hge t ht u hu
    simp only [sdfcAk, sdwf_transport_P] at this
    rw [← e N] at this ⊢
    rw [sdwf_cov_nested (O N) ht hu]
    exact this
  · intro N hN t ht u hu
    have := hprob N
    have hge : N₁ ≤ N := hNN1.trans hN
    have h1 := hNq N (hNNq.trans hN) hge t ht u hu
    simp only [sdfcAk, sdwf_transport_P] at h1
    rw [← e N] at h1 ⊢
    rw [sdwf_quart_nested (O N) ht hu]
    refine h1.trans ?_
    have hℓ := hℓ0 N (hN1 N hN)
    have hmin : 0 ≤ (min t u) ^ 2 := sq_nonneg _
    have hmax : 0 ≤ max t u := ht.1.trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h7C hmin) (mul_nonneg hmax hℓ)
  · intro ε hε
    filter_upwards [hdiag.2.2 ε hε, eventually_ge_atTop Na] with N hN hge t ht
    have := hN hge t ht
    rwa [sdvc_famA_eq] at this
  · exact fun N _ z w => sdwf_A_cont (O N) hT.le z w
  · exact fun N hN => (hmc N (hNN3.trans hN)).1
  · intro N hN s hs t ht
    refine (h4 N (hNN4.trans hN) s hs t ht).trans ?_
    exact mul_le_mul_of_nonneg_right h4C (sq_nonneg _)
  · exact hrem

end RieszChaos.ProofsB
