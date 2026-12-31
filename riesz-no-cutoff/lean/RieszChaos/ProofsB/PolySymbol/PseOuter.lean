module

public import RieszChaos.ProofsB.Cut.SymbolOuter
public import RieszChaos.ProofsB.PolySymbol.PseReg
public import RieszChaos.ProofsB.PolySymbol.PseSecond

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 540000 in
/-- The outer Coulomb kernel has bounded scaled error under the mixture law
for symbols with uniform polynomial difference bounds. -/
theorem pse_symbol_outer_bound (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, Measurable (D.a N t))
    (hSym : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖D.a N t z - D.a N t w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k) :
    cut_symbol_outer_data D := by
  obtain ⟨A,hA₀,hsec⟩ := pse_symbol_reg_second D hmix D.hχ (k := k) hM
  obtain ⟨G₂,hG₂,hGi⟩ := cut_asm_mix_bracket_moment D hmix (2*k)
  let G := Real.sqrt G₂
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  let g := fun z => japaneseBracket z ^ k
  have hg : Measurable g := by
    apply Continuous.measurable
    unfold g japaneseBracket phaseNormSq
    fun_prop
  have hg₀ (z : Phase) : 0 ≤ g z := pow_nonneg (japaneseBracket_pos z).le _
  have hgEq (z : Phase) : g z ^ 2 = japaneseBracket z ^ (2*k) := by
    dsimp [g]
    rw [← pow_mul, mul_comm k]
  refine ⟨4*A*G*Real.sqrt 2,by positivity,?_⟩
  intro N hN s hs
  have ht := profileTimeInterval_subset hs
  let μ := vlasovMeasure (D.F N) s
  let _ := D.prob N hN s ht
  let R := cut_coul_shell_top_at N
  obtain ⟨hR,hR₁,hRe⟩ := cut_coul_shell_outer_scale hN
  have hR' : 0 < R := hR
  obtain ⟨hMoment, hMomentBound⟩ := hGi N hN s ht
  have hgi : Integrable (fun z => g z ^ 2) μ := by
    simpa only [hgEq] using hMoment
  have hg₂ : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hgi
  have hGn : eLpNorm g 2 μ ≤ ENNReal.ofReal G := by
    refine indc_eLpNorm_two_le μ g hG hg.aestronglyMeasurable ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    unfold G
    rw [Real.sq_sqrt hG₂]
    simpa only [hgEq] using hMomentBound
  have hrow (z : Phase) : (∫⁻ w, ENNReal.ofReal (cut_symbol_reg (D.a N) D.χ R s z w ^ 2) ∂μ) ≤
      ENNReal.ofReal ((A*R^(-(1:ℝ)/2))^2 * g z ^ 2) := by
    exact hsec N hN (D.a N) (hSym N hN) R hR hR₁ s ht z
  obtain ⟨hi,hFirst⟩ := cut_symbol_pair_L1 (f := D.F N) (s := s) N
    (cut_symbol_reg_symm _ _ hR' s) (pse_symbol_reg_meas (ha N hN s ht) D.hχ hR') hg hg₀
    (show 0 ≤ A*R^(-(1:ℝ)/2) by positivity) hG hg₂ hGn hrow
  have h0 (Z : Config N) : particleTransportDerivative D.T (D.S N) (fun _ _ => 0) s Z = 0 := by
    simp [particleTransportDerivative]
  refine ⟨⟨integrable_zero _ _ _,?_⟩,?_⟩
  · simp only [h0,zero_add]
    exact hi
  · unfold microCoulombError
    have hL₀ : configL1Norm (D.F N) s (fun _ : Config N => 0) = 0 := by simp [configL1Norm]
    simp only [h0,hL₀,mul_zero,zero_add]
    have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    refine (mul_le_mul_of_nonneg_left hFirst (Real.rpow_nonneg hN₀.le _)).trans ?_
    have hcancel : (N:ℝ)^(-coulombOmega)*(N:ℝ)^coulombOmega = 1 := by
      rw [← Real.rpow_add hN₀,neg_add_cancel,Real.rpow_zero]
    calc
      _ = ((N:ℝ)^(-coulombOmega)*(4*A*G))*R^(-(1:ℝ)/2) := by ring
      _ ≤ ((N:ℝ)^(-coulombOmega)*(4*A*G))*(Real.sqrt 2*(N:ℝ)^coulombOmega) :=
        mul_le_mul_of_nonneg_left hRe (by positivity)
      _ = ((N:ℝ)^(-coulombOmega)*(N:ℝ)^coulombOmega)*(4*A*G*Real.sqrt 2) := by ring
      _ = _ := by rw [hcancel,one_mul]

#print axioms pse_symbol_outer_bound

end RieszChaos.ProofsB
