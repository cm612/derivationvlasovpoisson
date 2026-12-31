module

public import RieszChaos.ProofsB.PolySymbol.PseAssemble
public import RieszChaos.ProofsB.PolySymbol.PsjLaw
public import RieszChaos.ProofsB.PolySymbol.PsjCentre
public import RieszChaos.ProofsB.Cut.CoulMixtureClose

/-! # From the law of the mixture to the law of the profile -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- The correction constructed for the mixtures of a profile with an envelope is a correction for
the profile itself. -/
theorem psj_transfer (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    (h : pse_symbol_at D.T D.F a D.S) : pse_symbol_at D.T (fun _ => D.g) a D.S := by
  obtain ⟨P,hPm,hPt,hPb,hPi,hPe⟩ := h
  obtain ⟨C,hC,HC⟩ := psj_centre D hm ha
  let K (N : ℕ) (s : ℝ) := separatelyCentredKernel (vlasovMeasure (D.F N) s) (symbolKernel 2 a s)
  let Q (s : ℝ) := separatelyCentredKernel (vlasovMeasure D.g s) (symbolKernel 2 a s)
  have key : ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T D.g (D.S N) (P N) Q s ∧
      microCoulombError D.T D.g (D.S N) (P N) Q s ≤
        2 * microCoulombError D.T (D.F N) (D.S N) (P N) (K N) s + C := by
    intro N hN s hs
    have ht := profileTimeInterval_subset hs
    obtain ⟨hi₁,hi₂⟩ := hPi N s hs
    obtain ⟨hL,hLb⟩ := HC N hN s ht
    let X := fun Z => particleTransportDerivative D.T (D.S N) (P N) s Z +
      pairKernelAverage (K N s) Z
    let L := fun Z : Config N => pairKernelAverage (Q s) Z - pairKernelAverage (K N s) Z
    have he : (fun Z => particleTransportDerivative D.T (D.S N) (P N) s Z +
        pairKernelAverage (Q s) Z) = fun Z => X Z + L Z := by
      funext Z
      simp only [X,L]
      ring
    obtain ⟨h₁,hb₁⟩ := psj_law_integrable D hm ht hi₁
    obtain ⟨h₂,hb₂⟩ := psj_law_integrable (X := X) D hm ht hi₂
    refine ⟨⟨h₁,he.symm ▸ (show Integrable (fun Z => X Z + L Z) _ from h₂.add hL)⟩,?_⟩
    unfold microCoulombError
    rw [he]
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hw : (N:ℝ)^(-coulombOmega) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num [coulombOmega])
    have hw₀ : 0 ≤ (N:ℝ)^(-coulombOmega) := by positivity
    have hx : configL1Norm D.g s (fun Z => X Z + L Z) ≤
        2 * configL1Norm (D.F N) s X + C :=
      (cut_coul_first_add h₂ hL).trans (add_le_add hb₂ hLb)
    calc
      _ ≤ (N:ℝ)^coulombOmega * (2 * configL1Norm (D.F N) s (P N s)) +
          (N:ℝ)^(-coulombOmega) * (2 * configL1Norm (D.F N) s X + C) :=
        add_le_add (mul_le_mul_of_nonneg_left hb₁ (by positivity))
          (mul_le_mul_of_nonneg_left hx hw₀)
      _ ≤ (N:ℝ)^coulombOmega * (2 * configL1Norm (D.F N) s (P N s)) +
          ((N:ℝ)^(-coulombOmega) * (2 * configL1Norm (D.F N) s X) + C) := by
        rw [mul_add]
        exact add_le_add le_rfl (add_le_add le_rfl (mul_le_of_le_one_left hC hw))
      _ = _ := by
        change _ = 2 * ((N:ℝ)^coulombOmega * configL1Norm (D.F N) s (P N s) +
          (N:ℝ)^(-coulombOmega) * configL1Norm (D.F N) s X) + C
        ring
  refine ⟨P,hPm,hPt,hPb,?_,?_⟩
  · intro N s hs
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : IsFiniteMeasure (productLaw D.g s 0) := by
        rw [productLaw_eq_pi, Measure.pi_of_empty]
        infer_instance
      exact ⟨coul_config_zero_integrable _, coul_config_zero_integrable _⟩
    · exact (key N hN s hs).1
  · intro ε hε
    obtain ⟨C₁,hC₁,H⟩ := hPe ε hε
    refine ⟨2*C₁+C,by positivity,?_⟩
    filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN s hs
    have hX := Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast hN) hε.le
    refine (key N hN s hs).2.trans ?_
    calc
      _ ≤ 2 * (C₁*(N:ℝ)^ε) + C*(N:ℝ)^ε :=
        add_le_add (mul_le_mul_of_nonneg_left (H s hs) zero_le_two)
          (le_mul_of_one_le_right hC hX)
      _ = _ := by ring

end RieszChaos.ProofsB
