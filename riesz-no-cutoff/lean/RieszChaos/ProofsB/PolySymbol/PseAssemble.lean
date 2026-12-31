module

public import RieszChaos.ProofsB.Cut.SymbolShell
public import RieszChaos.ProofsB.PolySymbol.PseRestore

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Uniform corrections for a single untruncated symbol under a family of laws. -/
def pse_symbol_at (T : ℝ) (F : ℕ → ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  let K := fun N s => separatelyCentredKernel (vlasovMeasure (F N) s) (symbolKernel 2 a s)
  ∃ P : (N : ℕ) → ConfigObservable N,
    (∀ N, Measurable (Function.uncurry (P N))) ∧
    (∀ N, TransportDifferentiable T (S N) (P N)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc 0 T → ∀ Z, |P N s Z| ≤ C) ∧
    (∀ N s, s ∈ Icc 0 T → MicroIntegrable T (F N) (S N) (P N) (K N) s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 T, microCoulombError T (F N) (S N) (P N) (K N) s ≤ C*(N:ℝ)^ε

set_option maxHeartbeats 780000 in
/-- Assemble a correction for the original symbol. The small-scale inputs
are the two projections of the ordinary small-scale witness. The tail
assumption is the last projection of pse_joint_radius at exponent zero. -/
theorem pse_symbol_assemble (D : CutTrial) (hα : D.α = 2) (hr : D.row = scalesRowCoulomb)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {R : ℕ → ℝ} (hA : ∀ N, 1 ≤ N → D.a N = mthree_truncated_symbol D.χ (R N) a)
    (htail : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T,
      let L := pse_full_error (N := N) (D.F N) a D.χ (R N) t
      Integrable L (productLaw (D.F N) t N) ∧ configL1Norm (D.F N) t L ≤ (N:ℝ)^(-(0:ℝ)))
    {M : ℝ → (N : ℕ) → ConfigObservable N} (hM : cut_symbol_mid_data D M)
    {U : (N : ℕ) → ConfigObservable N}
    (hreg : ∀ᶠ N : ℕ in atTop,
      Measurable (Function.uncurry (U N)) ∧ TransportDifferentiable D.T (D.S N) (U N) ∧
      ∀ s ∈ Icc 0 D.T, (∀ Z, |U N s Z| ≤ 2) ∧
        MicroIntegrable D.T (D.F N) (D.S N) (U N) (cut_small D N) s)
    (herr : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, microCoulombError D.T (D.F N) (D.S N) (U N)
        (cut_small D N) s ≤ C * (N:ℝ)^ε) : pse_symbol_at D.T D.F a D.S := by
  unfold pse_symbol_at
  intro K
  obtain ⟨hO,htel⟩ := pse_truncated_trial D hα hr hmix ha hA
  let V := cut_coul_shell_correction M
  let A := fun N => cut_symbol_shell_kernel D N
  let B := fun N => cut_small D N
  let C := cut_symbol_outer D
  let b := cut_symbol_full D
  obtain ⟨C₃,hC₃,H₀⟩ := hO
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1
    (hreg.and ((cut_symbol_shell_sup D hM).and
      ((eventually_ge_atTop (2:ℕ)).and htail)))
  let P : (N : ℕ) → ConfigObservable N := fun N =>
    if N₁ ≤ N then (fun s Z => V N s Z + U N s Z) else (fun _ _ => 0)
  have hData (N : ℕ) (hN : N₁ ≤ N) : Measurable (Function.uncurry (P N)) ∧
      TransportDifferentiable D.T (D.S N) (P N) ∧
      ∀ s ∈ Icc 0 D.T, (∀ Z, |P N s Z| ≤ 3) ∧
        MicroIntegrable D.T (D.F N) (D.S N) (P N) (b N) s ∧
        microCoulombError D.T (D.F N) (D.S N) (P N) (b N) s ≤
          microCoulombError D.T (D.F N) (D.S N) (V N) (A N) s +
          microCoulombError D.T (D.F N) (D.S N) (U N) (B N) s +
          microCoulombError D.T (D.F N) (D.S N) (fun _ _ => 0) (C N) s := by
    have ⟨⟨hUm,hUt,hRegular⟩,hVsup,hN₂,_⟩ := hN₁ N hN
    have hOuter := H₀ N (by omega)
    obtain ⟨hVm,hVt,hVI⟩ := cut_symbol_shell_transport D hM hN₂
    rw [show P N = fun s Z => V N s Z+U N s Z from ite_eq_left hN]
    refine ⟨hVm.add hUm,cut_coul_transport_add hVt hUt,?_⟩
    intro s hs
    have ht := profileTimeInterval_subset hs
    obtain ⟨hUSup,hUI⟩ := hRegular s hs
    have hae := cut_coul_ae_collisionFree (D.meas N (by omega) s ht) N
    obtain ⟨hUV,hUVe⟩ := cut_coul_micro_add ht hae hVt hUt (hVI s hs) hUI
    have htd₀ : TransportDifferentiable D.T (D.S N) (fun _ _ => 0) :=
      (zero_boundedTransportCorrection D.T (D.S N)).transport
    obtain ⟨hMI,hErr⟩ := cut_coul_micro_add ht hae (cut_coul_transport_add hVt hUt) htd₀
      hUV (hOuter s hs).1
    have heq (z w : Phase) : A N s z w+B N s z w+C N s z w = b N s z w :=
      (htel N (by omega) s ht z w).symm
    have hK : (fun z w => A N s z w+B N s z w+C N s z w) = b N s := funext fun z => funext (heq z)
    simp only [add_zero] at hMI hErr
    refine ⟨fun Z => (abs_add_le _ _).trans (by linarith [hVsup s hs Z,hUSup Z]),
      indg_microIntegrable_congr heq hMI,?_⟩
    unfold microCoulombError at hErr ⊢
    dsimp only at hErr
    rw [hK] at hErr
    exact hErr.trans (add_le_add hUVe le_rfl)
  refine ⟨P,?_,?_,⟨3,by norm_num,?_⟩,?_,?_⟩
  · intro N
    by_cases hN : N₁ ≤ N
    · exact (hData N hN).1
    · rw [show P N = fun _ _ => 0 from ite_eq_right hN]
      exact measurable_const
  · intro N
    by_cases hN : N₁ ≤ N
    · exact (hData N hN).2.1
    · rw [show P N = fun _ _ => 0 from ite_eq_right hN]
      exact (zero_boundedTransportCorrection D.T (D.S N)).transport
  · intro N s hs Z
    by_cases hN : N₁ ≤ N
    · exact ((hData N hN).2.2 s hs).1 Z
    · simp [P,hN]
  · intro N s hs
    by_cases hN : N₁ ≤ N
    · have hi := ((hData N hN).2.2 s hs).2.1
      obtain ⟨_,_,hn,ht⟩ := hN₁ N hN
      exact (pse_restore D (by omega) (hA N (by omega)) hi (ht s (profileTimeInterval_subset hs))).1
    · rw [show P N = fun _ _ => 0 from ite_eq_right hN]
      refine ⟨integrable_zero _ _ _,?_⟩
      simpa [particleTransportDerivative,derivWithin_const] using pse_bare D hmix ha N (profileTimeInterval_subset hs)
  · intro ε hε
    obtain ⟨C₁,hC₁,H₁⟩ := cut_symbol_shell_error D hM ε hε
    obtain ⟨C₂,hC₂,H₂⟩ := herr ε hε
    refine ⟨C₁+C₂+C₃+1,by positivity,?_⟩
    filter_upwards [H₁,H₂,eventually_ge_atTop N₁,eventually_ge_atTop (1:ℕ)] with N H₁ H₂ hN hn
    intro s hs
    have hX := Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast hn) hε.le
    have h := add_le_add (add_le_add (H₁ s hs) (H₂ s hs))
      ((H₀ N hn s hs).2.trans (le_mul_of_one_le_right hC₃ hX))
    obtain ⟨hi,hb⟩ := ((hData N hN).2.2 s hs).2
    have ht := (hN₁ N hN).2.2.2 s (profileTimeInterval_subset hs)
    refine (pse_restore D hn (hA N hn) hi ht).2.trans ?_
    exact (add_le_add (hb.trans h) hX).trans_eq (by ring)

#print axioms pse_symbol_assemble

end RieszChaos.ProofsB
