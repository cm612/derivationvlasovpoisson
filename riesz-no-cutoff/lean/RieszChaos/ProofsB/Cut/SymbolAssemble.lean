module

public import RieszChaos.ProofsB.Cut.SymbolOuter
public import RieszChaos.ProofsB.Cut.SymbolShell
public import RieszChaos.ProofsB.Cut.SymbolSmall

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

def cut_symbol_at (T : ℝ) (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  let K := fun s => separatelyCentredKernel (vlasovMeasure f s) (symbolKernel 2 a s)
  ∃ P : (N : ℕ) → ConfigObservable N,
    (∀ N, Measurable (Function.uncurry (P N))) ∧
    (∀ N, TransportDifferentiable T (S N) (P N)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc 0 T → ∀ Z, |P N s Z| ≤ C) ∧
    (∀ N s, s ∈ Icc 0 T → MicroIntegrable T f (S N) (P N) K s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 T, microCoulombError T f (S N) (P N) K s ≤ C*(N:ℝ)^ε

set_option maxHeartbeats 740000 in
theorem cut_symbol_assemble (D : CutTrial) (hα : D.α = 2) (hr : D.row = scalesRowCoulomb)
    (hf : BaseProfile 2 D.T D.g) {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    (hF : ∀ N, D.F N = D.g) (hA : ∀ N, D.a N = a)
    {M : ℝ → (N : ℕ) → ConfigObservable N} (hM : cut_symbol_mid_data D M)
    {U : (N : ℕ) → ConfigObservable N} (hU : cut_symbol_small_data D U)
    (hO : cut_symbol_outer_data D) : cut_symbol_at D.T D.g a D.S := by
  unfold cut_symbol_at
  intro K
  have he (N : ℕ) : cut_symbol_full D N = K := by
    unfold cut_symbol_full K
    rw [hF,hA]
  have hbare (N : ℕ) (s : ℝ) (hs : s ∈ Icc 0 D.T) :
      Integrable (pairKernelAverage (N := N) (K s)) (productLaw D.g s N) := by
    have ht := profileTimeInterval_subset hs
    have hp := D.prob 1 le_rfl s ht
    rw [hF] at hp
    let _ := hp
    obtain ⟨hi,hj⟩ := cut_symbol_rows hf ha ht
    obtain ⟨hm,hk,_⟩ := cut_symbol_center (cut_symbol_symm a s) (cut_symbol_meas ha ht) hi hj
    exact cut_symbol_pair N hm hk
  let V := cut_coul_shell_correction M
  let A := fun N => cut_symbol_shell_kernel D N
  let B := fun N => cut_small D N
  let C := cut_symbol_outer D
  let b := cut_symbol_full D
  obtain ⟨C₃,hC₃,H₀⟩ := hO
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1
    (hU.regular.and ((cut_symbol_shell_sup D hM).and
      (eventually_ge_atTop (2:ℕ))))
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
    have ⟨⟨hUm,hUt,hRegular⟩,hVsup,hN₂⟩ := hN₁ N hN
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
      (cut_symbol_telescope D hα hr (show 1 ≤ N by omega)
        (by rw [hF]; exact hf) (by rw [hA]; exact ha) ht z w).symm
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
      unfold b at hi
      rwa [hF,he] at hi
    · rw [show P N = fun _ _ => 0 from ite_eq_right hN]
      refine ⟨integrable_zero _ _ _,?_⟩
      simpa [particleTransportDerivative,derivWithin_const] using hbare N s hs
  · intro ε hε
    obtain ⟨C₁,hC₁,H₁⟩ := cut_symbol_shell_error D hM ε hε
    obtain ⟨C₂,hC₂,H₂⟩ := hU.error ε hε
    refine ⟨C₁+C₂+C₃,by positivity,?_⟩
    filter_upwards [H₁,H₂,eventually_ge_atTop N₁,eventually_ge_atTop (1:ℕ)] with N H₁ H₂ hN hn
    intro s hs
    have hX := Real.one_le_rpow (show (1:ℝ) ≤ N by exact_mod_cast hn) hε.le
    have h := add_le_add (add_le_add (H₁ s hs) (H₂ s hs))
      ((H₀ N hn s hs).2.trans (le_mul_of_one_le_right hC₃ hX))
    rw [← he N,← hF N]
    exact (((hData N hN).2.2 s hs).2.2).trans (h.trans_eq (by ring))

end RieszChaos.ProofsB
