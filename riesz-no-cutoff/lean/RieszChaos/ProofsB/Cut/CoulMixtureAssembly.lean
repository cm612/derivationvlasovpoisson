module

public import RieszChaos.ProofsB.Cut.CoulCases
public import RieszChaos.ProofsB.Cut.CoulMixtureShell
public import RieszChaos.ProofsB.Cut.CoulMixtureKernel

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

structure cut_coul_mixture_small_data (D : CutTrial) (P : (N : ℕ) → ConfigObservable N) : Prop where
  regular : ∀ᶠ N : ℕ in atTop,
    Measurable (Function.uncurry (P N)) ∧ TransportDifferentiable D.T (D.S N) (P N) ∧
    ∀ s ∈ Icc 0 D.T, (∀ Z, |P N s Z| ≤ 2) ∧
      MicroIntegrable D.T (D.F N) (D.S N) (P N) (cut_coul_small_source (D.F N) D.χ N) s
  error : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Icc 0 D.T, microCoulombError D.T (D.F N) (D.S N) (P N)
      (cut_coul_small_source (D.F N) D.χ N) s ≤ C * (N:ℝ)^ε

noncomputable def cut_coul_mixture_outer (D : CutTrial) (N : ℕ) :=
  bKernel (regularisedLinearisedKernel 2 D.χ (cut_coul_shell_top_at N) (D.F N))

def cut_coul_mixture_outer_data (D : CutTrial) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ s ∈ Icc 0 D.T,
    MicroIntegrable D.T (D.F N) (D.S N) (fun _ _ => 0) (cut_coul_mixture_outer D N) s ∧
      microCoulombError D.T (D.F N) (D.S N) (fun _ _ => 0)
        (cut_coul_mixture_outer D N) s ≤ C*(N:ℝ)^ε

set_option maxHeartbeats 720000 in
theorem cut_coul_mixture_assemble (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {M : ℝ → (N : ℕ) → ConfigObservable N} (hM : cut_coul_mixture_midpoint_data D M)
    {U : (N : ℕ) → ConfigObservable N} (hU : cut_coul_mixture_small_data D U)
    (hO : cut_coul_mixture_outer_data D)
    (hbare : ∀ N s, s ∈ Icc 0 D.T →
      Integrable (pairKernelAverage (N := N) (bKernel (linearisedKernel 2 (D.F N)) s))
        (productLaw (D.F N) s N)) :
    cut_coulomb_family_at D.T D.F D.S := by
  let V := cut_coul_shell_correction M
  let A := fun N => cut_coul_shell_kernel (D.F N) D.χ N
  let B := fun N => cut_coul_small_source (D.F N) D.χ N
  let C := cut_coul_mixture_outer D
  let b := fun N => bKernel (linearisedKernel 2 (D.F N))
  obtain ⟨_,_,H₀⟩ := hO 1 one_pos
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1
    (hU.regular.and ((cut_coul_mixture_shell_sup D hM).and
      ((eventually_ge_atTop (2:ℕ)).and H₀)))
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
    have ⟨⟨hUm,hUt,hRegular⟩,hVsup,hN₂,hOuter⟩ := hN₁ N hN
    obtain ⟨hVm,hVt,hVI⟩ := cut_coul_mixture_shell_transport D hM hN₂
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
      (cut_coul_shell_telescope_of_integrable
        (cut_coul_mix_spatial_integrable D hm N s ht) D.hχ (show 1 ≤ N by omega) z w).symm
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
    · exact ((hData N hN).2.2 s hs).2.1
    · rw [show P N = fun _ _ => 0 from ite_eq_right hN]
      refine ⟨integrable_zero _ _ _,?_⟩
      simpa [particleTransportDerivative,derivWithin_const] using hbare N s hs
  · intro ε hε
    obtain ⟨C₁,hC₁,H₁⟩ := cut_coul_mixture_shell_error D hM ε hε
    obtain ⟨C₂,hC₂,H₂⟩ := hU.error ε hε
    obtain ⟨C₃,hC₃,H₃⟩ := hO ε hε
    refine ⟨C₁+C₂+C₃,by positivity,?_⟩
    filter_upwards [H₁,H₂,H₃,eventually_ge_atTop N₁] with N H₁ H₂ H₃ hN
    intro s hs
    have h := add_le_add (add_le_add (H₁ s hs) (H₂ s hs)) (H₃ s hs).2
    exact (((hData N hN).2.2 s hs).2.2).trans (h.trans_eq (by ring))

end RieszChaos.ProofsB
