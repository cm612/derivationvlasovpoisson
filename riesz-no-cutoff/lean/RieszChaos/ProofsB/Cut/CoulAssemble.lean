module

public import RieszChaos.ProofsB.Cut.CoulSmallWitness
public import RieszChaos.ProofsB.Cut.CoulShellError
public import RieszChaos.ProofsB.Cut.CoulBare
public import RieszChaos.ProofsB.Cut.CoulOuter
public import RieszChaos.ProofsB.M3.Strong

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set RieszChaos.Proofs

def cut_coulomb_at (T : ℝ) (f : ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
    ∃ P : (N : ℕ) → ConfigObservable N,
      (∀ N, Measurable (Function.uncurry (P N))) ∧
      (∀ N, TransportDifferentiable T (S N) (P N)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ Icc 0 T → ∀ Z, |P N s Z| ≤ C) ∧
      (∀ N s, s ∈ Icc 0 T → MicroIntegrable T f (S N) (P N)
        (bKernel (linearisedKernel 2 f)) s) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ s ∈ Icc 0 T, microCoulombError T f (S N) (P N)
          (bKernel (linearisedKernel 2 f)) s ≤ C * (N : ℝ)^ε

set_option maxHeartbeats 650000 in
/-- The ordinary Coulomb correction is the sum of the clipped
microscopic primitive and the midpoint shell corrections. -/
theorem cut_coulomb_assemble (D : CutTrial) (hD : cut_is_score D)
    (hα : D.α = 2) (hr : D.row = scalesRowCoulomb)
    (h8a : cut_E8a) (h8b : cut_E8b) : cut_coulomb_at D.T D.g D.S := by
  let f := D.g
  let T := D.T
  let S := D.S
  let χ := D.χ
  have hf : StrongProfile 2 T f := hα ▸ hD.1
  have hS : ∀ N, IsRieszParticleFlow 2 (S N) := hα ▸ D.hS
  have hχ : SmoothCutoff χ := D.hχ
  obtain ⟨U,hU⟩ := cut_coul_small_witness D hD hα hr h8a h8b
  obtain ⟨Φ,hframe,N₀,hMid,hReg,_⟩ := mthree_mid_strong (α := 2)
    (by norm_num) (by norm_num) hf (Icc ((95:ℝ)/1000) (5457/10000))
    expScalesCoulomb shellMidScaleDataCoulomb (by
      intro z _
      norm_num [expScalesCoulomb,expScales]) χ hχ S hS
  let mid := fun z N => mthree_correction (N := N) N₀ shellMidScaleDataCoulomb.delta 2 T f
    Φ χ (expScalesCoulomb z)
  let V := cut_coul_shell_correction mid
  let A := cut_coul_shell_kernel f χ
  let B := cut_coul_small_source f χ
  let C := fun N => bKernel (regularisedLinearisedKernel 2 χ (cut_coul_shell_top_at N) f)
  let b := bKernel (linearisedKernel 2 f)
  obtain ⟨R₀,hR₀,hOuter⟩ := cut_coul_outer_first hf.toBaseProfile hχ
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1
    (hU.regular.and ((cut_coul_shell_sup hMid).and (eventually_ge_atTop (2:ℕ))))
  let P : (N : ℕ) → ConfigObservable N := fun N =>
    if N₁ ≤ N then (fun s Z => V N s Z + U N s Z) else (fun _ _ => 0)
  have hData (N : ℕ) (hN : N₁ ≤ N) : Measurable (Function.uncurry (P N)) ∧
      TransportDifferentiable T (S N) (P N) ∧
      ∀ s ∈ Icc 0 T, (∀ Z, |P N s Z| ≤ 3) ∧ MicroIntegrable T f (S N) (P N) b s ∧
        microCoulombError T f (S N) (P N) b s ≤
          microCoulombError T f (S N) (V N) (A N) s +
          microCoulombError T f (S N) (U N) (B N) s + R₀*Real.sqrt 2 := by
    have ⟨⟨hUm,hUt,hRegular⟩,hVsup,hN₂⟩ := hN₁ N hN
    obtain ⟨hVm,hVt,_,_,hVI⟩ := cut_coul_shell_transport hf.toBaseProfile hMid hReg hN₂
    have hPE : P N = fun s Z => V N s Z + U N s Z := ite_eq_left hN
    rw [hPE]
    refine ⟨hVm.add hUm,cut_coul_transport_add hVt hUt,?_⟩
    intro s hs
    have hs' := profileTimeInterval_subset hs
    obtain ⟨hUSup,hUI⟩ := hRegular s hs
    have hae := indg_ae_collisionFree hf.toBaseProfile hs' N
    obtain ⟨hUV,hUVe⟩ := cut_coul_micro_add hs' hae hVt hUt (hVI s hs) hUI
    obtain ⟨hR,hR₁,hRInv⟩ := cut_coul_shell_outer_scale (show 1 ≤ N by omega)
    obtain ⟨hCI,hCN⟩ := hOuter _ hR hR₁ s hs' N
    have htd₀ : TransportDifferentiable T (S N) (fun _ _ => 0) :=
      (zero_boundedTransportCorrection T (S N)).transport
    have hder₀ (Z : Config N) : particleTransportDerivative T (S N) (fun _ _ => 0) s Z = 0 := by
      unfold particleTransportDerivative
      simp
    have hCmic : MicroIntegrable T f (S N) (fun _ _ => 0) (C N) s := by
      refine ⟨integrable_zero _ _ _,?_⟩
      simp only [hder₀,zero_add]
      exact hCI
    have hCerror : microCoulombError T f (S N) (fun _ _ => 0) (C N) s ≤ R₀*Real.sqrt 2 := by
      have hθ : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
      unfold microCoulombError
      simp only [hder₀,zero_add,show configL1Norm f s (fun _ : Config N => 0) = 0 by simp [configL1Norm],mul_zero]
      calc
        _ ≤ (N:ℝ)^(-coulombOmega) * (R₀ * cut_coul_shell_top_at N ^ (-(1:ℝ)/2)) :=
          mul_le_mul_of_nonneg_left hCN (Real.rpow_nonneg hθ.le _)
        _ ≤ (N:ℝ)^(-coulombOmega) * (R₀ * (Real.sqrt 2 * (N:ℝ)^coulombOmega)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRInv hR₀) (Real.rpow_nonneg hθ.le _)
        _ = _ := by
          rw [show (N:ℝ)^(-coulombOmega) * (R₀ * (Real.sqrt 2 * (N:ℝ)^coulombOmega)) =
            R₀ * Real.sqrt 2 * ((N:ℝ)^(-coulombOmega) * (N:ℝ)^coulombOmega) by ring,
            ← Real.rpow_add hθ,neg_add_cancel,Real.rpow_zero,mul_one]
    obtain ⟨hM,hErr⟩ := cut_coul_micro_add hs' hae (cut_coul_transport_add hVt hUt) htd₀ hUV hCmic
    have heq (z w : Phase) : A N s z w + B N s z w + C N s z w = b s z w :=
      (cut_coul_shell_source hf.toBaseProfile hχ hs' (show 1 ≤ N by omega) z w).symm
    have hK : (fun z w => A N s z w + B N s z w + C N s z w) = b s := funext fun z => funext (heq z)
    simp only [add_zero] at hM hErr
    refine ⟨fun Z => (abs_add_le _ _).trans (by linarith [hVsup s hs Z,hUSup Z]), ?_,?_⟩
    · exact indg_microIntegrable_congr heq hM
    · unfold microCoulombError at hErr ⊢
      dsimp only at hErr
      rw [hK] at hErr
      exact hErr.trans (add_le_add hUVe hCerror)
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
      exact (zero_boundedTransportCorrection T (S N)).transport
  · intro N s hs Z
    by_cases hN : N₁ ≤ N
    · exact ((hData N hN).2.2 s hs).1 Z
    · simp [P,hN]
  · intro N s hs
    by_cases hN : N₁ ≤ N
    · exact ((hData N hN).2.2 s hs).2.1
    · rw [show P N = fun _ _ => 0 from ite_eq_right hN]
      let _ : IsProbabilityMeasure (vlasovMeasure f s) :=
        hframe.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hf.toBaseProfile)
          (profileTimeInterval_subset hs)
      refine ⟨integrable_zero _ _ _,?_⟩
      simpa [particleTransportDerivative,derivWithin_const] using
        cut_coul_bare_integrable hf.toBaseProfile (show IsRieszExponent 2 by constructor <;> norm_num)
          (profileTimeInterval_subset hs) N
  · intro ε hε
    obtain ⟨C₁,hC₁,H₁⟩ := cut_coul_shell_error hf.toBaseProfile hMid ε hε
    obtain ⟨C₂,hC₂,H₂⟩ := hU.error ε hε
    refine ⟨C₁+C₂+R₀*Real.sqrt 2,by positivity,?_⟩
    filter_upwards [H₁,H₂,eventually_ge_atTop N₁,eventually_ge_atTop (1:ℕ)] with N H₁ H₂ hN hN₀
    intro s hs
    have hp : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hN₀) hε.le
    have h := add_le_add (add_le_add (H₁ s hs) (H₂ s hs))
      (le_mul_of_one_le_right (show 0 ≤ R₀*Real.sqrt 2 by positivity) hp)
    exact (((hData N hN).2.2 s hs).2.2).trans (h.trans_eq (by ring))

end RieszChaos.ProofsB
