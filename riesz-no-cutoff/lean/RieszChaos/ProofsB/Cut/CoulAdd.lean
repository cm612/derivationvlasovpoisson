module

public import RieszChaos.ProofsB.IndGClos

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter

theorem cut_coul_first_add {N : ℕ} {f : ℝ → Phase → ℝ} {s : ℝ} {P Q : Config N → ℝ}
    (hP : Integrable P (productLaw f s N)) (hQ : Integrable Q (productLaw f s N)) :
    configL1Norm f s (fun Z => P Z + Q Z) ≤ configL1Norm f s P + configL1Norm f s Q := by
  unfold configL1Norm
  calc
    _ ≤ ∫ Z, |P Z| + |Q Z| ∂productLaw f s N := integral_mono (hP.add hQ).abs
      (hP.abs.add hQ.abs) fun Z => abs_add_le _ _
    _ = _ := integral_add hP.abs hQ.abs

theorem cut_coul_transport_add {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N}
    {P Q : ConfigObservable N} (hP : TransportDifferentiable T S P)
    (hQ : TransportDifferentiable T S Q) :
    TransportDifferentiable T S (fun r Z => P r Z + Q r Z) := by
  intro s hs Z hZ
  exact (hP s hs Z hZ).add (hQ s hs Z hZ)

theorem cut_coul_deriv_add {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N}
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {Z : Config N} (hZ : IsCollisionFree Z)
    {P Q : ConfigObservable N} (hP : TransportDifferentiable T S P)
    (hQ : TransportDifferentiable T S Q) :
    particleTransportDerivative T S (fun r z => P r z + Q r z) s Z =
      particleTransportDerivative T S P s Z + particleTransportDerivative T S Q s Z := by
  unfold particleTransportDerivative
  exact derivWithin_add (hP s hs Z hZ) (hQ s hs Z hZ)

theorem cut_coul_micro_add {N : ℕ} {T s : ℝ} {f : ℝ → Phase → ℝ}
    {S : ℝ → Config N → Config N} {P Q : ConfigObservable N}
    {A B : ℝ → Phase → Phase → ℝ} (hs : s ∈ profileTimeInterval T)
    (hae : ∀ᵐ Z ∂(productLaw f s N), IsCollisionFree Z)
    (hP : TransportDifferentiable T S P) (hQ : TransportDifferentiable T S Q)
    (hMA : MicroIntegrable T f S P A s) (hMB : MicroIntegrable T f S Q B s) :
    MicroIntegrable T f S (fun r Z => P r Z + Q r Z)
      (fun r z w => A r z w + B r z w) s ∧
      microCoulombError T f S (fun r Z => P r Z + Q r Z)
        (fun r z w => A r z w + B r z w) s ≤
        microCoulombError T f S P A s + microCoulombError T f S Q B s := by
  let F := fun Z => particleTransportDerivative T S P s Z + pairKernelAverage (A s) Z
  let G := fun Z => particleTransportDerivative T S Q s Z + pairKernelAverage (B s) Z
  let U := fun Z => particleTransportDerivative T S (fun r Z => P r Z + Q r Z) s Z +
    pairKernelAverage (fun z w => A s z w + B s z w) Z
  have he : (fun Z => F Z + G Z) =ᵐ[productLaw f s N] U := by
    filter_upwards [hae] with Z hZ
    dsimp [F,G,U]
    rw [cut_coul_deriv_add hs hZ hP hQ,indg_pairAvg_add]
    ring
  have hF : Integrable F (productLaw f s N) := hMA.2
  have hG : Integrable G (productLaw f s N) := hMB.2
  refine ⟨⟨hMA.1.add hMB.1, (hF.add hG).congr he⟩,?_⟩
  have hiU : configL1Norm f s U ≤ configL1Norm f s F + configL1Norm f s G := by
    have heq : configL1Norm f s U = configL1Norm f s (fun Z => F Z + G Z) :=
      integral_congr_ae (he.symm.mono fun Z hZ => congrArg abs hZ)
    rw [heq]
    exact cut_coul_first_add hF hG
  have hsum := cut_coul_first_add hMA.1 hMB.1
  unfold microCoulombError
  change (N:ℝ)^coulombOmega * configL1Norm f s (fun Z => P s Z + Q s Z) +
    (N:ℝ)^(-coulombOmega) * configL1Norm f s U ≤ _
  calc
    _ ≤ (N:ℝ)^coulombOmega * (configL1Norm f s (P s) + configL1Norm f s (Q s)) +
          (N:ℝ)^(-coulombOmega) * (configL1Norm f s F + configL1Norm f s G) :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (mul_le_mul_of_nonneg_left hiU (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    _ = _ := by dsimp [F,G]; ring

end RieszChaos.ProofsB
