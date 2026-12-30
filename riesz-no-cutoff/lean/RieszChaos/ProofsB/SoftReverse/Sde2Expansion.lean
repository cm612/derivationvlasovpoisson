module

public import RieszChaos.ProofsB.SoftReverse.SdeLog

/-! # Item (4)-(5): the path expansion `sde2_expansion` (prefix `sde2_`)

Assembly of the three path identities into the expansion for `t ∈ [0,T]`:
* `sde_loglik` (proved, item (3)): the path log-likelihood ratio is `∫_0^t A_s ds`;
* the second-order identity `sde_identity` (item (2)), taken as the hypothesis `hid`;
* the trace identity `sde_trace` (item (4)), taken as the hypothesis `htr`.
The integrability of the integrands is also a hypothesis (`hIA`, `hIB`, `hIC`, `hIE`, `hII`).
Note that `P_{t,t} = 0` (`O.P_diag`) kills the first term of `hid`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- **Item (4)-(5) assembly.** The expansion of the path log-likelihood ratio, for `t ∈ [0,T]`,
given the identity `hid` (item (2)) and the trace identity `htr` (item (4)). -/
theorem sde2_expansion {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S) (hN : 2 ≤ N)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T)
    (hid : pairKernelAverage (O.P t t) (sdeξ Φ S t Z) - pairKernelAverage (O.P 0 t) Z
      = ∫ s in (0 : ℝ)..t, (-pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
          - ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)
          + sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) (sdeξ Φ S s Z)))
    (htr : ∫ s in (0 : ℝ)..t, ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z'
        ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0) = RieszChaos.m (A_t_R O.U t))
    (hIA : IntervalIntegrable (fun s => -pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
        + (N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ)
      volume 0 t)
    (hIB : IntervalIntegrable (fun s => -pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
        - ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)
        + sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) (sdeξ Φ S s Z)) volume 0 t)
    (hIC : IntervalIntegrable (fun s => ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z'
        ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)) volume 0 t)
    (hIE : IntervalIntegrable (fun s => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
        (O.P s t) (sdeξ Φ S s Z)) volume 0 t)
    (hII : IntervalIntegrable (fun s => (N : ℝ)⁻¹ * ∑ i : Fin N,
        ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ)
      volume 0 t) :
    pathLogRatio S g (g 0) t Z - pairKernelAverage (fun z w => -O.P 0 t z w) Z
        - RieszChaos.m (A_t_R O.U t)
      = -(∫ s in (0 : ℝ)..t, sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
          (sdeξ Φ S s Z))
        + ∫ s in (0 : ℝ)..t, (N : ℝ)⁻¹ * ∑ i : Fin N,
          ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ := by
  have hN1 : 1 ≤ N := by omega
  have hL := sde_loglik hD hS hN Z ht
  -- the diagonal term of the identity vanishes
  have hP0 : pairKernelAverage (O.P t t) (sdeξ Φ S t Z) = 0 := by
    have h0 : O.P t t = fun _ _ => 0 := funext fun a => funext fun b => O.P_diag t ht a b
    rw [h0]
    simp [pairKernelAverage]
  -- the kernel `-P` in the statement
  have hneg : pairKernelAverage (fun a b => -O.P 0 t a b) Z = -pairKernelAverage (O.P 0 t) Z := by
    have key : ∀ i j : Fin N, (if i < j then -O.P 0 t (Z i) (Z j) else 0)
        = -(if i < j then O.P 0 t (Z i) (Z j) else 0) := by
      intro i j
      split_ifs <;> simp
    unfold pairKernelAverage
    simp only [key, Finset.sum_neg_distrib, mul_neg]
  -- name the four integrands (`A` loglik, `B` identity, `C` trace, `E` error, `I` inner)
  set A : ℝ → ℝ := fun s => -pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
      + (N : ℝ)⁻¹ * ∑ i : Fin N,
        ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ
    with hAdef
  set B : ℝ → ℝ := fun s => -pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
      - ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)
      + sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) (sdeξ Φ S s Z)
    with hBdef
  set C : ℝ → ℝ := fun s => ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z'
      ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0) with hCdef
  set E : ℝ → ℝ := fun s => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t)
      (sdeξ Φ S s Z) with hEdef
  set I : ℝ → ℝ := fun s => (N : ℝ)⁻¹ * ∑ i : Fin N,
      ⟪velocityScore g s (S s Z i), regularisedRieszField 2 χ d g s (position (S s Z i))⟫_ℝ
    with hIdef
  have hEgoal : intervalIntegral (fun s => sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
      (O.P s t) (sdeξ Φ S s Z)) 0 t volume = intervalIntegral E 0 t volume := by
    rw [hEdef]
  clear_value A B C E I
  -- the identity gives `-pairKernelAverage (P 0 t) Z = ∫ B`
  have hB' : -pairKernelAverage (O.P 0 t) Z = intervalIntegral B 0 t volume := by
    rw [hP0, zero_sub] at hid
    linarith
  -- pointwise: A - B - C = I - E
  have hpt : intervalIntegral (fun s => A s - B s - C s) 0 t volume
      = intervalIntegral (fun s => I s - E s) 0 t volume :=
    intervalIntegral.integral_congr (fun s _ => by simp only [hAdef, hBdef, hCdef, hEdef, hIdef]; ring)
  have h1 : intervalIntegral (fun s => A s - B s) 0 t volume
      = intervalIntegral A 0 t volume - intervalIntegral B 0 t volume :=
    intervalIntegral.integral_sub hIA hIB
  have h2 : intervalIntegral (fun s => A s - B s - C s) 0 t volume
      = intervalIntegral (fun s => A s - B s) 0 t volume - intervalIntegral C 0 t volume :=
    intervalIntegral.integral_sub (hIA.sub hIB) hIC
  have h3 : intervalIntegral (fun s => I s - E s) 0 t volume
      = intervalIntegral I 0 t volume - intervalIntegral E 0 t volume :=
    intervalIntegral.integral_sub hII hIE
  -- assemble
  have key : intervalIntegral A 0 t volume - -pairKernelAverage (O.P 0 t) Z
      - intervalIntegral C 0 t volume = intervalIntegral I 0 t volume - intervalIntegral E 0 t volume := by
    linarith [hB', hpt, h1, h2, h3]
  rw [hL, hneg, ← htr, key]
  simp only [hEdef, hIdef]
  ring

end RieszChaos.ProofsB
