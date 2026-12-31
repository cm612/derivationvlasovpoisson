module

public import RieszChaos.ProofsB.CutBIII.PB.DerivBound
public import RieszChaos.ProofsB.S10.Corrected.Commutation

/-!
# Differentiation of `integralUpdate` in a real parameter

Generic one-sided parameter differentiation under the nested interval
integrals of `integralUpdate`, with a uniform bound on the parameter
derivative.  The parameter set is an arbitrary convex `S`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

lemma m1_hasDerivWithinAt_integralUpdate_param
    {rhs : ℝ → ℝ → Pos} {S : Set ℝ} (hS : Convex ℝ S)
    {σ r H : ℝ} (hσ : σ ∈ S) (hr0 : 0 ≤ r) (hrH : r ≤ H) (hH0 : 0 ≤ H)
    (hderiv : ∀ q ∈ Set.Icc (0 : ℝ) H, ∀ τ ∈ S,
      HasDerivWithinAt (fun τ' => rhs τ' q)
        (derivWithin (fun τ' => rhs τ' q) S τ) S τ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbound : ∀ q ∈ Set.Icc (0 : ℝ) H, ∀ τ ∈ S,
      ‖derivWithin (fun τ' => rhs τ' q) S τ‖ ≤ B)
    (hcont : ∀ τ ∈ S, ContinuousOn (rhs τ) (Set.Icc (0 : ℝ) H))
    (z0 : Phase) :
    HasDerivWithinAt (fun τ => integralUpdate (rhs τ) z0 r)
      (integralUpdate (fun q => derivWithin (fun τ' => rhs τ' q) S σ) 0 r) S σ := by
  let d : ℝ → ℝ → Pos := fun τ q => derivWithin (fun τ' => rhs τ' q) S τ
  -- Derivative of the inner primitive, with arbitrary upper endpoint `q`.
  have hInt_deriv : ∀ q ∈ Set.Icc (0 : ℝ) H, ∀ τ ∈ S,
      HasDerivWithinAt (fun τ' => ∫ p in (0 : ℝ)..q, rhs τ' p)
        (∫ p in (0 : ℝ)..q, d τ p) S τ := by
    intro q hq τ hτ
    have hq0 : 0 ≤ q := hq.1
    have hqh : q ≤ H := hq.2
    refine hasDerivWithinAt_intervalIntegral (S := S) hS hτ
      (g := fun τ' p => rhs τ' p) (g' := fun τ' p => d τ' p)
      ?_ (M := fun _ : ℝ => B) (intervalIntegrable_const) ?_ ?_ ?_ ?_
    · intro p hp τ' hτ'
      rw [Set.uIoc_of_le hq0] at hp
      exact hderiv p ⟨hp.1.le, le_trans hp.2 hqh⟩ τ' hτ'
    · intro p hp τ' hτ'
      rw [Set.uIoc_of_le hq0] at hp
      exact hbound p ⟨hp.1.le, le_trans hp.2 hqh⟩ τ' hτ'
    · filter_upwards [self_mem_nhdsWithin] with τ' hτ'
      have hc : ContinuousOn (rhs τ') (Set.Ioc (0 : ℝ) q) :=
        ((hcont τ' hτ'.1).mono (Set.Icc_subset_Icc_right hqh)).mono
          Set.Ioc_subset_Icc_self
      simpa [Set.uIoc_of_le hq0] using
        (hc.aestronglyMeasurable measurableSet_Ioc)
    · filter_upwards [self_mem_nhdsWithin] with τ' hτ'
      exact ((hcont τ' hτ'.1).mono (Set.Icc_subset_Icc_right hqh)).intervalIntegrable_of_Icc hq0
    · exact ((hcont τ hτ).mono (Set.Icc_subset_Icc_right hqh)).intervalIntegrable_of_Icc hq0
  -- Derivative of the velocity component.
  have hvel_int : HasDerivWithinAt (fun τ => ∫ q in (0 : ℝ)..r, rhs τ q)
      (∫ q in (0 : ℝ)..r, d σ q) S σ :=
    hInt_deriv r ⟨hr0, hrH⟩ σ hσ
  have hvel : HasDerivWithinAt
      (fun τ => velocity z0 + ∫ q in (0 : ℝ)..r, rhs τ q)
      (∫ q in (0 : ℝ)..r, d σ q) S σ := by
    simpa using hvel_int.const_add (velocity z0)
  -- Derivative of the velocity primitive as a function of the upper limit.
  let G : ℝ → ℝ → Pos := fun τ q => velocity z0 + ∫ p in (0 : ℝ)..q, rhs τ p
  let G' : ℝ → ℝ → Pos := fun τ q => ∫ p in (0 : ℝ)..q, d τ p
  have hGderiv : ∀ q ∈ Set.uIoc (0 : ℝ) r, ∀ τ ∈ S,
      HasDerivWithinAt (fun τ' => G τ' q) (G' τ q) S τ := by
    intro q hq τ hτ
    rw [Set.uIoc_of_le hr0] at hq
    have hqI : q ∈ Set.Icc (0 : ℝ) H := ⟨hq.1.le, le_trans hq.2 hrH⟩
    have h := hInt_deriv q hqI τ hτ
    simpa [G, G'] using h.const_add (velocity z0)
  have hG'_bound : ∀ q ∈ Set.uIoc (0 : ℝ) r, ∀ τ ∈ S, ‖G' τ q‖ ≤ B * H := by
    intro q hq τ hτ
    rw [Set.uIoc_of_le hr0] at hq
    have hq0 : 0 ≤ q := hq.1.le
    have hqH : q ≤ H := le_trans hq.2 hrH
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := q) (C := B) (f := fun p => d τ p) ?_
    · rw [sub_zero, abs_of_nonneg hq0] at h
      calc ‖G' τ q‖ ≤ B * q := h
        _ ≤ B * H := mul_le_mul_of_nonneg_left hqH hB0
    · intro p hp
      rw [Set.uIoc_of_le hq0] at hp
      exact hbound p ⟨hp.1.le, le_trans hp.2 hqH⟩ τ hτ
  have hGcont : ∀ τ ∈ S, ContinuousOn (G τ) (Set.Icc (0 : ℝ) r) := by
    intro τ hτ
    have hIU := continuousOn_integralUpdate (rhs τ) z0 hH0 (hcont τ hτ)
    have hvelcont : ContinuousOn (fun q : ℝ => velocity z0 + ∫ p in (0 : ℝ)..q, rhs τ p)
        (Set.Icc (0 : ℝ) H) :=
      (continuous_snd.comp_continuousOn hIU).congr (fun q _ => by
        simp [integralUpdate, velocity])
    exact hvelcont.mono (Set.Icc_subset_Icc_right hrH)
  -- Outer integral derivative.
  have hpos_int : HasDerivWithinAt (fun τ => ∫ q in (0 : ℝ)..r, G τ q)
      (∫ q in (0 : ℝ)..r, G' σ q) S σ := by
    refine hasDerivWithinAt_intervalIntegral (S := S) hS hσ
      (g := G) (g' := G') ?_ (M := fun _ : ℝ => B * H)
      (intervalIntegrable_const) ?_ ?_ ?_ ?_
    · intro q hq τ hτ
      exact hGderiv q hq τ hτ
    · intro q hq τ hτ
      exact hG'_bound q hq τ hτ
    · filter_upwards [self_mem_nhdsWithin] with τ' hτ'
      have hc : ContinuousOn (G τ') (Set.Ioc (0 : ℝ) r) :=
        (hGcont τ' hτ'.1).mono Set.Ioc_subset_Icc_self
      simpa [Set.uIoc_of_le hr0] using
        (hc.aestronglyMeasurable measurableSet_Ioc)
    · filter_upwards [self_mem_nhdsWithin] with τ' hτ'
      exact (hGcont τ' hτ'.1).intervalIntegrable_of_Icc hr0
    · exact (hGcont σ hσ).intervalIntegrable_of_Icc hr0
  have hpos : HasDerivWithinAt
      (fun τ => position z0 + ∫ q in (0 : ℝ)..r, G τ q)
      (∫ q in (0 : ℝ)..r, G' σ q) S σ := by
    simpa using hpos_int.const_add (position z0)
  have hpair := hpos.prodMk hvel
  have hfun : (fun τ => integralUpdate (rhs τ) z0 r) =
      fun τ => (position z0 + ∫ q in (0 : ℝ)..r, G τ q,
        velocity z0 + ∫ q in (0 : ℝ)..r, rhs τ q) := by
    funext τ
    simp [integralUpdate, G, position, velocity]
  have hderiv_eq : integralUpdate (fun q => d σ q) 0 r =
      (∫ q in (0 : ℝ)..r, G' σ q, ∫ q in (0 : ℝ)..r, d σ q) := by
    simp [integralUpdate, G', d, position, velocity]
  rw [hfun, hderiv_eq]
  exact hpair

end RieszChaos.ProofsB.CutBIII.PB
