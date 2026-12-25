module

public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section9.Proofs.LngBForce

/-! # Part F, Section 9: the integrated velocity error on a long block (L10020–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open MeasureTheory Set

theorem lngB_velocity_integral {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    let g := fun v => charge N • ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1) - ChaosF.E f (D.t₀ + v) (D.bar v j).1
    IntervalIntegrable g volume 0 u ∧ ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ ∫ v in (0 : ℝ)..u, ‖g v‖ := by
  intro g
  have hsub : Icc 0 u ⊆ Icc 0 D.tf := Icc_subset_Icc_right hu.2
  have hforce : ContinuousOn (fun v => charge N • ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ v j).1 - (D.γ v i).1)) (Icc 0 D.tf) :=
    (continuousOn_finsetSum _ fun i hi => lngB_force_cont D hD hN j i
      (Finset.ne_of_mem_erase hi).symm).const_smul (charge N)
  have hx : ContinuousOn (fun v => (D.bar v j).1) (Icc 0 D.tf) := fun v hv =>
    ((lngB_bar_deriv D hD hpad j hv).continuousAt.continuousWithinAt).fst
  have hg : ContinuousOn g (Icc 0 D.tf) := hforce.sub (lngB_field_cont D hD hf hpad _ hx)
  have hi : IntervalIntegrable g volume 0 u := (hg.mono hsub).intervalIntegrable_of_Icc hu.1
  let V := fun v => (D.γ v j).2 - (D.bar v j).2
  have hV (v : ℝ) (hv : v ∈ Icc 0 u) : HasDerivWithinAt V (g v) (Icc 0 u) v := by
    have hvD := hsub hv
    have hphys := (hD.system.velocity j (Finset.mem_univ j) v hvD).mono hsub
    have href : HasDerivAt (fun x => (D.bar x j).2) (ChaosF.E f (D.t₀ + v) (D.bar v j).1) v :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v
        (lngB_bar_deriv D hD hpad j hvD)
    simp only [Pi.zero_apply, add_zero] at hphys
    exact hphys.sub href.hasDerivWithinAt
  have hcont : ContinuousOn V (Icc 0 u) := fun v hv => (hV v hv).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont
    (fun v hv => (hV v (Ioo_subset_Icc_self hv)).hasDerivAt (Icc_mem_nhds hv.1 hv.2)) hi
  have heq : (∫ v in (0 : ℝ)..u, g v) = (D.γ u j).2 - (D.bar u j).2 := by
    simpa only [V, lngB_bar_zero D hD hpad j, sub_self, sub_zero] using hFTC
  refine ⟨hi, ?_⟩
  rw [← heq]
  exact intervalIntegral.norm_integral_le_integral_norm hu.1

#print axioms lngB_velocity_integral

end ChaosF.Proofs
