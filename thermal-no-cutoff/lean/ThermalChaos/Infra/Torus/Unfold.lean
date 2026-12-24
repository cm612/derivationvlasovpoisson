module

public import ThermalChaos.Infra.GreenDefs
public import ThermalChaos.Infra.Torus.Periodize
public import ThermalChaos.Infra.Torus.Identity

/-!
# Periodisation over `ℤ³` and the unfolding identity (GB4)

`per` is the blueprint definition of `harness/blueprint/lean/GreenProofs.lean` (periodisation over `Fin 3 → ℤ`);
it is defined here because the blueprint file is not part of the library.  `gbu_per_eq_periodize` identifies it with
Part E `Torus.periodize` (sum over the lattice subgroup `latticeSub`, Part C `Torus/Periodize.lean`) through the injective
map `k ↦ intVec k` (`Function.Injective.tsum_eq`).  GB4 is then Part C `Torus.periodize_integral` with the periodic
factor `φ` (proof: `unitCell_fundamental.setIntegral_eq` with `centeredCell`, `periodize_centered`).
-/

@[expose] public section

namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set

/-- Periodisation over `ℤ³` (Part C `Torus.periodize`, there over `latticeSub`).  Junk value: `tsum` is `0` when
not summable, so every statement using `per` assumes that `f` is supported in a ball of radius `< 1/2` (at most one
non-zero term, locally finite sum); GB4 has the explicit hypothesis, `Mfun`/`periodised` are only used with `a < 1/16`. -/
noncomputable def per (f : Pos → ℝ) (x : Pos) : ℝ := ∑' k : Fin 3 → ℤ, f (x - intVec k)

theorem intVec_mem (k : Fin 3 → ℤ) : intVec k ∈ latticeSub := fun i => ⟨k i, by simp [intVec]⟩

/-- `per` is Part E `Torus.periodize`: reindexing the tsum over `ℤ³` by the injective map `k ↦ intVec k`. -/
theorem gbu_per_eq_periodize (f : Pos → ℝ) (x : Pos) : per f x = Torus.periodize f x := by
  let g : (Fin 3 → ℤ) → latticeSub := fun k => ⟨intVec k, intVec_mem k⟩
  have hinj : Function.Injective g := by
    intro k k' h
    have h' : intVec k = intVec k' := congrArg Subtype.val h
    funext i
    have hi := congrArg (fun z : Pos => z i) h'
    simp only [intVec, PiLp.toLp_apply] at hi
    exact_mod_cast hi
  have hsupp : Function.support (fun n : latticeSub => f (x - (n : Pos))) ⊆ Set.range g := by
    intro n _
    have hn : ∀ i, ∃ m : ℤ, (n : Pos) i = m := n.2
    choose k hk using hn
    refine ⟨k, Subtype.ext ?_⟩
    ext i
    simp [g, intVec, hk i]
  exact hinj.tsum_eq hsupp

/-- GB4. Unfolding a periodisation against a periodic factor.  Copy Part C `Torus/Periodize.lean`
`periodize_integral` (which is the case `φ = 1`; its proof is `unitCell_fundamental.setIntegral_eq` with
`centeredCell`).  `f` supported in the ball of radius `1/4`. -/
theorem gb_per_unfold {f φ : Pos → ℝ} (hf : ∀ y, 1/4 < ‖y‖ → f y = 0) (hfi : Integrable f)
    (hφ : Periodic φ) (hφc : Continuous φ) :
    ∫ x in cell, per f x * φ x = ∫ x, f x * φ x := by
  simp only [gbu_per_eq_periodize]
  have hpF : ∀ (n : latticeSub) (x : Pos),
      (fun z => Torus.periodize f z * φ z) (n +ᵥ x) = (fun z => Torus.periodize f z * φ z) x := by
    intro n x
    have h1 : Torus.periodize f ((n : Pos) + x) = Torus.periodize f x := by
      rw [add_comm]; exact Torus.periodize_periodic f x n n.2
    have h2 : φ ((n : Pos) + x) = φ x := by
      rw [add_comm]; exact hφ x n n.2
    change Torus.periodize f ((n : Pos) + x) * φ ((n : Pos) + x) = Torus.periodize f x * φ x
    rw [h1, h2]
  calc ∫ x in cell, Torus.periodize f x * φ x
      = ∫ x in Torus.centeredCell, Torus.periodize f x * φ x :=
        Torus.unitCell_fundamental.setIntegral_eq Torus.centeredCell_fundamental hpF
    _ = ∫ x in Torus.centeredCell, f x * φ x :=
        setIntegral_congr_fun Torus.centeredCell_measurable
          (fun x hx => by simp only [Torus.periodize_centered f hf hx])
    _ = ∫ x, f x * φ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hf0 : f x = 0 := by
          apply hf
          by_contra! h
          apply hx
          intro i
          have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          exact ⟨by linarith only [(abs_le.mp hi).1, h], by linarith only [(abs_le.mp hi).2, h]⟩
        simp [hf0]

end ThermalChaos.GreenProofs
