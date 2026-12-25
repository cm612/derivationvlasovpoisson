module
public import ChaosF.Section7.Proofs.SignedIncrCoarseVisit
public import ChaosF.Section6.Proofs.NotCandidate

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs
open scoped Topology

/-- The derivative of a compactly supported fine force vanishes
off its closed support ball. -/
theorem signed_incr_derivative_outside (D : Pos → Pos) (ρ : ℝ)
    (hD : ∀ x,ρ<‖x‖ → D x=0) (x : Pos) (hx : ρ<‖x‖) :
    fderiv ℝ D x=0 := by
  have he : D =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact hD y hy
  rw [he.fderiv_eq]
  change fderiv ℝ (Function.const Pos (0:Pos)) x = 0
  simp only [fderiv_const,Pi.zero_apply]

/-- A single coarse time set contains all fine visits of the full
interpolated predictor, uniformly in the frozen offsets. -/
theorem signed_incr_visit_support {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (i j : Fin N) (t : ℝ) (ht : t ∈ Icc s F.θ)
    (D : Pos → Pos) (ρ : ℝ) (hρ : ρ  ≤  scRf N) (hD : ∀ x,ρ<‖x‖ → D x=0)
    (U : Pos) (hU : ‖U‖ ≤ scRf N)
    (hCoarse : 8*scRf N<‖(F.rel s Zh i j t).1‖) :
    D ((F.dz s (shift Zh ξ) i j t).1+U)=0 ∧
      fderiv ℝ D ((F.dz s (shift Zh ξ) i j t).1+U)=0 := by
  let Z := shift Zh ξ
  let Y := (F.dz s Z i j t).1
  let A := (F.rel s Z i j t).1
  let B := (F.rel s Zh i j t).1
  have h₁ : ‖Y-A‖ ≤ 2*scRf N := (cap_pred_rel_errors s Z P Bs T pad Cf cf h i j t ht).1
  have h₂ : ‖A-B‖ ≤ 4*scRf N := (norm_fst_le _).trans
    (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j t ⟨h.mem.1.trans ht.1,ht.2⟩)
  have hdist : ‖Y+U-B‖ ≤ 7*scRf N := by
    rw [show Y+U-B=(Y-A)+(A-B)+U by abel]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (by linarith)
  have hh := norm_add_le (Y+U) (B-(Y+U))
  rw [show Y+U+(B-(Y+U))=B by abel,norm_sub_rev] at hh
  have hfar : ρ<‖Y+U‖ := by change 8*scRf N<‖B‖ at hCoarse; linarith
  exact ⟨hD _ hfar,signed_incr_derivative_outside D ρ hD _ hfar⟩

end ChaosF.S7
