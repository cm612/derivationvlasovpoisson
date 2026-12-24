module
public import ChaosF.Section6.Proofs.Guards
public import ChaosF.Section6.Proofs.FrozenMeanKernel

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs

/-- The signed time estimate can use the radius of (J_w) itself.
The two unit offsets and two guarded corrections cost at most (6R),
so a nonzero fine force lies inside a coarse ball of radius (7R). -/
theorem frozen_mean_coarse_gate {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖≤1) (i j : Fin N) (t : ℝ) (ht : t∈Icc s F.θ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hR : 0<scRf N)
    (he : 0<F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hrho : scRho N ≤ scRf N)
    (hi : F.den s (shift Zh ξ) i j=1) (hj : F.den s (shift Zh ξ) j i=1)
    (hci : ‖(F.corr s (shift Zh ξ) i j t).1‖ ≤ scRf N)
    (hcj : ‖(F.corr s (shift Zh ξ) j i t).1‖ ≤ scRf N)
    (A : ℝ) (hA : 7≤A) :
    A*scRf N < ‖(F.rel s Zh i j t).1‖ →
      fineK F.E F.Kt N (F.dz s (shift Zh ξ) i j t).1=0 := by
  intro hFar
  let Z := shift Zh ξ
  let r := scRf N
  let U := (F.path s Z i t).1
  let V := (F.path s Z j t).1
  let U₀ := (F.path s Zh i t).1
  let V₀ := (F.path s Zh j t).1
  let C := (F.corr s Z i j t).1
  let D := (F.corr s Z j i t).1
  let x := (F.dz s Z i j t).1
  have htx : t∈Icc F.α F.θ := ⟨h.mem.1.trans ht.1,ht.2⟩
  have hu : ‖U-U₀‖≤2*r := (norm_fst_le _).trans (guard_single_shift s P Bs T pad Cf cf h
    hexp Zh ξ hξ i t htx)
  have hv : ‖V-V₀‖≤2*r := (norm_fst_le _).trans (guard_single_shift s P Bs T pad Cf cf h
    hexp Zh ξ hξ j t htx)
  have hx : x = (U+C)-(V+D) := by
    simp only [x,Pred.dz,Pred.pred,Z,hi,hj,inv_one,one_smul,Prod.fst_sub,Prod.fst_add,U,V,C,D]
  have hy : (U₀-V₀)-x = (U₀-U)+(V-V₀)+(D-C) := by rw [hx]; abel
  have hs : ‖(U₀-V₀)-x‖ ≤ 6*r := by
    rw [hy]
    have hu' : ‖U₀-U‖≤2*r := by rw [norm_sub_rev]; exact hu
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_le _ _))).trans ?_
    exact (add_le_add (add_le_add hu' hv) (add_le_add hcj hci)).trans_eq (by ring)
  have hh := norm_add_le ((U₀-V₀)-x) x
  rw [sub_add_cancel] at hh
  have hfar' : A*r < ‖U₀-V₀‖ := hFar
  have hAr : 7*r≤A*r := mul_le_mul_of_nonneg_right hA hR.le
  apply cap_fine_support h.env.cut h.ok.smoothed he heρ
  change scRho N ≤ ‖x‖
  change scRho N ≤ r at hrho
  -- The application below uses the gate with A+1 ≥ 21; one extra
  -- radius beyond the two shifts and two corrections is needed.
  exact hrho.trans (by linarith)

end ChaosF.S6
