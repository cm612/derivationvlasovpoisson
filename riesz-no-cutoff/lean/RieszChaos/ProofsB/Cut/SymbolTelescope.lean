module

public import RieszChaos.ProofsB.Cut.SymbolReg
public import RieszChaos.ProofsB.Cut.CoulMixtureKernel

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

noncomputable def cut_symbol_outer (D : CutTrial) (N : ℕ) (s : ℝ) :=
  separatelyCentredKernel (vlasovMeasure (D.F N) s)
    (cut_symbol_reg (D.a N) D.χ (cut_coul_shell_top_at N) s)

noncomputable def cut_symbol_full (D : CutTrial) (N : ℕ) (s : ℝ) :=
  separatelyCentredKernel (vlasovMeasure (D.F N) s) (symbolKernel 2 (D.a N) s)

set_option maxHeartbeats 520000 in
theorem cut_symbol_telescope (D : CutTrial) (hα : D.α = 2) (hr : D.row = scalesRowCoulomb)
    {N : ℕ} (hN : 1 ≤ N) (hf : BaseProfile 2 D.T (D.F N))
    (ha : UniformPolynomialSymbolBounds D.T (D.a N)) {s : ℝ} (hs : s ∈ profileTimeInterval D.T)
    (z w : Phase) :
    cut_symbol_full D N s z w =
      cut_symbol_shell_kernel D N s z w + cut_small D N s z w + cut_symbol_outer D N s z w := by
  let μ := vlasovMeasure (D.F N) s
  letI : IsProbabilityMeasure μ := D.prob N hN s hs
  let R := cut_coul_shell_top_at N
  let U := signRstar scalesRowCoulomb N
  have hR : 0 < R := (cut_coul_shell_outer_scale hN).1
  have hU : 0 < U := signRstar_pos scalesRowCoulomb hN
  let K := fun r => cut_symbol_reg (D.a N) D.χ r s
  let J := fun r => separatelyCentredKernel μ (K r) z w
  have hd (r : ℝ) (hp : 0 < r) :
      cut_mid_Q D.T (D.F N) (D.a N) D.χ r s z w = J (r/2) - J r := by
    have hv : 0 < r/2 := by positivity
    have he (x y : Phase) :
        ⟪D.a N s x - D.a N s y,shellRieszKernel 2 D.χ r (position x-position y)⟫_ℝ =
          K (r/2) x y - K r x y := by
      rw [msh_shellRieszKernel_eq_sub,inner_sub_right]
      rfl
    unfold cut_mid_Q
    simp only [he]
    exact cut_symbol_center_sub (cut_symbol_reg_symm _ _ hv s) (cut_symbol_reg_symm _ _ hp s)
      (cut_symbol_reg_rows hf ha D.hχ hv hs) (cut_symbol_reg_rows hf ha D.hχ hp hs) z w
  have hT (n : ℕ) : (∑ k ∈ Finset.range n,
      cut_mid_Q D.T (D.F N) (D.a N) D.χ (R/(2:ℝ)^k) s z w) = J (R/(2:ℝ)^n) - J R := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,hd _ (by positivity),pow_succ,div_div]
      ring
  have ht := hT (cut_coul_shell_count_at N)
  rw [show R/(2:ℝ)^cut_coul_shell_count_at N = U from cut_coul_shell_anchor N] at ht
  change cut_symbol_shell_kernel D N s z w = J U - J R at ht
  have hsmall : cut_small D N s z w = cut_symbol_full D N s z w - J U := by
    have he (x y : Phase) : D.χ (‖position x-position y‖/U) * symbolKernel 2 (D.a N) s x y =
        symbolKernel 2 (D.a N) s x y - K U x y := by
      unfold K
      rw [cut_symbol_reg_formula _ _ hU]
      ring
    unfold cut_small
    rw [hr,hα]
    change separatelyCentredKernel μ (fun x y =>
      D.χ (‖position x-position y‖/U)*symbolKernel 2 (D.a N) s x y) z w = _
    simp only [he]
    exact cut_symbol_center_sub (cut_symbol_symm _ s) (cut_symbol_reg_symm _ _ hU s)
      (cut_symbol_rows hf ha hs) (cut_symbol_reg_rows hf ha D.hχ hU hs) z w
  rw [ht,hsmall,show cut_symbol_outer D N s z w = J R from rfl]
  ring

end RieszChaos.ProofsB
