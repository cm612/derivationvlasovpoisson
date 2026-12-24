module
public import ChaosF.Section5.Proofs.TangentFlowC3
public import ChaosF.Section5.Proofs.ShellProductBounds
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

/-- Universal order-three chain rule with a scale ratio. The map into the
shell has each positive derivative bounded by L v, and the derivatives
of the shell cost r^{-j}; since v ell ≤ r, the final loss is ell^{-j}. -/
theorem shell_chain_bound {X V Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (K : V → Y) (g : X → V) (hK : ContDiff ℝ 3 K) (hg : ContDiff ℝ 3 g)
    (r v ell L B : ℝ) (hr : 0<r) (hv : 0≤v) (he : 0<ell) (he1 : ell≤1)
    (hvr : v*ell≤r) (hL : 1≤L) (hB : 0≤B)
    (x : X) (hKb : ∀ j≤3,∀ y,‖iteratedFDeriv ℝ j K y‖≤B*(r^j)⁻¹)
    (hgb : ∀ j,1≤j → j≤3 → ‖iteratedFDeriv ℝ j g x‖≤L*v)
    (n : ℕ) (hn : n≤3) :
    ‖iteratedFDeriv ℝ n (K ∘ g) x‖≤(6*B*L^3)*(ell^n)⁻¹ := by
  let R : V →L[ℝ] V := r • ContinuousLinearMap.id ℝ V
  let S : V →L[ℝ] V := r⁻¹ • ContinuousLinearMap.id ℝ V
  let K' := K ∘ R
  let g' := S ∘ g
  have hR : ‖R‖≤r := R.opNorm_le_bound hr.le fun y=>by
    change ‖r • y‖≤r*‖y‖
    rw [norm_smul,Real.norm_of_nonneg hr.le]
  have hS : ‖S‖≤r⁻¹ := S.opNorm_le_bound (inv_nonneg.mpr hr.le) fun y=>by
    change ‖r⁻¹ • y‖≤r⁻¹*‖y‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hKc := hK.comp R.contDiff
  have hgc := S.contDiff.comp hg
  have hK'b (j : ℕ) (hj : j≤3) (y : V) : ‖iteratedFDeriv ℝ j K' y‖≤B := by
    have h := norm_iteratedFDeriv_affine_le K R 0 j (hK.of_le (by exact_mod_cast hj)) y
    simp only [add_zero] at h
    refine h.trans ?_
    calc
      _ ≤ (B*(r^j)⁻¹)*r^j := mul_le_mul (hKb j hj _) (pow_le_pow_left₀ (norm_nonneg _) hR j)
        (by positivity) (by positivity)
      _ = B := by field_simp
  have hd : 1≤L/ell := (le_div_iff₀ he).mpr (by linarith)
  have hd0 : 0≤L/ell := le_trans zero_le_one hd
  have hgb' (j : ℕ) (hj : 1≤j) (hj3 : j≤3) : ‖iteratedFDeriv ℝ j g' x‖ ≤ (L/ell)^j := by
    refine (S.norm_iteratedFDeriv_comp_left hg.contDiffAt (by exact_mod_cast hj3)).trans ?_
    calc
      _ ≤ r⁻¹*(L*v) := mul_le_mul hS (hgb j hj hj3) (norm_nonneg _) (by positivity)
      _ ≤ L/ell := by
        rw [inv_mul_eq_div, div_le_div_iff₀ hr he]
        nlinarith [mul_le_mul_of_nonneg_left hvr (show 0≤L by linarith)]
      _ ≤ (L/ell)^j := by simpa using pow_le_pow_right₀ hd hj
  have hc := norm_iteratedFDeriv_comp_le hKc hgc (by exact_mod_cast hn) x (C:=B) (D:=L/ell)
    (fun j hj=>hK'b j (hj.trans hn) _) (fun j hj hjn=>hgb' j hj (hjn.trans hn))
  have heq : K' ∘ g' = K ∘ g := by
    funext x
    change K (r • (r⁻¹ • g x)) = K (g x)
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [heq] at hc
  refine hc.trans ?_
  rw [div_pow,div_eq_mul_inv]
  have hfac : (n.factorial : ℝ)≤6 := by exact_mod_cast (show n.factorial≤6 by interval_cases n <;> decide)
  have hp : L^n≤L^3 := pow_le_pow_right₀ hL hn
  calc
    _ = (n.factorial : ℝ)*B*L^n*(ell^n)⁻¹ := by ring
    _ ≤ _ := by gcongr

end ChaosF.Proofs
