module

public import RieszChaos.ProofsB.Cut.CoulShellSum
public import RieszChaos.ProofsB.Cut.DiscardMean
public import RieszChaos.Proofs.BeIdentityB

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs

theorem cut_coul_shell_anchor (N : ℕ) :
    cut_coul_shell_top_at N / (2:ℝ)^cut_coul_shell_count_at N = signRstar scalesRowCoulomb N := by
  change signRstar scalesRowCoulomb N * (2:ℝ)^cut_coul_shell_count_at N /
    (2:ℝ)^cut_coul_shell_count_at N = _
  exact mul_div_cancel_right₀ _ (by positivity)

theorem cut_coul_shell_source {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {N : ℕ} (hN : 1 ≤ N) (z w : Phase) :
    bKernel (linearisedKernel 2 f) s z w =
      cut_coul_shell_kernel f χ N s z w +
      (bKernel (linearisedKernel 2 f) s z w -
        bKernel (regularisedLinearisedKernel 2 χ (signRstar scalesRowCoulomb N) f) s z w) +
      bKernel (regularisedLinearisedKernel 2 χ (cut_coul_shell_top_at N) f) s z w := by
  have hpos : 0 < cut_coul_shell_top_at N := by
    change 0 < signRstar scalesRowCoulomb N * (2:ℝ)^cut_coul_shell_count_at N
    exact mul_pos (signRstar_pos scalesRowCoulomb hN) (by positivity)
  have h := indg_tel_kernel hf (show IsRieszExponent (2:ℝ) by constructor <;> norm_num)
    hχ hpos (cut_coul_shell_count_at N) hs z w
  rw [cut_coul_shell_anchor] at h
  change bKernel (linearisedKernel 2 f) s z w -
      bKernel (regularisedLinearisedKernel 2 χ (cut_coul_shell_top_at N) f) s z w =
    cut_coul_shell_kernel f χ N s z w +
      (bKernel (linearisedKernel 2 f) s z w -
        bKernel (regularisedLinearisedKernel 2 χ (signRstar scalesRowCoulomb N) f) s z w) at h
  linarith

theorem cut_coul_shell_outer_scale {N : ℕ} (hN : 1 ≤ N) :
    0 < cut_coul_shell_top_at N ∧ cut_coul_shell_top_at N ≤ 1 ∧
      cut_coul_shell_top_at N ^ (-(1:ℝ)/2) ≤ Real.sqrt 2 * (N:ℝ)^coulombOmega := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  let a := signRstar scalesRowCoulomb N
  let H := signH scalesRowCoulomb N
  let R := cut_coul_shell_top_at N
  have ha := signRstar_pos scalesRowCoulomb hN
  have hH := signH_pos scalesRowCoulomb hN
  have hah : a ≤ H := by
    change (N:ℝ)^(-(scalesRowCoulomb.Rstar:ℝ)) ≤ (N:ℝ)^(-(scalesRowCoulomb.h:ℝ))
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [scalesRowCoulomb])
  have ⟨hRp,hRH,hR⟩ := cut_shell_top_bounds ha hah
  refine ⟨hRp,hRH.trans (signH_le_one (Or.inr rfl) hN),?_⟩
  calc
    _ ≤ (H/2)^(-(1:ℝ)/2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [show H < 2*R from hR]) (by norm_num)
    _ = _ := by
      rw [Real.div_rpow hH.le (by norm_num)]
      have he : H ^ (-(1:ℝ)/2) = (N:ℝ)^coulombOmega := by
        unfold H signH lengthScale
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1
        norm_num [scalesRowCoulomb,coulombOmega]
      rw [he,show -(1:ℝ)/2 = -(1/2) by ring,Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),
        div_inv_eq_mul,← Real.sqrt_eq_rpow,mul_comm]

end RieszChaos.ProofsB
