module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.GuardIntegrals

/-! # Comparing the suffix weight with the fixed restart row -/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set MeasureTheory
open S7 (Restart)

lemma pth_inner_bw_mono {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hR : 0 < scRf N)
    (J : Set ℝ) (hJ : J ⊆ Icc F.α F.θ) (i k : Fin N) :
    F.Bw s Z J i k ≤ F.Bw s Z (Icc F.α F.θ) i k := by
  unfold Pred.Bw
  apply mul_le_mul_of_nonneg_left _ (by unfold charge scTau powScale; positivity)
  exact setIntegral_mono_set (guard_B_int s Z P Bs T pad Cf cf h i k hR)
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun _ hu => hJ hu)

private lemma pth_inner_denom (R r : ℝ) (hR : 0 < R) (hr : 0 ≤ r) :
    ((R + r) ^ 3)⁻¹ ≤ ((R ^ 2 + r ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
  have he : R ^ 2 + r ^ 2 ≤ (R + r) ^ 2 := by
    nlinarith only [mul_nonneg hR.le hr]
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ R ^ 2 + r ^ 2) he
    (by norm_num : 0 ≤ (3 / 2 : ℝ))
  rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ R + r)] at hp
  norm_num at hp
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hp

lemma pth_inner_bw_row {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (hR : 0 < scRf N) (i k : Fin N) :
    F.Bw s Z (Icc F.α F.θ) i k ≤ F.Lrow s Z i k := by
  let x := fun u => (F.rel s Z i k u).1
  let v := (F.rel s Z i k F.α).2
  let d := fun u => scRf N ^ 2 + ‖x u‖ ^ 2
  have hx : ContinuousOn x (Icc F.α F.θ) := (guard_rel_cont s Z P Bs T pad Cf cf h i k).fst
  have hd (u : ℝ) : 0 < d u := by dsimp [d]; positivity
  have hc : ContinuousOn d (Icc F.α F.θ) := continuousOn_const.add (hx.norm.pow 2)
  have hr : ContinuousOn (fun u => (d u) ^ (3 / 2 : ℝ)) (Icc F.α F.θ) :=
    hc.rpow_const fun u _ => Or.inl (hd u).ne'
  have hψ : ContinuousOn (fun u => F.Psi N (x u) v) (Icc F.α F.θ) := by
    have hφ := hP.φ.smooth.continuous.comp_continuousOn (hx.norm.div_const (scYf N))
    have hφ' := hP.φ.smooth.continuous.comp_continuousOn (hx.norm.div_const (scYv N))
    exact hφ.add (((continuousOn_const.sub hφ).mul hφ').mul continuousOn_const)
  have hrow : ContinuousOn
      (fun u => ((d u) ^ (3 / 2 : ℝ))⁻¹ + F.Psi N (x u) v / (scRf N * d u)) (Icc F.α F.θ) :=
    (hr.inv₀ fun u _ => (Real.rpow_pos_of_pos (hd u) _).ne').add
      (hψ.div (continuousOn_const.mul hc) fun u _ => mul_ne_zero hR.ne' (hd u).ne')
  unfold Pred.Bw Pred.Lrow
  rw [intervalIntegral.integral_of_le h.ok.order, ← integral_Icc_eq_integral_Ioc]
  apply mul_le_mul_of_nonneg_left _ (by unfold charge scTau powScale; positivity)
  apply setIntegral_mono_on (guard_B_int s Z P Bs T pad Cf cf h i k hR)
    hrow.integrableOn_Icc measurableSet_Icc
  intro u _
  exact (pth_inner_denom _ _ hR (norm_nonneg (x u))).trans
    (le_add_of_nonneg_right (div_nonneg (guard_psi_bounds F N hP (x u) v).1
      (mul_nonneg hR.le (hd u).le)))

theorem pth_inner_tw {N : ℕ} (F : Pred) (L : Restart N) (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hN : 2 ≤ N)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : P.Ok) (hs : F.α ≤ L.I.b) (he : L.T' ≤ F.θ)
    (i k : Fin N) :
    0 ≤ min 1 (F.Bw s Z (Icc L.I.b L.T') i k) ∧
      min 1 (F.Bw s Z (Icc L.I.b L.T') i k) ≤ min 1 (F.Bw s Z (Icc F.α F.θ) i k) ∧
      F.Bw s Z (Icc F.α F.θ) i k ≤ F.Lrow s Z i k := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  refine ⟨le_min zero_le_one (guard_B_nonneg s Z _ i k hR hτ),
    min_le_min_left _ (pth_inner_bw_mono F s Z P Bs T pad Cf cf h hR _ (Icc_subset_Icc hs he) i k),
    pth_inner_bw_row F s Z P Bs T pad Cf cf h (h.prof.symm ▸ hP) hR i k⟩

end ChaosF.Proofs
