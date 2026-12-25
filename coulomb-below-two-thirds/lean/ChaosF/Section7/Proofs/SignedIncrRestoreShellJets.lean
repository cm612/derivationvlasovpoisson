module

public import ChaosF.Section7.Proofs.SignedIncrRestoreFineAnnulus
public import ChaosF.Section7.Proofs.SignedIncrRestoreShellCutoff
public import ChaosF.Section7.Proofs.SignedIncrRestoreProductJets

@[expose] public section
namespace ChaosF.S7
open Filter Set S6
open scoped Topology

/-- Sharp derivative bounds for the actual dyadic pieces. The singular
power appears only in the core piece, where the cutoff is locally one. -/
theorem signed_restore_shell_jets (φ : ℝ → ℝ) (hφ : RadialCutoff φ)
    (Cf : ℝ) (hCf : 0 ≤ Cf) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ}, Cutoff F.E.ζ →
      CutoffBound Cf F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
      ∀ (k : ℕ) (x : Pos), x ≠ 0 → ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      let ε := F.E.ε N
      let z := signedRestoreScale ε k
      let D := fineK F.E F.Kt N
      ‖iteratedFDeriv ℝ j (signedRestorePiece φ ε D k) x‖ ≤
        C*z^(-((2+j:ℕ):ℝ))*(1+(if k=0 then (z/‖x‖)^(sigmaStar+(j:ℝ)-1) else 0)) := by
  obtain ⟨B,hB,hCut⟩ := signed_restore_shell_cutoff_jets φ hφ
  obtain ⟨A,hA,hAnn⟩ := signed_restore_fine_annulus Cf hCf Bs
  obtain ⟨C₁,hC₁,hG₁⟩ := signed_incr_restore_fine_jets Cf hCf Bs 1 (by norm_num)
  obtain ⟨C₂,hC₂,hG₂⟩ := signed_incr_restore_fine_jets Cf hCf Bs 2 le_rfl
  let C := C₁+C₂+4*B*A
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro F N hζ hζB hε hερ hsm k x hx j hj hj₂
  let ε := F.E.ε N
  let z := signedRestoreScale ε k
  let D := fineK F.E F.Kt N
  let ψ := signedRestoreShellCutoff φ ε k
  let U : Set Pos := {y | y ≠ 0}
  have hU : IsOpen U := isOpen_ne
  have hxU : x ∈ U := hx
  have hz : 0 < z := signed_restore_scale_pos hε k
  have hεz : ε ≤ z := by
    have hk : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    exact (by simpa [z,signedRestoreScale] using mul_le_mul_of_nonneg_right hk hε.le)
  have hD : ContDiffOn ℝ 2 D U := by
    intro y hy
    exact (((restore_core_contDiffAt hζ hε (show y ≠ 0 from hy)).of_le (by simp)).sub
      (hsm.smooth.of_le (by simp)).contDiffAt).contDiffWithinAt
  have hw : 1 ≤ 1+(if k=0 then (z/‖x‖)^(sigmaStar+(j:ℝ)-1) else 0) := by
    apply le_add_of_nonneg_right
    split_ifs <;> positivity
  change ‖iteratedFDeriv ℝ j (signedRestorePiece φ ε D k) x‖ ≤
    C*z^(-((2+j:ℕ):ℝ))*(1+(if k=0 then (z/‖x‖)^(sigmaStar+(j:ℝ)-1) else 0))
  by_cases hAnnulus : z/2 ≤ ‖x‖
  · rw [signed_restore_piece_eq_cutoff]
    have hJ := signed_restore_product_jet_scale ψ D U hU x hxU j hj₂ z B (A*(z⁻¹)^2)
      hz hB (by positivity) (hCut ε hε k).1.contDiffOn hD
      (fun i hi => (hCut ε hε k).2 x i (hi.trans hj₂)) (fun i hi => by
        have hh := hAnn hζ hζB hε hερ hsm z hεz x hAnnulus i (hi.trans hj₂)
        simpa only [pow_add,mul_assoc] using hh)
    refine hJ.trans ?_
    have hR : 4*B*A ≤ C := by unfold C; linarith
    have hScale : (z⁻¹)^(2+j) = z^(-((2+j:ℕ):ℝ)) := by
      rw [Real.rpow_neg hz.le,Real.rpow_natCast,inv_pow]
    calc
      _ = (4*B*A)*(z⁻¹)^(2+j) := by rw [pow_add]; ring
      _ ≤ C*z^(-((2+j:ℕ):ℝ)) := by rw [hScale]; exact mul_le_mul_of_nonneg_right hR (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hw
  by_cases hk : k=0
  · subst k
    have hzε : z=ε := by simp [z,signedRestoreScale]
    have hxε : ‖x‖ < ε := by linarith only [hzε,hε,hAnnulus]
    have he : signedRestorePiece φ ε D 0 =ᶠ[𝓝 x] D := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hxε)] with y hy
      have hy' : ‖y‖/signedRestoreScale ε 0 ≤ 1 := by
        apply (div_le_one₀ (signed_restore_scale_pos hε 0)).2
        simpa [signedRestoreScale] using hy.le
      change φ (‖y‖/signedRestoreScale ε 0) • D y = _
      rw [hφ.inner _ hy',one_smul]
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds,hzε,if_pos rfl]
    have hm : max ε ‖x‖=ε := max_eq_left hxε.le
    have hbound (D' : ℝ) (hD' : D' ≤ C)
        (hJ : ‖iteratedFDeriv ℝ j D x‖ ≤
          D'*((max ε ‖x‖)^(2+j))⁻¹*(1+(ε/‖x‖)^(sigmaStar+(j:ℝ)-1))) :
        ‖iteratedFDeriv ℝ j D x‖ ≤ C*ε^(-((2+j:ℕ):ℝ))*(1+(ε/‖x‖)^(sigmaStar+(j:ℝ)-1)) := by
      rw [hm] at hJ
      rw [Real.rpow_neg hε.le,Real.rpow_natCast]
      exact hJ.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hD' (by positivity)) (by positivity))
    interval_cases j
    · exact hbound C₁ (by unfold C; nlinarith [mul_nonneg hB hA]) (hG₁ hζ hζB hε hερ hsm x hx)
    · exact hbound C₂ (by unfold C; nlinarith [mul_nonneg hB hA]) (hG₂ hζ hζB hε hερ hsm x hx)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hr : ‖x‖ < signedRestoreScale ε d := by
      have hn : z=2*signedRestoreScale ε d := signed_restore_scale_succ ε d
      linarith only [hn,hAnnulus]
    have he : signedRestorePiece φ ε D (d+1) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hr)] with y hy
      exact signed_restore_dyadic_inner φ hφ ε hε D d y hy.le
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    simp only [if_neg (Nat.succ_ne_zero d),add_zero,mul_one]
    have hj₀ : j ≠ 0 := by omega
    rw [iteratedFDeriv_const_of_ne hj₀,Pi.zero_apply,norm_zero]
    positivity

end ChaosF.S7
