module

public import ChaosF.Section7.Proofs.SignedIncrRestoreFineJets
public import ChaosF.Section6.Proofs.RestoreFineWeight

@[expose] public section
namespace ChaosF.S7
open S6

/-- Away from the center, each fine-force jet is of the scale of
the annulus containing the point, even if the core is smaller. -/
theorem signed_restore_fine_annulus (Cf : ℝ) (hCf : 0 ≤ Cf) (Bs : ℕ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ}, Cutoff F.E.ζ → CutoffBound Cf F.E.ζ →
      0 < F.E.ε N → F.E.ε N ≤ scRho N → IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
      ∀ (z : ℝ), F.E.ε N ≤ z → ∀ (x : Pos), z/2 ≤ ‖x‖ →
      ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j (fineK F.E F.Kt N) x‖ ≤ C*(z⁻¹)^(2+j) := by
  obtain ⟨C₁,hC₁,h₁⟩ := signed_incr_restore_fine_jets Cf hCf Bs 1 (by norm_num)
  obtain ⟨C₂,hC₂,h₂⟩ := signed_incr_restore_fine_jets Cf hCf Bs 2 le_rfl
  let A := 2+max 0 (Bs 0)
  let C := 4*A+80*(C₁+C₂)
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro F N hζ hζB hε hερ hsm z hz x hx j hj
  have hz₀ : 0 < z := hε.trans_le hz
  have hr : 0 < ‖x‖ := (half_pos hz₀).trans_le hx
  have hratio : F.E.ε N/‖x‖ ≤ 2 := (div_le_iff₀ hr).2 (by linarith only [hz,hx])
  have hp (k : ℕ) (hk : k ≤ 4) :
      ((max (F.E.ε N) ‖x‖)^k)⁻¹ ≤ 16*(z⁻¹)^k := by
    have hM : z/2 ≤ max (F.E.ε N) ‖x‖ := hx.trans (le_max_right _ _)
    have h1 : (max (F.E.ε N) ‖x‖)⁻¹ ≤ 2*z⁻¹ := by
      refine ((inv_le_inv₀ (hr.trans_le (le_max_right _ _)) (half_pos hz₀)).2 hM).trans_eq ?_
      rw [inv_div,div_eq_mul_inv]
    rw [←inv_pow]
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right ?_ (by positivity)
    interval_cases k <;> norm_num
  have hjpos (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
      1+(F.E.ε N/‖x‖)^(sigmaStar+(k:ℝ)-1) ≤ 5 := by
    have hσ : 0 ≤ sigmaStar ∧ sigmaStar ≤ 1 := by norm_num [sigmaStar,eta]
    have hh : (1:ℝ) ≤ (k:ℕ) := by exact_mod_cast hk
    have hh' : (k:ℝ) ≤ 2 := by exact_mod_cast hk'
    have he : 0 ≤ sigmaStar+(k:ℝ)-1 := by linarith
    have he' : sigmaStar+(k:ℝ)-1 ≤ 2 := by linarith
    have hb := (Real.rpow_le_rpow (div_nonneg hε.le hr.le) hratio he).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) he')
    rw [Real.rpow_two] at hb
    linarith only [hb]
  have hj₀ : ‖fineK F.E F.Kt N x‖ ≤ C*(z⁻¹)^2 := by
    have hsize := restore_fine_size hζ hε hερ hsm x
    have hInv : ‖x‖⁻¹ ≤ 2*z⁻¹ := by
      refine ((inv_le_inv₀ hr (half_pos hz₀)).2 hx).trans_eq ?_
      rw [inv_div,div_eq_mul_inv]
    refine hsize.trans ?_
    change A*(‖x‖^2)⁻¹ ≤ _
    rw [←inv_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInv 2) hA).trans ?_
    rw [mul_pow]
    exact ((by ring : A*((2:ℝ)^2*(z⁻¹)^2) = (4*A)*(z⁻¹)^2).le).trans
      (mul_le_mul_of_nonneg_right (show 4*A ≤ C by unfold C; linarith) (by positivity))
  have hder (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) (M : ℝ) (hM : 0 ≤ M) (hMC : M ≤ C₁+C₂)
      (hM0 : ‖iteratedFDeriv ℝ k (fineK F.E F.Kt N) x‖ ≤
        M*((max (F.E.ε N) ‖x‖)^(2+k))⁻¹*(1+((F.E.ε N)/‖x‖)^(sigmaStar+(k:ℝ)-1))) :
      ‖iteratedFDeriv ℝ k (fineK F.E F.Kt N) x‖ ≤ C*(z⁻¹)^(2+k) := by
    have hP := hp (2+k) (by omega)
    have hP₀ : 0 ≤ ((max (F.E.ε N) ‖x‖)^(2+k))⁻¹ := by positivity
    have hW : 0 ≤ 1+((F.E.ε N)/‖x‖)^(sigmaStar+(k:ℝ)-1) := by positivity
    calc
      _ ≤ M*(16*(z⁻¹)^(2+k))*5 :=
        hM0.trans (mul_le_mul (mul_le_mul_of_nonneg_left hP hM) (hjpos k hk hk') hW (by positivity))
      _ = (80*M)*(z⁻¹)^(2+k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  interval_cases j
  · simpa only [norm_iteratedFDeriv_zero,add_zero] using hj₀
  · exact hder 1 le_rfl (by norm_num) C₁ hC₁ (le_add_of_nonneg_right hC₂)
      (h₁ hζ hζB hε hερ hsm x (norm_pos_iff.mp hr))
  · exact hder 2 (by norm_num) le_rfl C₂ hC₂ (le_add_of_nonneg_left hC₁)
      (h₂ hζ hζB hε hερ hsm x (norm_pos_iff.mp hr))

end ChaosF.S7
