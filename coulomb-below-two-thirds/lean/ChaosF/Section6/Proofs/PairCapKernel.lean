module
public import ChaosF.Section6.Proofs.PiAdd
public import ChaosF.Setting.Sanity

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem cap_profile_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) :
    0 ≤ coreProfile ζ r ∧ coreProfile ζ r ≤ 2 * (max 1 r ^ 2)⁻¹ := by
  have hz := hζ.mem_Icc r hr.le
  have hp : 0 < 1-sigmaStar := by unfold sigmaStar eta; norm_num
  have h0 : 0 ≤ coreProfile ζ r := by
    unfold coreProfile
    exact add_nonneg (mul_nonneg hz.1 (by positivity)) (mul_nonneg (sub_nonneg.mpr hz.2) (by positivity))
  refine ⟨h0,?_⟩
  by_cases h1 : 1 ≤ r
  · unfold coreProfile
    rw [hζ.zero_of_ge _ h1,max_eq_right h1,zero_mul,zero_add,sub_zero,one_mul,Real.rpow_neg hr.le,Real.rpow_two]
    linarith [show 0 ≤ (r ^ 2)⁻¹ by positivity]
  · have h1' : r ≤ 1 := le_of_not_ge h1
    have ha : r^(1-sigmaStar) ≤ 1 := by
      exact Real.rpow_le_one hr.le h1' hp.le
    rw [max_eq_left h1']
    norm_num
    by_cases hs : r ≤ 3/4
    · simp only [coreProfile,hζ.one_of_le _ hr.le hs,one_mul,sub_self,zero_mul,add_zero]
      linarith
    · have hs' : 3/4 ≤ r := le_of_not_ge hs
      have hb : r^(-2:ℝ) ≤ 2 := by
        rw [Real.rpow_neg hr.le,Real.rpow_two,inv_le_iff_one_le_mul₀ (sq_pos_of_pos hr)]
        nlinarith
      unfold coreProfile
      calc
        _ ≤ ζ r * 2 + (1-ζ r)*2 := add_le_add (mul_le_mul_of_nonneg_left (ha.trans (by norm_num)) hz.1)
          (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz.2))
        _ = 2 := by ring

theorem cap_core_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 2 / (max ε ‖x‖)^2 := by
  by_cases hx : x = 0
  · subst x; simp [coreForce]; positivity
  have hn := norm_pos_iff.mpr hx
  have hr := div_pos hn hε
  obtain ⟨h0,hb⟩ := cap_profile_bound hζ hr
  have hnorm : ‖coreForce ζ ε x‖ = ε^(-2:ℝ) * coreProfile ζ (‖x‖/ε) := by
    unfold coreForce
    rw [if_neg hx,norm_smul,norm_smul,norm_inv,norm_norm,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne',mul_one]
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [Real.rpow_neg hε.le,Real.rpow_two]
  have he : max 1 (‖x‖/ε) = max ε ‖x‖ / ε := by
    rw [← max_div_div_right hε.le,div_self hε.ne']
  rw [he]
  field_simp [hε.ne', (hε.trans_le (le_max_left _ _)).ne']

theorem cap_fine_support {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (hε : 0 < F.E.ε N) (hrho : F.E.ε N ≤ scRho N) {x : Pos} (hx : scRho N ≤ ‖x‖) :
    fineK F.E F.Kt N x = 0 := by
  unfold fineK Env.K
  change coreForce F.E.ζ (F.E.ε N) x - F.Kt x = 0
  rw [coreForce_eq_kernel hζ hε (hrho.trans hx),hsm.outside _ hx,sub_self]

theorem cap_fine_bound {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (hε : 0 < F.E.ε N) (hrho : F.E.ε N ≤ scRho N) (x : Pos) :
    ‖fineK F.E F.Kt N x‖ ≤ (2 + max 0 (Bs 0)) / (max (F.E.ε N) ‖x‖)^2 := by
  have hp : 0 < scRho N + ‖x‖ := by linarith [norm_nonneg x]
  have hmax : 0 < max (F.E.ε N) ‖x‖ := hε.trans_le (le_max_left _ _)
  have hle : max (F.E.ε N) ‖x‖ ≤ scRho N + ‖x‖ := max_le (by linarith [norm_nonneg x]) (by linarith)
  have hKt := hsm.bounds 0 x
  simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero,Real.rpow_neg hp.le,Real.rpow_two] at hKt
  have hKt' : ‖F.Kt x‖ ≤ max 0 (Bs 0) / (max (F.E.ε N) ‖x‖)^2 := by
    calc
      _ ≤ Bs 0 * ((scRho N + ‖x‖)^2)⁻¹ := hKt
      _ ≤ max 0 (Bs 0) * ((scRho N + ‖x‖)^2)⁻¹ := by gcongr; exact le_max_right _ _
      _ ≤ max 0 (Bs 0) * ((max (F.E.ε N) ‖x‖)^2)⁻¹ := by
        gcongr
      _ = _ := by ring
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (cap_core_bound hζ hε x) hKt').trans_eq (by ring)

theorem cap_fine_odd {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (x : Pos) :
    fineK F.E F.Kt N (-x) = -fineK F.E F.Kt N x := by
  obtain ⟨g,hg⟩ := hsm.radial
  unfold fineK Env.K
  rw [coreForce_neg, hg (-x), hg x, norm_neg, smul_neg]
  abel

end ChaosF.Proofs
