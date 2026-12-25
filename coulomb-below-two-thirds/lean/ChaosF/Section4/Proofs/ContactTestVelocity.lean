module
public import ChaosF.Section4.Proofs.ContactBetaVector
public import ChaosF.Section4.Proofs.ContactTest

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
open scoped ContDiff

/-- A spatial exponential transported backwards from its contact point. -/
noncomputable def contact_spatial (r t : ℝ) (y : Pos) (u : ℝ) (z : Phase) : ℝ :=
  cbBetaVec (r⁻¹ • (z.1+(t-u) • z.2-y))

theorem contact_spatial_smooth (r t : ℝ) (y : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => contact_spatial r t y p.1 p.2) := by
  unfold contact_spatial
  apply cbBetaVec_smooth.comp
  fun_prop

theorem contact_spatial_vel (r t u : ℝ) (y x v : Pos) (n : ℕ) (hn : n≤3) :
    ‖iteratedFDeriv ℝ n (fun w => contact_spatial r t y u (x,w)) v‖ ≤
      (6*|r⁻¹*(t-u)|)^n * contact_spatial r t y u (x,v) := by
  let L : Pos →L[ℝ] Pos := (r⁻¹*(t-u)) • ContinuousLinearMap.id ℝ Pos
  have he : (fun w => contact_spatial r t y u (x,w)) = fun w => cbBetaVec (r⁻¹ • (x-y)+L w) := by
    funext w
    unfold contact_spatial
    congr 1
    simp [L,smul_sub,smul_add,mul_smul]
    abel
  rw [he]
  have hL : ‖L‖ ≤ |r⁻¹*(t-u)| := by
    unfold L
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le)
  have hb := cbBetaVec_affine L (r⁻¹ • (x-y)) n hn v
  rw [← congrFun he v] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hL (by norm_num)) _) (cbBetaVec_pos _).le)

/-- Fixed count of velocity-test centres may be arbitrary: the relative
derivative estimate is preserved without cardinality loss. -/
noncomputable def contact_gamma {ι : Type*} (S : Finset ι) (c : ι → Pos) (v : Pos) : ℝ :=
  ∑ j ∈ S, cbBetaVec (v-c j)

theorem contact_gamma_smooth {ι : Type*} (S : Finset ι) (c : ι → Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (contact_gamma S c) :=
  ContDiff.sum fun j _ => cbBetaVec_smooth.comp (contDiff_id.sub contDiff_const)

theorem contact_gamma_nonneg {ι : Type*} (S : Finset ι) (c : ι → Pos) (v : Pos) :
    0≤contact_gamma S c v := Finset.sum_nonneg fun j _ => (cbBetaVec_pos _).le

theorem contact_gamma_vel {ι : Type*} (S : Finset ι) (c : ι → Pos) (n : ℕ) (hn : n≤3) (v : Pos) :
    ‖iteratedFDeriv ℝ n (contact_gamma S c) v‖ ≤ 6^n * contact_gamma S c v := by
  apply cb_relative_sum S (fun j v => cbBetaVec (v-c j)) 6
  · intro j hj; exact cbBetaVec_smooth.comp (contDiff_id.sub contDiff_const)
  · intro j hj k hk w
    have he : (fun v : Pos => cbBetaVec (v-c j)) =
      fun v => cbBetaVec (-c j + (ContinuousLinearMap.id ℝ Pos) v) := by
      funext v; congr 1; simp; abel
    rw [he]
    have hb := cbBetaVec_affine (ContinuousLinearMap.id ℝ Pos) (-c j) k hk w
    have hL : 6*‖ContinuousLinearMap.id ℝ Pos‖ ≤ (6:ℝ) :=
      mul_le_of_le_one_right (by norm_num) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Pos))
    have hbound := hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hL k) (cbBetaVec_pos (-c j + (ContinuousLinearMap.id ℝ Pos) w)).le)
    simpa [sub_eq_add_neg,add_comm] using hbound
  · exact hn
/-- Joint smoothness of the separated test before multiplication by
the time gate. -/
theorem contact_factor_smooth (γ : Pos → ℝ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (r t : ℝ) (y : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => γ p.2.2 * contact_spatial r t y p.1 p.2) :=
  (hγ.comp (contDiff_snd.comp contDiff_snd)).mul (contact_spatial_smooth r t y)

/-- The velocity derivatives of a switched test at a given time. This is
uniform in the number of chosen contacts, so its Hessian jump may be
charged to the inserted or removed values, rather than their count. -/
theorem contact_test_vel {ι : Type*} [Fintype ι] (s t : ι → ℝ) (y : ι → Pos)
    (γ : Pos → ℝ) (A r L : ℝ) (hA : 0≤A) (hL : 0≤L)
    (hγ : ContDiff ℝ (⊤ : ℕ∞) γ) (hγ0 : ∀ v,0≤γ v)
    (hγ' : ∀ n≤3,∀ v, ‖iteratedFDeriv ℝ n γ v‖ ≤ A^n * γ v)
    (u : ℝ) (hwin : ∀ j, s j≤u → u<t j → |r⁻¹*(t j-u)|≤L)
    (x v : Pos) (n : ℕ) (hn : n≤3) :
    ‖iteratedFDeriv ℝ n (fun w => contact_test s t
      (fun j p => γ p.2.2 * contact_spatial r (t j) (y j) p.1 p.2) u (x,w)) v‖ ≤
      (A+6*L)^n * contact_test s t
        (fun j p => γ p.2.2 * contact_spatial r (t j) (y j) p.1 p.2) u (x,v) := by
  classical
  unfold contact_test
  apply cb_relative_sum
  · intro j hj
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w => contact_spatial r (t j) (y j) u (x,w)) := by
      unfold contact_spatial
      exact cbBetaVec_smooth.comp (by fun_prop)
    exact hγ.mul hsm
  · intro j hj k hk w
    obtain ⟨_,hs,ht⟩ := Finset.mem_filter.mp hj
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun w => contact_spatial r (t j) (y j) u (x,w)) := by
      unfold contact_spatial
      exact cbBetaVec_smooth.comp (by fun_prop)
    exact cb_relative_mul γ (fun w => contact_spatial r (t j) (y j) u (x,w)) A (6*L) hA (by positivity)
      hγ hsm hγ0 (fun _ => (cbBetaVec_pos _).le) hγ'
      (fun q hq z => (contact_spatial_vel r (t j) u (y j) x z q hq).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (hwin j hs ht) (by norm_num)) _) (cbBetaVec_pos _).le)) k hk w
  · exact hn

end ChaosF.Proofs
