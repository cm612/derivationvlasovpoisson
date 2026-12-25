module
public import RepulsiveChaos.Fast.Impact.ShellIntegral

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

def shellPredicate {n : ℕ} (p : StressParams) (a : StressPaths n) (H : ℝ) (m : ℕ)
    (τ : ℝ) (i l : Fin n) : Prop :=
  (match m with
    | 0 => 1/(p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1
    | k+1 => (2:ℝ)^k ≤ scaledR a H τ i l ∧ scaledR a H τ i l < (2:ℝ)^(k+1)) ∧
  ‖scaledW a H τ i l‖ ≤ 1

noncomputable def shellRadius : ℕ → ℝ
  | 0 => 1
  | k+1 => (2:ℝ)^k

noncomputable def shellWeight (p : StressParams) (H : ℝ) : ℕ → ℝ
  | 0 => Real.sqrt (ProfileFamily.Cg * ell p H)*(p.N:ℝ)^(p.sigma/2)
  | k+1 => 2*Real.sqrt (ProfileFamily.Cg * ell p H)*((2:ℝ)^k)^(-(3/2:ℝ))

theorem shellPredicate_cover {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i l : Fin n)
    (h : (1/(p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
              1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) :
    ∃ m : ℕ, shellPredicate p a H m τ i l := by
  rcases h with ⟨h|h,hv⟩
  · exact ⟨0,h,hv⟩
  · obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
    exact ⟨k+1,⟨hk,hk'⟩,hv⟩

theorem shellRadius_ge_one (m : ℕ) : 1 ≤ shellRadius m := by
  cases m with
  | zero => rfl
  | succ k => exact one_le_pow₀ (by norm_num)

theorem shellWeight_nonneg (p : StressParams) (H : ℝ) (m : ℕ) : 0 ≤ shellWeight p H m := by
  cases m <;> unfold shellWeight <;> positivity

theorem shellPredicate_radius {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (m : ℕ) (i l : Fin n)
    (h : shellPredicate p a H m τ i l) :
    scaledR a H τ i l ≤ 2*shellRadius m ∧ ‖scaledW a H τ i l‖ ≤ 1 := by
  cases m with
  | zero => exact ⟨by have hh := h.1.2; change scaledR a H τ i l ≤ 2*1; linarith,h.2⟩
  | succ k =>
      refine ⟨?_,h.2⟩
      have hh := h.1.2
      change scaledR a H τ i l ≤ 2*(2:ℝ)^k
      have he : (2:ℝ)^(k+1)=2*(2:ℝ)^k := by rw [pow_succ,mul_comm]
      rw [he] at hh
      exact hh.le

theorem shellPredicate_force {n : ℕ} (p : StressParams) (a : StressPaths n) (hp : p.Valid)
    (H τ : ℝ) (hH : 1 ≤ H) (hσ : p.sigma ≤ 1/2) (m : ℕ) (i l : Fin n)
    (h : shellPredicate p a H m τ i l) :
    0 < scaledR a H τ i l ∧ Real.sqrt (scaledForce p a H τ i l/scaledR a H τ i l) ≤ shellWeight p H m := by
  have hNp : 0 < (p.N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hp.1)
  have hb := shell_force_bound p H (scaledR a H τ i l) hH hp.2.2.2.2.2.1 hσ hp.2.2.2.2.2.2.2.1
  cases m with
  | zero => exact ⟨(one_div_pos.mpr hNp).trans_le h.1.1,hb.1 ⟨h.1.1,h.1.2,hp.1⟩⟩
  | succ k =>
      have hr : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
      refine ⟨(zero_lt_one.trans_le hr).trans_le h.1.1,hb.2 _ hr h.1.1 ?_⟩
      rw [← pow_succ']
      exact h.1.2

theorem shellPredicate_meas {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (m : ℕ) (i l : Fin n) :
    MeasurableSet {τ | shellPredicate p a H m (pressureClamp H s τ) i l} := by
  have hHs : 0 ≤ H*s := mul_nonneg (by linarith [hH.choose_spec.2.1]) hs.1
  have hr := (pressure_scaledR_cont p a ha H s hH hs i l).comp_continuous (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hv (j : Fin n) := (pressure_scaledV_cont p a ha H s hH hs j).comp_continuous (pressureClamp_cont H s) (pressureClamp_mem hHs)
  have hw := ((hv i).sub (hv l)).norm.measurable
  have hvel : MeasurableSet {τ | ‖scaledW a H (pressureClamp H s τ) i l‖ ≤ 1} := measurableSet_le hw measurable_const
  cases m with
  | zero => exact ((measurableSet_le measurable_const hr.measurable).inter (measurableSet_lt hr.measurable measurable_const)).inter hvel
  | succ k => exact ((measurableSet_le measurable_const hr.measurable).inter (measurableSet_lt hr.measurable measurable_const)).inter hvel

theorem forceDirPart_shell_cover {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) :
    forceDirPart p a H s rho c
        (fun τ i l => (1/(p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
          1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) τ ≤
      ∑' m : ℕ, forceDirPart p a H s rho c (shellPredicate p a H m) τ := by
  classical
  unfold forceDirPart
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  simp only [Finset.sum_filter]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply Finset.sum_le_sum
  intro l _
  split
  · rename_i h
    obtain ⟨m,hm⟩ := shellPredicate_cover p a H τ i l h.2
    exact (show ENNReal.ofReal (scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) ≤
      (if l ≠ i ∧ shellPredicate p a H m τ i l then
      ENNReal.ofReal (scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) else 0) by rw [if_pos ⟨h.1,hm⟩]).trans (ENNReal.le_tsum (f:=fun b : ℕ => if l ≠ i ∧ shellPredicate p a H b τ i l then ENNReal.ofReal (scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) else 0) m)
  · exact zero_le

end RepulsiveChaos
