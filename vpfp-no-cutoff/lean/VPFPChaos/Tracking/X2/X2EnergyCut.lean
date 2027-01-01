module

public import VPFPChaos.Tracking.X2.X2RegCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# X2: regularised energy functionals and compactly supported cuts

Using the smooth inverse radius and velocity truncation of `X2RegCutoff.lean`,
this file builds the regularised component energy `trkX2_Hreg`, the regularised
total energy `trkX2_Ereg`, their compactly supported square-root cuts, and
proves that each cut is `IsC3b` and equals the intended square root on a
separated bounded box.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-! ### Coordinate projections -/

/-- Projection to the position of particle `i`. -/
noncomputable def trkX2_projX (N : ℕ) (i : Fin N) : Config N →L[ℝ] Pos :=
  (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.proj i)

/-- Projection to the velocity of particle `i`. -/
noncomputable def trkX2_projV (N : ℕ) (i : Fin N) : Config N →L[ℝ] Pos :=
  (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.proj i)

/-! ### Regularised component and total energies -/

/-- Regularised `H_J`: bounded velocities and smoothed Coulomb interactions. -/
noncomputable def trkX2_Hreg (N : ℕ) (J : Finset (Fin N)) (ρ M : ℝ) (z : Config N) : ℝ :=
  1 + (∑ i ∈ J, trkX2_velReg M (z i).2)
    + (2 / (N : ℝ)) * ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j),
        trkX2_regInv ρ ‖(z i).1 - (z j).1‖

/-- Regularised total energy (without the added `1`). -/
noncomputable def trkX2_Ereg (N : ℕ) (ρ M : ℝ) (z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, trkX2_velReg M (z i).2
    + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          trkX2_regInv ρ ‖(z i).1 - (z j).1‖

/-- The regularised component energy is smooth. -/
lemma trkX2_Hreg_contDiff (N : ℕ) (J : Finset (Fin N)) {ρ M : ℝ} (hρ : 0 < ρ)
    {n : ℕ∞} : ContDiff ℝ n (trkX2_Hreg N J ρ M) := by
  unfold trkX2_Hreg
  have hvel : ContDiff ℝ n (fun z : Config N => ∑ i ∈ J, trkX2_velReg M (z i).2) :=
    ContDiff.sum fun i _ =>
      (trkX2_velReg_contDiff M).comp (trkX2_projV N i).contDiff
  have hpot : ContDiff ℝ n (fun z : Config N =>
      ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j),
        trkX2_regInv ρ ‖(z i).1 - (z j).1‖) := by
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    exact (trkX2_regInv_norm_contDiff hρ).comp
      ((trkX2_projX N i - trkX2_projX N j).contDiff)
  exact (contDiff_const.add hvel).add (contDiff_const.mul hpot)

/-- The regularised total energy is smooth. -/
lemma trkX2_Ereg_contDiff (N : ℕ) {ρ M : ℝ} (hρ : 0 < ρ) {n : ℕ∞} :
    ContDiff ℝ n (trkX2_Ereg N ρ M) := by
  unfold trkX2_Ereg
  have hvel : ContDiff ℝ n (fun z : Config N => ∑ i : Fin N, trkX2_velReg M (z i).2) :=
    ContDiff.sum fun i _ =>
      (trkX2_velReg_contDiff M).comp (trkX2_projV N i).contDiff
  have hpot : ContDiff ℝ n (fun z : Config N =>
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        trkX2_regInv ρ ‖(z i).1 - (z j).1‖) := by
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    exact (trkX2_regInv_norm_contDiff hρ).comp
      ((trkX2_projX N i - trkX2_projX N j).contDiff)
  exact (contDiff_const.mul hvel).add (contDiff_const.mul hpot)

/-- `1 ≤ trkX2_Hreg`. -/
lemma trkX2_Hreg_ge_one (N : ℕ) (J : Finset (Fin N)) {ρ M : ℝ} (hρ : 0 < ρ)
    (z : Config N) : 1 ≤ trkX2_Hreg N J ρ M z := by
  unfold trkX2_Hreg
  have hvel : 0 ≤ ∑ i ∈ J, trkX2_velReg M (z i).2 :=
    Finset.sum_nonneg fun i _ => trkX2_velReg_nonneg M _
  have hpot : 0 ≤ ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j),
      trkX2_regInv ρ ‖(z i).1 - (z j).1‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => trkX2_regInv_nonneg hρ
  have hcoef : (0 : ℝ) ≤ 2 / (N : ℝ) := div_nonneg (by norm_num) (Nat.cast_nonneg N)
  have hterm : 0 ≤ (2 / (N : ℝ)) * ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j),
      trkX2_regInv ρ ‖(z i).1 - (z j).1‖ := mul_nonneg hcoef hpot
  linarith

/-- `0 ≤ trkX2_Ereg`. -/
lemma trkX2_Ereg_nonneg (N : ℕ) {ρ M : ℝ} (hρ : 0 < ρ) (z : Config N) :
    0 ≤ trkX2_Ereg N ρ M z := by
  unfold trkX2_Ereg
  have hvel : 0 ≤ ∑ i : Fin N, trkX2_velReg M (z i).2 :=
    Finset.sum_nonneg fun i _ => trkX2_velReg_nonneg M _
  have hpot : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      trkX2_regInv ρ ‖(z i).1 - (z j).1‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => trkX2_regInv_nonneg hρ
  have h1 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have h2 : (0 : ℝ) ≤ 2 * ((N : ℝ) ^ 2)⁻¹ :=
    mul_nonneg (by norm_num) (inv_nonneg.mpr (sq_nonneg _))
  exact add_nonneg (mul_nonneg h1 hvel) (mul_nonneg h2 hpot)

/-- On the separated velocity-bounded set the regularised `H_J` equals `trkX2_H`. -/
lemma trkX2_Hreg_eq_H (N : ℕ) (J : Finset (Fin N)) {ρ M : ℝ} (hρ : 0 < ρ)
    (hM : M ≠ 0) {z : Config N}
    (hv : ∀ i ∈ J, ‖(z i).2‖ ≤ M)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → 2 * ρ ≤ ‖(z i).1 - (z j).1‖) :
    trkX2_Hreg N J ρ M z = trkX2_H N J z := by
  unfold trkX2_Hreg trkX2_H
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact trkX2_velReg_eq_norm_sq hM (hv i hi)
  · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    exact trkX2_regInv_eq_inv hρ (hsep i hi j hj.1 hj.2)

/-- On the separated velocity-bounded set the regularised energy equals `trkX2_energyR`. -/
lemma trkX2_Ereg_eq_energyR (N : ℕ) {ρ M : ℝ} (hρ : 0 < ρ) (hM : M ≠ 0)
    {z : Config N} (hv : ∀ i, ‖(z i).2‖ ≤ M)
    (hsep : ∀ i j, i ≠ j → 2 * ρ ≤ ‖(z i).1 - (z j).1‖) :
    trkX2_Ereg N ρ M z = trkX2_energyR N z := by
  unfold trkX2_Ereg trkX2_energyR
  congr 2
  · exact Finset.sum_congr rfl fun i _ => trkX2_velReg_eq_norm_sq hM (hv i)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    exact trkX2_regInv_eq_inv hρ (hsep i j (ne_of_lt hj.2))

/-! ### Separated bounded box and bump cutoff -/

/-- A separated bounded box in phase space. -/
def trkX2_GoodBox (N : ℕ) (R M ρ : ℝ) (z : Config N) : Prop :=
  (∀ i, ‖(z i).1‖ ≤ R) ∧ (∀ i, ‖(z i).2‖ ≤ M) ∧
    (∀ i j, i ≠ j → 2 * ρ ≤ ‖(z i).1 - (z j).1‖)

/-- Points of a bounded box have bounded configuration norm. -/
lemma trkX2_goodBox_norm_le {N : ℕ} {R M ρ : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {z : Config N} (hz : trkX2_GoodBox N R M ρ z) : ‖z‖ ≤ max R M := by
  have hmax : 0 ≤ max R M := le_trans hR (le_max_left _ _)
  refine (pi_norm_le_iff_of_nonneg hmax).2 fun i => ?_
  rw [Prod.norm_def]
  exact max_le (le_trans (hz.1 i) (le_max_left _ _))
    (le_trans (hz.2.1 i) (le_max_right _ _))

/-- Smooth bump equal to one on the ball of radius `B`. -/
noncomputable def trkX2_boxBump (N : ℕ) (B : ℝ) : ContDiffBump (0 : Config N) :=
  { rIn := max B 0 + 1
    rOut := max B 0 + 2
    rIn_pos := by have := le_max_right B 0; linarith
    rIn_lt_rOut := by norm_num }

lemma trkX2_boxBump_eq_one {N : ℕ} {B : ℝ} {z : Config N} (hz : ‖z‖ ≤ B) :
    (trkX2_boxBump N B) z = 1 := by
  refine ContDiffBump.one_of_mem_closedBall (trkX2_boxBump N B) ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  show ‖z‖ ≤ max B 0 + 1
  have := le_max_left B (0 : ℝ)
  linarith

lemma trkX2_boxBump_zero {N : ℕ} {B : ℝ} {z : Config N}
    (hz : max B 0 + 2 ≤ ‖z‖) : (trkX2_boxBump N B) z = 0 := by
  refine ContDiffBump.zero_of_le_dist (trkX2_boxBump N B) ?_
  rw [dist_zero_right]
  exact hz

lemma trkX2_boxBump_hasCompactSupport (N : ℕ) (B : ℝ) :
    HasCompactSupport (trkX2_boxBump N B) :=
  ContDiffBump.hasCompactSupport (trkX2_boxBump N B)

/-! ### Compactly supported square-root cuts -/

/-- Compactly supported smooth cut agreeing with `sqrt (trkX2_H N J)` on the box. -/
noncomputable def trkX2_Hcut (N : ℕ) (J : Finset (Fin N)) (ρ M R : ℝ)
    (z : Config N) : ℝ :=
  (trkX2_boxBump N (max R M)) z * Real.sqrt (trkX2_Hreg N J ρ M z)

/-- Compactly supported smooth cut agreeing with `sqrt (1 + trkX2_energyR N)` on the box. -/
noncomputable def trkX2_Ecut (N : ℕ) (ρ M R : ℝ) (z : Config N) : ℝ :=
  (trkX2_boxBump N (max R M)) z * Real.sqrt (1 + trkX2_Ereg N ρ M z)

lemma trkX2_Hcut_contDiff (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkX2_Hcut N J ρ M R) := by
  unfold trkX2_Hcut
  refine (ContDiffBump.contDiff (trkX2_boxBump N (max R M))).mul ?_
  refine ContDiff.sqrt (trkX2_Hreg_contDiff N J hρ) fun z => ?_
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (trkX2_Hreg_ge_one N J hρ z))

lemma trkX2_Ecut_contDiff (N : ℕ) {ρ M R : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (trkX2_Ecut N ρ M R) := by
  unfold trkX2_Ecut
  refine (ContDiffBump.contDiff (trkX2_boxBump N (max R M))).mul ?_
  refine ContDiff.sqrt ((contDiff_const.add (trkX2_Ereg_contDiff N hρ))) fun z => ?_
  have h := trkX2_Ereg_nonneg N (M := M) hρ z
  linarith

lemma trkX2_Hcut_hasCompactSupport (N : ℕ) (J : Finset (Fin N)) (ρ M R : ℝ) :
    HasCompactSupport (trkX2_Hcut N J ρ M R) :=
  (trkX2_boxBump_hasCompactSupport N (max R M)).mul_right

lemma trkX2_Ecut_hasCompactSupport (N : ℕ) (ρ M R : ℝ) :
    HasCompactSupport (trkX2_Ecut N ρ M R) :=
  (trkX2_boxBump_hasCompactSupport N (max R M)).mul_right

/-- A smooth compactly supported function on `Config N` is globally `IsC3b`. -/
theorem trkX2_isC3b_of_compactSupport {N : ℕ} {f : Config N → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f) :
    ∃ K, VPFPChaos.Dynkin.IsC3b f K := by
  obtain ⟨C, _hC0, hC⟩ := hcs.exists_bound_iteratedFDeriv hf 3
  refine ⟨C, hf.of_le (by simp), ?_, ?_, ?_, ?_⟩
  · intro z
    have h := hC 0 (by norm_num) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h
  · intro z
    have h := hC 1 (by norm_num) z
    rwa [norm_iteratedFDeriv_one] at h
  · intro z; exact hC 2 (by norm_num) z
  · intro z; exact hC 3 (by norm_num) z

theorem trkX2_Hcut_isC3b (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ} (hρ : 0 < ρ) :
    ∃ K, VPFPChaos.Dynkin.IsC3b (trkX2_Hcut N J ρ M R) K :=
  trkX2_isC3b_of_compactSupport (trkX2_Hcut_contDiff N J hρ)
    (trkX2_Hcut_hasCompactSupport N J ρ M R)

theorem trkX2_Ecut_isC3b (N : ℕ) {ρ M R : ℝ} (hρ : 0 < ρ) :
    ∃ K, VPFPChaos.Dynkin.IsC3b (trkX2_Ecut N ρ M R) K :=
  trkX2_isC3b_of_compactSupport (trkX2_Ecut_contDiff N hρ)
    (trkX2_Ecut_hasCompactSupport N ρ M R)

/-- On the good box the component cut equals `sqrt (trkX2_H N J)`. -/
lemma trkX2_Hcut_eq_sqrt (N : ℕ) (J : Finset (Fin N)) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hMpos : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_GoodBox N R M ρ z) :
    trkX2_Hcut N J ρ M R z = Real.sqrt (trkX2_H N J z) := by
  unfold trkX2_Hcut
  have hM : M ≠ 0 := ne_of_gt hMpos
  have hnorm : ‖z‖ ≤ max R M := trkX2_goodBox_norm_le hR hMpos.le hz
  rw [trkX2_boxBump_eq_one (B := max R M) (z := z) (hnorm), one_mul]
  have hreg : trkX2_Hreg N J ρ M z = trkX2_H N J z :=
    trkX2_Hreg_eq_H N J hρ hM (fun i _ => hz.2.1 i)
      (fun i _ j _ hij => hz.2.2 i j (ne_of_lt hij))
  rw [hreg]

/-- On the good box the total-energy cut equals `sqrt (1 + trkX2_energyR N)`. -/
lemma trkX2_Ecut_eq_sqrt (N : ℕ) {ρ M R : ℝ}
    (hR : 0 ≤ R) (hMpos : 0 < M) (hρ : 0 < ρ) {z : Config N}
    (hz : trkX2_GoodBox N R M ρ z) :
    trkX2_Ecut N ρ M R z = Real.sqrt (1 + trkX2_energyR N z) := by
  unfold trkX2_Ecut
  have hM : M ≠ 0 := ne_of_gt hMpos
  have hnorm : ‖z‖ ≤ max R M := trkX2_goodBox_norm_le hR hMpos.le hz
  rw [trkX2_boxBump_eq_one (B := max R M) (z := z) (hnorm), one_mul]
  have hreg : trkX2_Ereg N ρ M z = trkX2_energyR N z :=
    trkX2_Ereg_eq_energyR N hρ hM (fun i => hz.2.1 i) (fun i j hij => hz.2.2 i j hij)
  rw [hreg]

end VPFPChaos.Tracking.X2
