module

public import RieszChaos.ProofsB.SignCore.SgeMixedJet
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Recovering half the determinant margin by interpolation -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric Filter
open scoped Topology ContDiff

theorem sge_log_near_one {a R : ℝ} (ha : |a - 1| ≤ 1/2) (hr : |a - 1| ≤ R) :
    |Real.log a| ≤ 2 * R := by
  have hp : 0 < a := by linarith [(abs_le.mp ha).1]
  have hn := (abs_nonneg _).trans hr
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hu : a⁻¹ ≤ 2 * R + 1 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [(abs_le.mp hr).1, (abs_le.mp ha).1]
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp, (abs_le.mp hr).2]⟩

theorem sge_mixed_power (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 0 ≤ B) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (U : Set (ι × κ → ℝ)), IsOpen U → ∀ f : (ι × κ → ℝ) → ℝ,
        ContDiffOn ℝ ∞ f U → ∀ x, closedBall x R ⊆ U →
        (∀ z ∈ U, |f z| ≤ B * (N:ℝ)^(-1000:ℝ)) →
        (∀ j, 0 < j → j ≤ 3*k → ∀ z ∈ U, ∀ a : Fin j → ι × κ,
          |iteratedFDeriv ℝ j f z (fun i => Pi.single (a i) 1)| ≤ B) →
        ∀ a : Fin k → ι × κ,
          |iteratedFDeriv ℝ k f x (fun i => Pi.single (a i) 1)| ≤ C * (N:ℝ)^(-500:ℝ) := by
  obtain ⟨C,hC,h⟩ := sge_mixed_jet ι κ (2*k) (by omega) k
  let t := (500:ℝ) / k
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ht : 0 < t := by unfold t; positivity
  have hl : Tendsto (fun N : ℕ => (k:ℝ) * (3^(2*k) * (N:ℝ)^(-t))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (((tendsto_rpow_neg_atTop ht).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul
        ((3:ℝ)^(2*k))).const_mul (k:ℝ)
  refine ⟨C * B,mul_nonneg (by linarith) hB,?_⟩
  filter_upwards [eventually_ge_atTop 1, hl.eventually_lt_const hR] with N hN hsmall
  intro U hU f hf x hx hb hh a
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  let δ := (N:ℝ)^(-t)
  have hd : 0 < δ := Real.rpow_pos_of_pos hp _
  have hd1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith)
  have he : δ^k = (N:ℝ)^(-500:ℝ) := by
    unfold δ
    rw [← Real.rpow_mul_natCast hp.le, show -t * (k:ℝ) = -500 by unfold t; field_simp]
  have hh' : (N:ℝ)^(-1000:ℝ) = δ^k * δ^k := by
    rw [he, ← Real.rpow_add hp]
    norm_num
  have hmix := h δ (B * (N:ℝ)^(-1000:ℝ)) hd hd1 (by positivity) U hU f hf x
    ((closedBall_subset_closedBall hsmall.le).trans hx) hb (fun j hj hu z hz b => by
      rw [two_mul, pow_add, hh', mul_comm B]
      exact mul_le_mul_of_nonneg_left (hh j (by omega) (by omega) z hz b) (by positivity)) a
  apply le_of_mul_le_mul_left _ (pow_pos hd k)
  refine hmix.trans (le_of_eq ?_)
  rw [hh', ← he]
  ring

#print axioms sge_log_near_one
#print axioms sge_mixed_power
end RieszChaos.ProofsB
