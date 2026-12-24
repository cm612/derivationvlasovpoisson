module
public import ThermalChaos.Chaos.Defs
public import ThermalChaos.Chaos.Prelude.ArithmeticCore
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory Set Filter
open scoped ENNReal Topology

theorem exp_Tlong (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : 3 ≤ N) :
    Real.exp (A * Tlong A N) = Real.sqrt (Real.log N) := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  unfold Tlong
  have : A * ((2 * A)⁻¹ * Real.log (Real.log N)) = Real.log (Real.log N) / 2 := by
    field_simp
  rw [this, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hl]
  congr 1
  ring

theorem Tlong_pos (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : 3 ≤ N) : 0 < Tlong A N := by
  have h3 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  unfold Tlong
  have : 0 < Real.log (Real.log N) := Real.log_pos (by linarith)
  positivity

theorem lt_loss_tendsto (c C A κ : ℝ) (hc : 0 < c) (hC : 0 < C) (hA : 0 < A) (hκ : 0 < κ)
    (hCκ : C * κ ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
      C * Real.exp (-c * MstarSqrt κ N) + timeWeight C (MstarSqrt κ N) A (Tlong A N) / N ≤ ε := by
  have hlog : Tendsto (fun n : ℕ=>Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ=>Real.sqrt (Real.log n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hlog
  have hM : Tendsto (fun n : ℕ=>MstarSqrt κ n) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (hS.const_mul_atTop hκ))
  have hfirst : Tendsto (fun n : ℕ=>C*Real.exp (-c*MstarSqrt κ n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (hM.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))).const_mul C
  have hpow : Tendsto (fun n : ℕ=>(n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  have hlogpow : Tendsto (fun n : ℕ=>Real.log n*(n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero
    have h' := h.comp tendsto_natCast_atTop_atTop
    apply h'.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    change Real.log n/(n:ℝ)^(1/2:ℝ)=_
    rw [Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]
  have hsecond : Tendsto (fun n : ℕ=>C*((n:ℝ)^(-(1/2:ℝ))+(2*A)⁻¹*(Real.log n*(n:ℝ)^(-(1/2:ℝ))))) atTop (𝓝 0) := by
    simpa using (hpow.add (hlogpow.const_mul ((2*A)⁻¹))).const_mul C
  have hsum := hfirst.add hsecond
  have hsmall := hsum.eventually (gt_mem_nhds (show 0+0<ε by linarith))
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp hsmall
  refine ⟨N₁,fun N hN hN3=>?_⟩
  have hN0 : 0 < (N:ℝ) := by positivity
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hMle : MstarSqrt κ N ≤ κ*Real.sqrt (Real.log N) := Nat.floor_le (by positivity)
  have hT : Tlong A N ≤ (2*A)⁻¹*Real.log N := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := Real.log_le_sub_one_of_pos hl
    linarith
  have hExp : Real.exp (C*MstarSqrt κ N*Real.exp (A*Tlong A N)) ≤ (N:ℝ)^(1/2:ℝ) := by
    rw [exp_Tlong A hA N hN3,Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ C*(κ*Real.sqrt (Real.log N))*Real.sqrt (Real.log N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle hC.le) (Real.sqrt_nonneg _)
      _ = C*κ*Real.log N := by rw [← mul_assoc C κ _,mul_assoc (C*κ),← pow_two,Real.sq_sqrt hl.le]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hCκ hl.le]
  have hP : (N:ℝ)^(1/2:ℝ)/(N:ℝ)=(N:ℝ)^(-(1/2:ℝ)) := by
    calc
      _ = (N:ℝ)^(1/2:ℝ)/(N:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hN0]; norm_num
  have hT0 := (Tlong_pos A hA N hN3).le
  have hB : timeWeight C (MstarSqrt κ N) A (Tlong A N)/N ≤
      C*((N:ℝ)^(-(1/2:ℝ))+(2*A)⁻¹*(Real.log N*(N:ℝ)^(-(1/2:ℝ)))) := by
    unfold timeWeight
    calc
      _ ≤ C*(1+ (2*A)⁻¹*Real.log N)*(N:ℝ)^(1/2:ℝ)/N := by
        apply div_le_div_of_nonneg_right _ hN0.le
        gcongr
      _ = C*(1+(2*A)⁻¹*Real.log N)*((N:ℝ)^(1/2:ℝ)/N) := by ring
      _ = _ := by rw [hP]; ring
  exact (add_le_add le_rfl hB).trans (hN₁ N hN).le

end ThermalChaos.ChaosProofs

