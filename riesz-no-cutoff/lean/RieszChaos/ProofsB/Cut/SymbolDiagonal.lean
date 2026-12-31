module

public import RieszChaos.ProofsB.Cut.SymbolTailPair
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory

/-- Select the highest certified precision up to the particle count. -/
theorem cut_symbol_diagonal {P : ℕ → ℕ → Prop} (h : ∀ m, ∀ᶠ N in atTop, P m N) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ N in atTop, P (k N) N := by
  classical
  let k (N : ℕ) := Nat.findGreatest (fun m => P m N) N
  refine ⟨k,tendsto_atTop.2 fun m => ?_,?_⟩
  · filter_upwards [h m,eventually_ge_atTop m] with N hN hm
    exact Nat.le_findGreatest (P := fun m => P m N) hm hN
  · filter_upwards [h 0] with N hN
    exact Nat.findGreatest_spec (P := fun m => P m N) (Nat.zero_le _) hN

def cut_symbol_precision (T : ℝ) (f : ℝ → Phase → ℝ) (a : ℝ → Phase → Pos)
    (χ : ℝ → ℝ) (m N : ℕ) (R : ℝ) : Prop :=
  1 ≤ R ∧
  (∀ t ∈ profileTimeInterval T, ∀ z : Phase, ∀ j ≤ m,
    ‖iteratedFDeriv ℝ j (mthree_truncated_symbol χ R a t) z‖ ≤
      (N:ℝ)^(1/((m:ℝ)+1))) ∧
  ∀ t ∈ profileTimeInterval T, [IsProbabilityMeasure (vlasovMeasure f t)] →
    ∀ q ∈ cut_coul_midpoint_window,
    let r := (expScalesCoulomb q).r N
    let b := mthree_truncated_symbol χ R a
    let L := fun Z : Config N => pairKernelAverage (cut_mid_Q T f a χ r t) Z -
      pairKernelAverage (cut_mid_Q T f b χ r t) Z
    Integrable L (productLaw f t N) ∧ configL1Norm f t L ≤ (N:ℝ)^(-(m:ℝ))

theorem cut_symbol_precision_eventually {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (m : ℕ) :
    ∀ᶠ N in atTop, ∃ R, cut_symbol_precision T f a χ m N R := by
  let e := 1/((m:ℝ)+1)/2
  have he : 0 < e := by unfold e; positivity
  obtain ⟨τ,hτ,C,hC,H⟩ := mthree_truncated_symbol_power_jets ha hχ m he
  obtain ⟨B,hB,HB⟩ := cut_symbol_tail_pair hf ha hχ hτ ((m:ℝ)+1)
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop C),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop B),
    eventually_ge_atTop (1:ℕ)] with N h1 h2 hN
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := one_pos.trans_le hn
  refine ⟨(N:ℝ)^τ,Real.one_le_rpow hn hτ.le,?_,?_⟩
  · intro t hs z j hj
    refine (H N hN t hs z j hj).trans ((mul_le_mul_of_nonneg_right
      (show C ≤ (N:ℝ)^e from h1) (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add hn0,show e+e = 1/((m:ℝ)+1) by unfold e; ring]
  · intro t hs hprob q hq r b L
    obtain ⟨hi,hj⟩ := HB N hN t hs q hq
    refine ⟨hi,hj.trans ((mul_le_mul_of_nonneg_right
      (show B ≤ (N:ℝ) from h2) (by positivity)).trans_eq ?_)⟩
    rw [show -((m:ℝ)+1) = -(m:ℝ) + (-1) by ring,Real.rpow_add hn0,Real.rpow_neg_one]
    field_simp

end RieszChaos.ProofsB
