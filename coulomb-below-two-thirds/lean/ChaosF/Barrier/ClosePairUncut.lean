module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.PairTailMain
public import ChaosF.Barrier.LaunchData
public import ChaosF.Barrier.Label
public import ChaosF.Barrier.Flow.Assembly
public import ChaosF.Barrier.Flow.Kernel
public import ChaosF.Barrier.Force
public import ChaosF.Barrier.PairTailTime
public import ChaosF.Setting.Sanity

/-! # Section 13, B6: `gaussian_barrier_uncut` (no cutoff, `ε = 0`, Maxwellian datum) from `pair_tail_of`
with `θ = 2`, `P = N^a`.  The time is `K N^{-(1+3a/2)}`, strictly decreasing. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

/-- `(log N² + 1)/N^a → 0` for `a > 0`. -/
theorem pt_logpow_a (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log N ^ 2 + 1) / (N : ℝ) ^ a) atTop (𝓝 0) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (s := a) 2 ha).tendsto_div_nhds_zero
  have hA : Tendsto (fun x : ℝ => Real.log x ^ 2 / x ^ a + x ^ (-a)) atTop (𝓝 0) := by
    simpa using hlo.add (tendsto_rpow_neg_atTop ha)
  have h := hA.comp tendsto_natCast_atTop_atTop
  refine Tendsto.congr (fun N => ?_) h
  simp only [Function.comp_def]
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  ring

theorem gaussian_barrier_uncut_of (a : ℝ) (ha : 0 < a) (ha' : a < 1) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ)
    (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (CoulombCutoff.coulombKernel 1) f (t N) (A * (N : ℝ) ^ a)
        (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)) := by
  obtain ⟨ζ, hζ⟩ := ChaosF.exists_cutoff
  have hσ : (0 : ℝ) < 1 / 2 := by norm_num
  have hσ' : (1 : ℝ) / 2 < 1 := by norm_num
  set σ : ℝ := 1 / 2 with hσdef
  have hPinf : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hflowK : ∀ N : ℕ, 1 ≤ N → MeasurableSet (General.goodInitial (N := N) (barrierForce σ ζ ((fun _ => (0 : ℝ)) N))) ∧
      volume (General.goodInitial (N := N) (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)))ᶜ = 0 ∧
      (∀ Z : Config N, Z ∈ General.goodInitial (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) →
        ∃! γ, General.IsEntire (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) Z γ) ∧
      Measurable (fun q : ℝ × Config N => General.flow (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) q.1 q.2) ∧
      (∀ s t (Z : Config N), General.flow (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) s
        (General.flow (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) t Z) =
          General.flow (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) (s + t) Z) ∧
      ∀ t, MeasurePreserving (General.flow (N := N) (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) t) volume volume := by
    intro N hN
    exact bf_flow_general _ (bf_barrierForce_of_formula (barrierForce σ ζ ((fun _ => (0 : ℝ)) N)) σ hσ hσ' ζ hζ
      ((fun _ => (0 : ℝ)) N) le_rfl (fun _ => rfl)) N hN
  have hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z := by
    intro t ht z
    apply hf.positive t
    exact ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hcost : Tendsto (fun N : ℕ => (Real.log N ^ 2 + 1) ^ (2 - 1) / Real.sqrt ((N : ℝ) ^ a) ^ 2)
      atTop (𝓝 0) := by
    refine Tendsto.congr (fun N => ?_) (pt_logpow_a a ha)
    have hN : (0 : ℝ) ≤ (N : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg _) a
    norm_num [Real.sq_sqrt hN]
  obtain ⟨c₀q, c₂, c, N₀, hc₀, hc₂, hc, hkey⟩ := pair_tail_of 2 (Or.inr rfl) σ hσ hσ' ζ hζ T hf.T_pos f
    (launch_of_thermal hf) hpos (labelBounds_thermal hγ hf) (fun N => (N : ℝ) ^ a) (fun _ => (0 : ℝ))
    hPinf (fun _ => le_rfl) (tendsto_const_nhds.congr (fun N => by simp)) hcost A hA hflowK
  have hN0 : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < N := fun N hN => by exact_mod_cast (show 0 < N by omega)
  have hid : ∀ N : ℕ, 1 ≤ N → c₀q * (c₂ / ((N : ℝ) * (N : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt N
      = c₀q * c₂ * Real.sqrt c₂ * (N : ℝ) ^ (-(1 + 3 * a / 2)) := by
    intro N hN
    have hNp := hN0 N hN
    have hNa : (0 : ℝ) < (N : ℝ) ^ a := Real.rpow_pos_of_pos hNp a
    have hsq : Real.sqrt ((N : ℝ) ^ a) = (N : ℝ) ^ (a / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le]
      congr 1; ring
    have hpow : (N : ℝ) ^ (-(1 + 3 * a / 2)) = ((N : ℝ) * (N : ℝ) ^ a * (N : ℝ) ^ (a / 2))⁻¹ := by
      have e : (N : ℝ) * (N : ℝ) ^ a * (N : ℝ) ^ (a / 2) = (N : ℝ) ^ (1 + 3 * a / 2) := by
        rw [show (1 + 3 * a / 2) = 1 + a + a / 2 by ring, Real.rpow_add hNp, Real.rpow_add hNp,
          Real.rpow_one]
      rw [e, Real.rpow_neg hNp.le]
    rw [mul_assoc, pt_time_eq c₂ N ((N : ℝ) ^ a) hc₂.le hNp hNa, Real.sqrt_div hc₂.le, hsq, hpow]
    have hh : (0 : ℝ) < (N : ℝ) ^ (a / 2) := Real.rpow_pos_of_pos hNp _
    field_simp
  have hK : 0 < c₀q * c₂ * Real.sqrt c₂ := mul_pos (mul_pos hc₀ hc₂) (Real.sqrt_pos.2 hc₂)
  have hq : (0 : ℝ) < 1 + 3 * a / 2 := by linarith
  refine ⟨fun N : ℕ => c₀q * (c₂ / ((N : ℝ) * (N : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt N, c, N₀,
    ⟨?_, ?_, ?_⟩, hc, ?_⟩
  · intro N hN
    have hNp := hN0 N hN
    exact mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos (div_pos hc₂ (mul_pos hNp
      (Real.rpow_pos_of_pos hNp a))) _)) (Real.sqrt_pos.2 hNp)
  · intro x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Set.mem_Ici.1 hx)
    have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
    show c₀q * (c₂ / ((y : ℝ) * (y : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt y
      < c₀q * (c₂ / ((x : ℝ) * (x : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt x
    rw [hid x (Set.mem_Ici.1 hx), hid y (Set.mem_Ici.1 hy)]
    apply mul_lt_mul_of_pos_left _ hK
    exact Real.rpow_lt_rpow_of_neg (by linarith) hxy' (by linarith)
  · have h := ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop).const_mul
      (c₀q * c₂ * Real.sqrt c₂)
    simp only [Function.comp_def, mul_zero] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hid N hN).symm
  · intro N hNN
    have key : LikelihoodTail N (barrierForce σ ζ 0) f
        (c₀q * (c₂ / ((N : ℝ) * (N : ℝ) ^ a)) ^ (3 / 2 : ℝ) * Real.sqrt N) (A * Real.sqrt ((N : ℝ) ^ a) ^ 2)
        (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)) := hkey N hNN
    have hN0' : (0 : ℝ) ≤ (N : ℝ) ^ a := Real.rpow_nonneg (Nat.cast_nonneg _) a
    rw [barrierForce_zero, Real.sq_sqrt hN0'] at key
    exact key

end ChaosF.BarrierProofs
