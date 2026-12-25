module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.PairTailMain
public import ChaosF.Barrier.LaunchData
public import ChaosF.Barrier.Label
public import ChaosF.Barrier.Flow.Assembly
public import ChaosF.Barrier.Flow.Kernel
public import ChaosF.Barrier.PairTailTime

/-! # Section 13, B6: `tail_barrier_pair` (the single-pair bound) from `pair_tail_of` with `θ = 1`, `P = p²`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

theorem tail_barrier_pair_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p ε : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hplim : Tendsto p atTop atTop) (hε : ∀ N, 0 ≤ ε N)
    (hεlim : Tendsto (fun N : ℕ => ε N * N * p N ^ 2) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧ 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (ε N)) f (t N) (A * p N) (c * (N : ℝ)⁻¹ * p N ^ (-6 : ℤ)) := by
  have hPinf : Tendsto (fun N : ℕ => p N ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hplim
  have hcost : Tendsto (fun N : ℕ => (Real.log N ^ 2 + 1) ^ (1 - 1) / Real.sqrt (p N ^ 2) ^ 1) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hplim).congr (fun N => ?_)
    simp [Real.sqrt_sq (hp N).le]
  have hflowK : ∀ N : ℕ, 1 ≤ N → MeasurableSet (General.goodInitial (N := N) (barrierForce σ ζ (ε N))) ∧
      volume (General.goodInitial (N := N) (barrierForce σ ζ (ε N)))ᶜ = 0 ∧
      (∀ Z : Config N, Z ∈ General.goodInitial (barrierForce σ ζ (ε N)) →
        ∃! γ, General.IsEntire (barrierForce σ ζ (ε N)) Z γ) ∧
      Measurable (fun q : ℝ × Config N => General.flow (barrierForce σ ζ (ε N)) q.1 q.2) ∧
      (∀ s t (Z : Config N), General.flow (barrierForce σ ζ (ε N)) s
        (General.flow (barrierForce σ ζ (ε N)) t Z) = General.flow (barrierForce σ ζ (ε N)) (s + t) Z) ∧
      ∀ t, MeasurePreserving (General.flow (N := N) (barrierForce σ ζ (ε N)) t) volume volume := by
    intro N hN
    exact bf_flow_general _ (bf_barrierForce_of_formula (barrierForce σ ζ (ε N)) σ hσ hσ' ζ hζ (ε N)
      (hε N) (fun _ => rfl)) N hN
  have hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z := by
    intro t ht z
    apply hf.positive t
    exact ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩ 
  obtain ⟨c₀q, c₂, c, N₀, hc₀, hc₂, hc, hkey⟩ := pair_tail_of 1 (Or.inl rfl) σ hσ hσ' ζ hζ T hf.T_pos f
    (launch_of_chaos hf) hpos (labelBounds_chaos hf) (fun N => p N ^ 2) ε hPinf hε hεlim hcost A hA hflowK
  have hN0 : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < N := fun N hN => by exact_mod_cast (show 0 < N by omega)
  have hid : ∀ N : ℕ, 1 ≤ N → c₀q * (c₂ / ((N : ℝ) * p N ^ 2)) ^ (3 / 2 : ℝ) * Real.sqrt N
      = c₀q * c₂ * Real.sqrt c₂ * ((N : ℝ)⁻¹ * ((p N)⁻¹) ^ 3) := by
    intro N hN
    have hNp := hN0 N hN
    have hpN : p N ≠ 0 := (hp N).ne'
    have hNne : (N : ℝ) ≠ 0 := hNp.ne'
    rw [mul_assoc, pt_time_eq c₂ N (p N ^ 2) hc₂.le hNp (pow_pos (hp N) 2), Real.sqrt_div hc₂.le,
      Real.sqrt_sq (hp N).le]
    field_simp
  have hT0 : Tendsto (fun N : ℕ => c₀q * c₂ * Real.sqrt c₂ * ((N : ℝ)⁻¹ * ((p N)⁻¹) ^ 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => ((p N)⁻¹) ^ 3) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hplim).pow 3)
    simpa using (h1.mul h2).const_mul (c₀q * c₂ * Real.sqrt c₂)
  refine ⟨fun N : ℕ => c₀q * (c₂ / ((N : ℝ) * p N ^ 2)) ^ (3 / 2 : ℝ) * Real.sqrt N, c, N₀, ?_, ?_, hc, ?_⟩
  · intro N hN
    have hNp := hN0 N hN
    exact mul_pos (mul_pos hc₀ (Real.rpow_pos_of_pos (div_pos hc₂ (mul_pos hNp (pow_pos (hp N) 2))) _))
      (Real.sqrt_pos.2 hNp)
  · refine Tendsto.congr' ?_ hT0
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hid N hN).symm
  · intro N hNN
    have key : LikelihoodTail N (barrierForce σ ζ (ε N)) f
        (c₀q * (c₂ / ((N : ℝ) * p N ^ 2)) ^ (3 / 2 : ℝ) * Real.sqrt N) (A * Real.sqrt (p N ^ 2) ^ 1)
        (c * (N : ℝ)⁻¹ * (p N ^ 2) ^ (-3 : ℤ)) := hkey N hNN
    have ha : A * Real.sqrt (p N ^ 2) ^ 1 = A * p N := by rw [pow_one, Real.sqrt_sq (hp N).le]
    have hb : c * (N : ℝ)⁻¹ * (p N ^ 2) ^ (-3 : ℤ) = c * (N : ℝ)⁻¹ * p N ^ (-6 : ℤ) := by
      rw [← zpow_natCast (p N) 2, ← zpow_mul]; norm_num
    rw [ha, hb] at key
    exact key

end ChaosF.BarrierProofs
