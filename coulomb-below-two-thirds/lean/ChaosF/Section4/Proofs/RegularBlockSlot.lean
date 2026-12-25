module
public import ChaosF.Section4.Proofs.FdiffInnerGrid

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The exact nested partition makes every inner step a subinterval
of one (possibly shortened) block. -/
theorem regular_block_slot (T : ℝ) (N : ℕ) (te : ℝ) (j : ℕ)
    (hl : 0 < innerLen T N) (hB : 0<blockLen T N)
    (hparts : blockLen T N=(↑(nOuter T N * nInner T N):ℝ)*innerLen T N)
    (hj : j<nSteps (innerLen T N) te) :
    let l := ⌊startOf (innerLen T N) j/blockLen T N⌋₊
    l<nSteps (blockLen T N) te ∧
    ∀ t∈Icc (startOf (innerLen T N) j) (endOf (innerLen T N) te j),
      t-startOf (blockLen T N) l∈Icc 0 (endOf (blockLen T N) te l-startOf (blockLen T N) l) := by
  intro l
  let k := nOuter T N*nInner T N
  have hk : 0<k := by
    by_contra! h
    have hk0 : k=0 := by omega
    rw [show nOuter T N*nInner T N=k from rfl,hk0] at hparts
    simp at hparts
    linarith
  have hstart : 0≤startOf (innerLen T N) j := by unfold startOf; positivity
  have hl₁ : (l:ℝ)≤startOf (innerLen T N) j/blockLen T N := Nat.floor_le (div_nonneg hstart hB.le)
  have hl₂ : startOf (innerLen T N) j/blockLen T N<(l:ℝ)+1 := Nat.lt_floor_add_one _
  have h1 : startOf (blockLen T N) l≤startOf (innerLen T N) j := (le_div_iff₀ hB).mp hl₁
  have h2 : startOf (innerLen T N) j<((l:ℝ)+1)*blockLen T N := (div_lt_iff₀ hB).mp hl₂
  have hjlt : startOf (innerLen T N) j<te := (lt_div_iff₀ hl).mp (Nat.lt_ceil.mp hj)
  have hlend : ((j:ℝ)+1)*innerLen T N≤((l:ℝ)+1)*blockLen T N := by
    have hjk : (j:ℝ)<((l:ℝ)+1)*(k:ℝ) := by
      rw [hparts] at h2
      unfold startOf at h2
      exact lt_of_mul_lt_mul_right (by simpa only [mul_assoc] using h2) hl.le
    have hjk' : j<(l+1)*k := by exact_mod_cast hjk
    have hjk'' : j+1≤(l+1)*k := by omega
    rw [hparts]
    have h := mul_le_mul_of_nonneg_right (show (j:ℝ)+1≤((l:ℝ)+1)*(k:ℝ) by exact_mod_cast hjk'') hl.le
    nlinarith
  refine ⟨Nat.lt_ceil.mpr ((lt_div_iff₀ hB).mpr (h1.trans_lt hjlt)),?_⟩
  intro t ht
  refine ⟨by linarith [ht.1],?_⟩
  have hte : t≤te := ht.2.trans (min_le_right _ _)
  have htB : t≤((l:ℝ)+1)*blockLen T N := ht.2.trans ((min_le_left _ _).trans hlend)
  unfold endOf
  linarith [le_min htB hte]
end ChaosF.Proofs
