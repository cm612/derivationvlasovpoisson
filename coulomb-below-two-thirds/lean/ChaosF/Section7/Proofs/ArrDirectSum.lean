module

public import ChaosF.Section7.Proofs.ArrDirectGrid

/-! # Summation over the direct-pair classes -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

def arr_DBin (p : arr_Scales) (z u r v : ℝ) : Prop :=
  p.1.1 ∈ Icc z (2*z) ∧ u ∈ Icc p.1.2 (2*p.1.2) ∧
  p.2.1 ∈ Icc r (2*r) ∧ v ∈ Icc p.2.2 (2*p.2.2)

noncomputable def arr_DMass (N : ℕ) (p : arr_Scales) (M : ℝ) : ℝ :=
  (N:ℝ)^2 * p.1.1^2 * p.2.1 * p.1.2^3 * (M/p.2.2)

theorem arr_direct_bin_le {N : ℕ} {p : arr_Scales} {z u r v a : ℝ}
    (hz : 0 < z) (hu : 0 < p.1.2) (hy : 0 < p.2.1) (ht : 0 < p.2.2)
    (ha : u ≤ 2*a) (hb : arr_DBin p z u r v) :
    charge N/z^2 * (charge N/(r*a)*v) ≤
      charge N/z^2 * (charge N/((p.2.1/2)*(p.1.2/2))*(2*p.2.2)) := by
  have ha' : p.1.2/2 ≤ a := by linarith only [ha,hb.2.1.1]
  have hr' : p.2.1/2 ≤ r := by linarith only [hb.2.2.1.2]
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hr : 0 ≤ r := (by positivity : 0 ≤ p.2.1/2).trans hr'
  have hv := ht.trans_le hb.2.2.2.1
  have hv' := hb.2.2.2.2
  gcongr

theorem arr_direct_cost {N : ℕ} (hn : 2 ≤ N) {p : arr_Scales} {z C M : ℝ}
    (hz : 0 < z) (hu : 0 < p.1.2) (hy : 0 < p.2.1) (ht : 0 < p.2.2)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hz' : p.1.1 ∈ Icc z (2*z)) (hu' : p.1.2 ≤ 4*logScale N^2) :
    C*arr_DMass N p M * (charge N/z^2 * (charge N/((p.2.1/2)*(p.1.2/2))*(2*p.2.2))) ≤
      512*C*logScale N^4*M := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    _ = 8*C*M*p.1.2^2*p.1.1^2/z^2 := by
      unfold arr_DMass charge
      field_simp
      <;> ring
    _ ≤ 8*C*M*(4*logScale N^2)^2*(2*z)^2/z^2 := by
      have h := hz.trans_le hz'.1
      gcongr
      exact hz'.2
    _ = _ := by field_simp; ring

theorem arr_direct_sum {ι : Type*} {N : ℕ} {E : Env} {K : Finset arr_Scales}
    {z C M : ℝ} (hn : 2 ≤ N) (hg : arr_DGrid N E K) (hz : z ∈ Icc (E.ε N) (scRho N))
    (hC : 0 ≤ C) (hM : 0 ≤ M) (U : Finset ι) (u r v a : ι → ℝ)
    (hu : ∀ i∈U, u i ∈ Icc (scBf N/2) (4*logScale N^2))
    (hr : ∀ i∈U, r i ∈ Icc (scRdir N) ((N:ℝ)^6))
    (hv : ∀ i∈U, v i ∈ Icc (scTau N^2) 1)
    (ha : ∀ i∈U, u i ≤ 2*a i)
    (hb : ∀ p∈K, (((U.filter fun i => arr_DBin p z (u i) (r i) (v i)).card:ℝ)) ≤
      C*arr_DMass N p M) :
    charge N/z^2 * ∑ i∈U, charge N/(r i*a i)*v i ≤
      K.card*(512*C*logScale N^4*M) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hz' : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hn' _) hz.1
  have hR : 0 < scRdir N := by unfold scRdir scRf powScale; positivity
  have hB : 0 < scBf N/4 := div_pos (Real.rpow_pos_of_pos hn' _) (by norm_num)
  let W (p : arr_Scales) :=
    charge N/z^2 * (charge N/((p.2.1/2)*(p.1.2/2))*(2*p.2.2))
  let V (i : ι) (p : arr_Scales) := arr_DBin p z (u i) (r i) (v i)
  have hw (p) (hp : p ∈ K) : 0 ≤ W p := by
    obtain ⟨_,h₁,h₂,h₃⟩ := hg.valid p hp
    have := hR.trans_le h₂
    have := hB.trans_le h₁.1
    unfold W charge
    positivity
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i∈U, ∑ p ∈ K, if V i p then W p else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨p,hp,hbin⟩ := hg.cover z hz _ (hu i hi) _ (hr i hi) _ (hv i hi)
      obtain ⟨_,h₁,h₂,h₃⟩ := hg.valid p hp
      have h₄ : V i p := hbin
      rw [← Finset.sum_filter]
      exact (arr_direct_bin_le hz' (hB.trans_le h₁.1) (hR.trans_le h₂) h₃ (ha i hi) h₄).trans
        (Finset.single_le_sum (fun q hq => hw q (Finset.mem_filter.mp hq).1)
          (Finset.mem_filter.mpr ⟨hp,h₄⟩))
    _ ≤ ∑ _p ∈ K, 512*C*logScale N^4*M := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_,h₁,h₂,h₃⟩ := hg.valid p hp
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      by_cases hz₁ : p.1.1 ∈ Icc z (2*z)
      · exact (mul_le_mul_of_nonneg_right (hb p hp) (hw p hp)).trans
          (arr_direct_cost hn hz' (hB.trans_le h₁.1) (hR.trans_le h₂) h₃ hC hM hz₁ h₁.2)
      have he : (U.filter fun i => V i p) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun _ h => hz₁ (Finset.mem_filter.mp h).2.1
      rw [he,Finset.card_empty,Nat.cast_zero,zero_mul]
      positivity
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

end ChaosF.Proofs
