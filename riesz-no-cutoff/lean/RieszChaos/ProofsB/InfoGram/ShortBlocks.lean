module

public import RieszChaos.ProofsB.InfoGram.BlockScale
public import RieszChaos.Information.ShortDenseDefs

/-! # Sparse dyadic blocks along the unbounded short-time subsequence -/

@[expose] public section
namespace RieszChaos
open Set Filter
open scoped Topology

theorem infoGram_short_block_next (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (hu : ShortScaleUnbounded t) (ε D T : ℝ) (hε : 0 < ε)
    (hε' : ε≤(1:ℝ)/10000) (hD : 0≤D) (hT : 0<T) (k p n : ℕ) :
    ∃ N j : ℕ, n≤N ∧ p<j ∧ 2≤N ∧
      let m := (2^j:ℕ)
      t N ∈ fixedTimeInterval T ∧ (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(D+(k:ℝ)+1)) ∧
      ((Real.log m)^2)⁻¹ ≤ t N ∧ ((k:ℝ)+1)^2 ≤ t N*Real.log m := by
  let d := D+(k:ℝ)+1
  let q := ε/d
  have hd : 1≤d := by dsimp [d]; linarith only [hD,(show 0≤(k:ℝ) from Nat.cast_nonneg k)]
  have hd₀ : 0<d := zero_lt_one.trans_le hd
  have hq : 0<q := div_pos hε hd₀
  have hqε : q ≤ ε := div_le_self hε.le hd
  have hl₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  let B := max (2*Real.log 2) (((p:ℝ)+2)*Real.log 2)
  have hlog : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop (B/q))
  obtain ⟨n₂,hn₂⟩ := eventually_atTop.mp (ht.tendsto_zero.eventually (gt_mem_nhds (lt_min hT zero_lt_one)))
  obtain ⟨N, hN, hshort⟩ := exists_ge_of_unbounded ((shortScaleUnbounded_iff t).mp hu)
    (n+n₁+n₂+2) (2*((k:ℝ)+1)^2/q)
  have hN₂ : 2≤N := by omega
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hlogN : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have ht₀ := ht.positive N
  have htT : t N ≤ T := (hn₂ N (by omega)).le.trans (min_le_left _ _)
  have ht1 : t N ≤ 1 := (hn₂ N (by omega)).le.trans (min_le_right _ _)
  have hB : B ≤ q*Real.log (N:ℝ) := by
    have h := (div_le_iff₀ hq).mp (hn₁ N (by omega))
    rwa [mul_comm] at h
  have hb1 := (le_max_left (2*Real.log 2) (((p:ℝ)+2)*Real.log 2)).trans hB
  have hb2 := (le_max_right (2*Real.log 2) (((p:ℝ)+2)*Real.log 2)).trans hB
  obtain ⟨j,hj,hmU,hmL⟩ := infoGram_dyadic_block (q*Real.log N) (by linarith only [hb1,hl₂])
  let m := (2^j:ℕ)
  have hm : 2≤m := show 2^1 ≤ 2^j from Nat.pow_le_pow_right (by decide : 0<2) hj
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hjp : p<j := by
    have he : Real.log (m:ℝ) = (j:ℝ)*Real.log 2 := by simp [m,Nat.cast_pow,Real.log_pow]
    have hj' : ((p:ℝ)+1)*Real.log 2 ≤ (j:ℝ)*Real.log 2 := by
      change q*Real.log N-Real.log 2 ≤ Real.log (m:ℝ) at hmL
      rw [he] at hmL
      linarith only [hmL,hb2]
    have hh : ((p:ℝ)+1)≤(j:ℝ) := le_of_mul_le_mul_right hj' hl₂
    exact_mod_cast hh
  have hlogm : q/2*Real.log (N:ℝ) ≤ Real.log (m:ℝ) := by
    change q*Real.log N-Real.log 2 ≤ Real.log (m:ℝ) at hmL
    linarith only [hb1,hmL]
  have htime : ((k:ℝ)+1)^2 ≤ t N * Real.log (m:ℝ) := by
    have hs := (div_le_iff₀ hq).mp hshort
    change _ ≤ (t N*Real.log N)*q at hs
    have hhalf : ((k:ℝ)+1)^2 ≤ t N*(q/2*Real.log N) := by
      nlinarith only [hs,show t N*(q/2*Real.log N)=(t N*Real.log N)*q/2 by ring]
    exact hhalf.trans (mul_le_mul_of_nonneg_left hlogm ht₀.le)
  refine ⟨N,j,by omega,hjp,hN₂,⟨ht₀.le,htT⟩,?_ ,?_ ,?_ ,htime⟩
  · change (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000)
    rw [Real.rpow_def_of_pos hNp,← Real.exp_log hmp]
    exact Real.exp_le_exp.mpr (hmU.trans (by
      rw [mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_right (hqε.trans hε') hlogN))
  · apply infoGram_posterior_width (by omega) hm (by exact zero_le_one.trans hd)
    calc
      d*Real.log (m:ℝ) ≤ d*(q*Real.log N) := mul_le_mul_of_nonneg_left hmU hd₀.le
      _ = ε*Real.log N := by
        rw [← mul_assoc,show d*q=ε by dsimp [q]; field_simp]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hε'.trans (by norm_num : (1:ℝ)/10000 ≤ 1/100)) hlogN).trans_eq (by ring)
  · have hℓ : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤m by omega))
    have hone : (1:ℝ) ≤ ((k:ℝ)+1)^2 :=
      one_le_pow₀ (by linarith only [(show 0≤(k:ℝ) from Nat.cast_nonneg k)])
    have hmul : 1 ≤ t N * Real.log (m:ℝ) := hone.trans htime
    have hlog1 : 1≤Real.log (m:ℝ) := hmul.trans
      (mul_le_of_le_one_left hℓ ht1)
    have hs : 1≤t N*(Real.log (m:ℝ))^2 := hmul.trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hlog1 (by decide : 2≠0)) ht₀.le)
    rw [← one_div]
    exact (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hlog1))).mpr hs

end RieszChaos
