module

public import RieszChaos.ProofsB.Dense.Scale
public import RieszChaos.ProofsB.InfoGram.BlockScale

/-! # Increasing dyadic meshes for the marginal observation window -/

@[expose] public section
namespace RieszChaos
open Filter
open scoped Topology

/-- The strip hypothesis turns every fixed multiple of r_N into a lower
bound for R_N, eventually. Positivity is taken from the genuine count
window, rather than cancelling division at R_N=0. -/
theorem dense_window_eventual (k : ℕ→ℕ) (r : ℕ→ℝ) (hk : ∀ N, k N≤N)
    (hFrac : Tendsto (fun N : ℕ => (k N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hr : ∀ᶠ N in atTop, 1≤r N)
    (hRatio : Tendsto (fun N=>r N/denseRN k N) atTop (𝓝 0))
    (B : ℝ) (hB : 0<B) :
    ∀ᶠ N in atTop, B*r N≤denseRN k N := by
  have hBig := hFrac.eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
  have hSmall := hRatio.eventually (gt_mem_nhds (one_div_pos.mpr hB))
  filter_upwards [eventually_ge_atTop (2:ℕ),hBig,hSmall,hr] with N hN hFrac' hR h1
  have hN' : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hNp : (0:ℝ)<N := by linarith
  have hkp : 0<(k N:ℝ) := by
    have H := (lt_div_iff₀ hNp).mp hFrac'
    linarith only [H,hNp]
  have hden : max (1:ℝ) ((N:ℝ)-(k N:ℝ)) < N :=
    max_lt hN' (sub_lt_self _ hkp)
  have hP : 0<denseRN k N := Real.log_pos ((one_lt_div (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr hden)
  have H := (div_lt_iff₀ hP).mp hR
  have H' : r N < denseRN k N / B := by
    rw [div_eq_mul_inv,mul_comm]
    simpa only [one_div] using H
  simpa only [mul_comm] using ((lt_div_iff₀ hB).mp H').le

/-- One choose-step: take a genuinely new dyadic scale, with width
m^{-(D+j+1)}, both posterior mesh constraints and the marginal projection
budget. The gain window is at least (j+1)^2 r_N. -/
theorem dense_next_sparse_window (k : ℕ→ℕ) (r : ℕ→ℝ) (hk : ∀ N, k N≤N)
    (hFrac : Tendsto (fun N : ℕ => (k N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hr : ∀ᶠ N in atTop, 1≤r N)
    (hRatio : Tendsto (fun N=>r N/denseRN k N) atTop (𝓝 0))
    (ε D : ℝ) (hε : 0<ε) (hε' : ε≤(1:ℝ)/10000) (hD : 0≤D)
    (j p n : ℕ) :
    ∃ N h : ℕ, n≤N ∧ p<h ∧ 2≤N ∧ 1≤r N ∧
      let m := (2^h:ℕ)
      (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ (m:ℝ)^(-(D+(j:ℝ)+1)) ∧
      Real.log (m:ℝ)≤denseRN k N/6 ∧ ((j:ℝ)+1)^2*r N≤Real.log (m:ℝ) := by
  let d := D+(j:ℝ)+1
  let q := ε/d
  have hd : 1≤d := by dsimp [d]; linarith only [hD,Nat.cast_nonneg (α:=ℝ) j]
  have hd₀ : 0<d := zero_lt_one.trans_le hd
  have hq : 0<q := div_pos hε hd₀
  have hqε : q≤ε := div_le_self hε.le hd
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let B := max (2*Real.log 2) (((p:ℝ)+2)*Real.log 2)
  let W := max (B/q) (2*((j:ℝ)+1)^2/q)
  have hB : 0<B := lt_of_lt_of_le (by positivity : 0<2*Real.log 2) (le_max_left _ _)
  have hW : 0<W := (div_pos hB hq).trans_le (le_max_left _ _)
  obtain ⟨N,hn,hN,hrN,hWn⟩ := ((eventually_ge_atTop n).and
    ((eventually_ge_atTop (2:ℕ)).and (hr.and
      (dense_window_eventual k r hk hFrac hr hRatio W hW)))).exists
  have hRN := (denseRN_bounds (show 1≤N by omega) (hk N))
  have hNp : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hlogN : 0≤Real.log (N:ℝ) := hRN.1.trans hRN.2
  have hB' : B≤q*denseRN k N := by
    have he := ((le_max_left (B/q) (2*((j:ℝ)+1)^2/q)).trans
      ((le_mul_of_one_le_right hW.le hrN).trans hWn))
    exact ((div_le_iff₀ hq).mp he).trans_eq (mul_comm _ _)
  have h1 := (le_max_left (2*Real.log 2) (((p:ℝ)+2)*Real.log 2)).trans hB'
  have h2 := (le_max_right (2*Real.log 2) (((p:ℝ)+2)*Real.log 2)).trans hB'
  obtain ⟨i,hi,hUp,hLow⟩ := infoGram_dyadic_block (q*denseRN k N) (by linarith)
  let m := (2^i:ℕ)
  have hm : 2≤m := show 2^1≤2^i from Nat.pow_le_pow_right (by decide : 0<2) hi
  have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
  have hpi : p < i := by
    have he : Real.log (m:ℝ) = (i:ℝ)*Real.log 2 := by simp [m,Nat.cast_pow,Real.log_pow]
    have hLow' : q*denseRN k N-Real.log 2 ≤ (i:ℝ)*Real.log 2 := by simpa [← he] using hLow
    have H : ((p:ℝ)+1)*Real.log 2 ≤ (i:ℝ)*Real.log 2 := by linarith only [h2,hLow']
    exact_mod_cast le_of_mul_le_mul_right H hlog2
  have hL : q/2*denseRN k N≤Real.log (m:ℝ) := by linarith only [h1,hLow]
  refine ⟨N,i,hn,hpi,hN,hrN,?_ ,?_ ,?_ ,?_⟩
  · change (m:ℝ)≤(N:ℝ)^((1:ℝ)/10000)
    rw [Real.rpow_def_of_pos hNp,← Real.exp_log hmp]
    exact Real.exp_le_exp.mpr (hUp.trans ((mul_le_mul hqε hRN.2 hRN.1 hε.le).trans
      ((mul_le_mul_of_nonneg_right hε' hlogN).trans_eq (mul_comm _ _))))
  · apply infoGram_posterior_width (show 1≤N by omega) hm (zero_le_one.trans hd)
    calc
      _ ≤ d*(q*denseRN k N) := mul_le_mul_of_nonneg_left hUp hd₀.le
      _ = ε*denseRN k N := by
        rw [← mul_assoc,show d*q=ε by dsimp [q]; field_simp]
      _ ≤ ε*Real.log N := mul_le_mul_of_nonneg_left hRN.2 hε.le
      _ ≤ _ := (mul_le_mul_of_nonneg_right (hε'.trans (by norm_num : (1:ℝ)/10000≤1/100)) hlogN).trans_eq
        (by ring)
  · exact hUp.trans ((mul_le_mul_of_nonneg_right (hqε.trans (hε'.trans (by norm_num : (1:ℝ)/10000≤1/6))) hRN.1).trans_eq (by ring))
  · have he := mul_le_mul_of_nonneg_right (le_max_right (B/q) (2*((j:ℝ)+1)^2/q))
      (show 0≤r N by linarith)
    have h := (div_le_iff₀ hq).mp (show 2*((j:ℝ)+1)^2*r N/q≤denseRN k N by
      simpa [div_mul_eq_mul_div] using he.trans hWn)
    exact (show ((j:ℝ)+1)^2*r N≤q/2*denseRN k N by linarith only [h]).trans hL

end RieszChaos
