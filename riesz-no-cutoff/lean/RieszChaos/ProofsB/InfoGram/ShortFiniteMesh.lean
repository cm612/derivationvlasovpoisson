module

public import RieszChaos.ProofsB.InfoGram.FiniteScale
public import RieszChaos.Information.ShortDenseDefs

/-! # A fixed-width sparse mesh when t log N stays positively separated from zero -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

set_option maxHeartbeats 900000 in
theorem fixed_short_finite_mesh (t : ℕ→ℝ) (ht : IsShortTimeNullSequence t)
    (hNo : ¬ Tendsto (shortScale t) atTop (𝓝 0))
    (ε D T : ℝ) (hε : 0<ε) (hε₁ : ε≤(1:ℝ)/10000)
    (hD : 0≤D) (hεD : ε*D≤(1:ℝ)/100) (hT : 0<T) :
    ∃ d : ℝ,0<d ∧ ∃ s b : ℕ→ℕ,StrictMono s ∧ StrictMono b ∧
      ∀ j,2≤s j ∧ 1≤b j ∧
        let m := (2^(b j):ℕ)
        t (s j)∈fixedTimeInterval T ∧ (m:ℝ)≤(s j:ℝ)^((1:ℝ)/10000) ∧
        (s j:ℝ)^(-(1:ℝ)/100)≤(m:ℝ)^(-D) ∧
        ((Real.log m)^2)⁻¹≤t (s j) ∧ d≤t (s j)*Real.log m := by
  obtain ⟨δ,hδ,s₀,hs₀,H₀⟩ := exists_subsequence_abs_ge_of_not_tendsto_zero hNo
  let d := (ε/2)*δ
  have hd : 0<d := by dsimp [d]; positivity
  let Hmesh := infoGram_finite_block_eventually ε D T hε hε₁ hD hεD hT
  have hAt : Tendsto (fun N : ℕ=>(ε/2)*Real.log (N:ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have hNext (n p : ℕ) : ∃ N j : ℕ,n<N ∧ p<j ∧ 2≤N ∧ 1≤j ∧
      let m := (2^j:ℕ)
      t N∈fixedTimeInterval T ∧ (m:ℝ)≤(N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100)≤(m:ℝ)^(-D) ∧
      ((Real.log m)^2)⁻¹≤t N ∧ d≤t N*Real.log m := by
    have hz := ht.tendsto_zero.eventually (eventually_lt_nhds hT)
    have hN : ∀ᶠ N : ℕ in atTop,n+3≤N := eventually_ge_atTop _
    have hL : ∀ᶠ N : ℕ in atTop,max (1/d) (((p:ℝ)+1)*Real.log 2) ≤ (ε/2)*Real.log (N:ℝ) :=
      hAt.eventually_ge_atTop _
    obtain ⟨i,hmesh,hit,hi,hiL⟩ := (hs₀.tendsto_atTop.eventually (Hmesh.and (hz.and (hN.and hL)))).exists
    let N := s₀ i
    have hn : n+3≤N := hi
    have hN₂ : 2≤N := by omega
    have hδN : δ≤t N*Real.log (N:ℝ) := by
      have hh := H₀ i
      change δ≤|shortScale t N| at hh
      rw [abs_of_nonneg (shortScale_nonneg_of_three_le ht (show 3≤N by omega))] at hh
      exact hh
    obtain ⟨j,hj,hmN,haN,hlog,_⟩ := hmesh
    let m := (2^j:ℕ)
    have hp : p<j := by
      have hh := ((le_max_right (1/d) (((p:ℝ)+1)*Real.log 2)).trans hiL).trans hlog
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
      have hj' := le_of_mul_le_mul_right hh (Real.log_pos (by norm_num : (1:ℝ)<2))
      exact_mod_cast hj'
    have hτ := ht.positive N
    have hGap : d≤t N*Real.log (m:ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hδN (show 0≤ε/2 by positivity)
      dsimp [d]
      exact (hh.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hlog hτ.le)
    have hld : d⁻¹≤Real.log (m:ℝ) := by
      simpa only [one_div] using ((le_max_left (1/d) _).trans hiL).trans hlog
    have hM : 0<Real.log (m:ℝ) := (inv_pos.mpr hd).trans_le hld
    have hOne : 1≤t N*(Real.log (m:ℝ))^2 := by
      have H := mul_le_mul hGap hld (inv_nonneg.mpr hd.le) (by positivity)
      rw [mul_inv_cancel₀ hd.ne',mul_assoc,←pow_two] at H
      exact H
    refine ⟨N,j,by omega,hp,hN₂,hj,⟨hτ.le,hit.le⟩,hmN,haN,?_,hGap⟩
    rw [←one_div]
    exact (div_le_iff₀ (sq_pos_of_pos hM)).mpr (by linarith)
  classical
  choose N j H using hNext
  let p (n : ℕ) : ℕ×ℕ := Nat.rec (N 0 0,j 0 0)
    (fun _ q=>(N q.1 q.2,j q.1 q.2)) n
  refine ⟨d,hd,fun n=>(p n).1,fun n=>(p n).2,
    strictMono_nat_of_lt_succ (fun n=>(H (p n).1 (p n).2).1),
    strictMono_nat_of_lt_succ (fun n=>(H (p n).1 (p n).2).2.1),?_⟩
  intro n
  cases n with
  | zero => exact (H 0 0).2.2
  | succ k => exact (H (p k).1 (p k).2).2.2

end RieszChaos.ProofsB
