module
public import ChaosF.Section4.Proofs.PriceExteriorNear
public import ChaosF.Setting.Sanity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The exterior force, far outside the core, is independent of the
choice of its smooth cutoff profile. This permits uniform constants
although the Section 2 test is stated for a fixed profile. -/
theorem price_ext_profile_indep (χ ζ ζ' : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hζ : Cutoff ζ) (hζ' : Cutoff ζ') (ε d : ℝ) (he : 0<ε) (hd : 0<d) (hed : ε≤d/16) :
    outForce χ ζ ε d=outForce χ ζ' ε d := by
  funext x
  by_cases h : ‖x‖≤d/4
  · rw [xt_out_zero hχ hd h,xt_out_zero hχ hd h]
  · have hf : ε≤‖x‖ := by linarith [lt_of_not_ge h]
    rw [xt_out_factor,xt_out_factor,xt_coreForce_far hζ he hf,xt_coreForce_far hζ' he hf]

set_option maxHeartbeats 600000 in
theorem price_ext_row_bound {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hN : 2≤N)
    (hbig : 32+2*Cf≤(N:ℝ)) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (R : ℝ) (hR : 0<R) (hRN : (N:ℝ)⁻¹≤R) (he : 0<E.ε N) (back : Bool)
    (S : Finset (Fin N)) (Z : Config N) (i : Fin N) (t : ℝ) :
    ‖priceExtRow I E χ R back S Z t i‖≤(N:ℝ)^5 := by
  obtain ⟨ha,hb,_,_⟩ := price_step_ends ht back
  unfold priceExtRow
  dsimp only
  exact ro_row_bound hχ hE.cut hE.data he hR hN hRN hbig (ro_cl (I.from' back) (I.to' back) t)
    (fun j => I.path E back (ro_cl (I.from' back) (I.to' back) t) (Z j)) S i (iv_mem hE.data.pad_pos (ro_mem_Icc ha hb t))

set_option maxHeartbeats 650000 in
theorem price_dyad_uniform {N : ℕ} (Y : ℝ → Fin N → Pos) (M s t h : ℝ) (n : ℕ)
    (hh : 0<h) (hlen : |t-s|≤h) (hM : 0≤M)
    (hYm : ∀ i,Measurable (fun v => Y v i)) (hY : ∀ v i,‖Y v i‖≤M) :
    (∀ i,∀ v∈uIcc s t, ‖impulseVec h s v (fun u => Y u i)‖≤priceDyadS Y M s t n i) ∧
    (∀ i,priceDyadS Y M s t n i≤2*M*h) := by
  have hi (i : Fin N) (x y : ℝ) : IntervalIntegrable (fun v => Y v i) volume x y :=
    ig_ii (hYm i) (fun v _ => hY v i)
  have hlev (m k : ℕ) (i : Fin N) : ‖id_int (fun v => Y v i) s t m k‖≤M*((1/2:ℝ)^m*|t-s|) := by
    unfold id_int
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C:=M)
      (f:=fun v => Y v i) (a:=s+(k:ℝ)*(1/2:ℝ)^m*(t-s)) (b:=s+((k:ℝ)+1)*(1/2:ℝ)^m*(t-s))
      (fun v _ => hY v i)
    have heq : s+((k:ℝ)+1)*(1/2:ℝ)^m*(t-s)-(s+(k:ℝ)*(1/2:ℝ)^m*(t-s))=(1/2:ℝ)^m*(t-s) := by ring
    rw [heq,abs_mul,abs_of_nonneg (by positivity)] at h
    exact h
  have hsq (m k : ℕ) :
      ∑ i,‖id_int (fun v => Y v i) s t m k‖^2≤((N:ℝ)*M^2*h)*((1/2:ℝ)^m*|t-s|) := by
    have hcell : (1/2:ℝ)^m*|t-s|≤h := (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hlen
    calc
      _ ≤ ∑ _i : Fin N,(M*((1/2:ℝ)^m*|t-s|))^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hlev m k i) _
      _ = (N:ℝ)*(M*((1/2:ℝ)^m*|t-s|))^2 := by simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcell (show 0≤(N:ℝ)*M^2*((1/2:ℝ)^m*|t-s|) by positivity)
        nlinarith
  have hb := price_dyad_s Y hYm hM hY hi s t h hh hlen n (fun _ => M) (fun _ => hM)
    (show 0≤(N:ℝ)*M^2*h by positivity) (fun m _ _ k _ i => hlev m k i) (fun m _ _ k _ => hsq m k)
  refine ⟨?_,?_⟩
  · intro i v hv
    exact hb.1 i v hv
  · intro i
    refine (hb.2.1 i).trans ?_
    have h2 : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlen' : |t-s|≤h := hlen
    change M*|t-s|+M*(1/2:ℝ)^n*|t-s|≤2*M*h
    have h := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg (t-s)) h2) hM
    nlinarith [mul_le_mul_of_nonneg_left hlen' hM]

end ChaosF.Proofs
