module
public import ChaosF.Section7.Proofs.SignedNearScales
public import ChaosF.Section7.Proofs.SignedSpeedClasses

@[expose] public section
namespace ChaosF.S7

/-- A logarithmic number of radius and speed levels covers the true
forward impulse split on the polynomial velocity box. -/
theorem signed_actual_near_dyadics {N : ℕ} (L : Restart N) (hL : L.Outer)
    (hN : 16 ≤ N) (Cf : ℝ) (hCf : 0 ≤ Cf) (hCfN : Cf ≤ N) :
    let k₀ := (Nat.log 2 N).succ
    let v := 2*k₀+3
    let b := signedNearRadius N
    let r := fun k : ℕ => b/(2:ℝ)^k
    let U := fun k => (Finset.range (v+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
    let J := (Finset.range (k₀+1)).sigma U
    b/rr L ≤ (2:ℝ)^k₀ ∧
      (∀ k∈Finset.range (k₀+1), 2*((N:ℝ)+Cf*L.I.h) ≤ (2:ℝ)^v*(r k/L.I.h)) ∧
      (J.card:ℝ) ≤ 6*(logScale N / Real.log 2)^2 := by
  classical
  let x : ℝ := N
  let k₀ := (Nat.log 2 N).succ
  let v := 2*k₀+3
  let b := signedNearRadius N
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  have hx16 : 16 ≤ x := by change (16:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
  have hlam : scLam N = x^(0.108759:ℝ) := by norm_num [scLam,powScale,eta,x]
  have hr : rr L = x^(-0.4989675:ℝ) := by
    unfold rr dPlus
    rw [hlam,hh]
    change (x*x^(-0.219583:ℝ))^(-(1/2:ℝ))/x^(0.108759:ℝ) = _
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0,←Real.rpow_mul hx0.le,←Real.rpow_sub hx0]
    norm_num
  have hb : b = x^(-0.09:ℝ) := rfl
  have hbₕ : 1 ≤ b/L.I.h := by
    rw [hb,hh,←Real.rpow_sub hx0]
    exact Real.one_le_rpow hx (by norm_num)
  have hxk : x ≤ (2:ℝ)^k₀ := by
    have hL : N ≤ 2^k₀ := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    change (N:ℝ) ≤ (2:ℝ)^k₀
    exact_mod_cast hL
  have hln₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : (k₀:ℝ) ≤ logScale N / Real.log 2 := by
    apply (le_div_iff₀ hln₂).mpr
    have hlog₀ : (Nat.log 2 N:ℝ)*Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      change (2:ℝ)^Nat.log 2 N ≤ (N:ℝ)
      exact_mod_cast Nat.pow_log_le_self 2 (show N≠0 by omega)
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hx0.ne']
    push_cast [k₀]
    linarith
  have hNlog : (4:ℝ) ≤ logScale N/Real.log 2 := by
    apply (le_div_iff₀ hln₂).mpr
    unfold logScale RepulsiveChaos.logScale
    rw [← show Real.log ((2:ℝ)^(4:ℕ)) = 4*Real.log 2 by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    norm_num
    linarith
  change b/rr L ≤ (2:ℝ)^k₀ ∧
      (∀ k∈Finset.range (k₀+1), 2*(x+Cf*L.I.h) ≤ (2:ℝ)^v*(r k/L.I.h)) ∧
      (J.card:ℝ) ≤ _
  refine ⟨?_,?_,?_⟩
  · rw [hb,hr,←Real.rpow_sub hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx (show (-0.09:ℝ)-(-0.4989675:ℝ)≤1 by norm_num)).trans
      ((Real.rpow_one x).le.trans hxk)
  · intro k hk
    have hkk : k ≤ k₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hh₁ : L.I.h≤1 := by
      rw [hh]; exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    have hC : Cf*L.I.h ≤ x := (mul_le_of_le_one_right hCf hh₁).trans hCfN
    have hkpow : (2:ℝ)^k ≤ (2:ℝ)^k₀ := pow_le_pow_right₀ (by norm_num) hkk
    have hvpow : (2:ℝ)^v = 8*((2:ℝ)^k₀)^2 := by
      unfold v
      rw [pow_add,pow_mul',show (2:ℝ)^3=8 by norm_num]
      ring
    have hpos : (0:ℝ)<(2:ℝ)^k := by positivity
    unfold r
    rw [div_right_comm,hvpow,←mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    calc
      2*(x+Cf*L.I.h)*(2:ℝ)^k ≤ 4*((2:ℝ)^k₀)^2 := by
        calc
          _ ≤ (4*(2:ℝ)^k₀)*(2:ℝ)^k := mul_le_mul_of_nonneg_right (by linarith) hpos.le
          _ ≤ (4*(2:ℝ)^k₀)*(2:ℝ)^k₀ := mul_le_mul_of_nonneg_left hkpow (by positivity)
          _ = _ := by ring
      _ ≤ 8*((2:ℝ)^k₀)^2*(b/L.I.h) := by
        nlinarith [sq_nonneg ((2:ℝ)^k₀),
          mul_nonneg (sq_nonneg ((2:ℝ)^k₀)) (sub_nonneg.mpr hbₕ)]
  · have hcard : J.card ≤ (k₀+1)*(v+1) := by
      unfold J
      rw [Finset.card_sigma]
      calc
        _ ≤ ∑ _k ∈ Finset.range (k₀+1), (v+1) := Finset.sum_le_sum fun k _ =>
          (Finset.card_image_le).trans_eq (Finset.card_range _)
        _ = _ := by simp
    have hcardR : (J.card:ℝ) ≤ ((k₀:ℝ)+1)*((v:ℝ)+1) := by exact_mod_cast hcard
    let l := logScale N / Real.log 2
    have hl : 4≤l := hNlog
    have hv : (v:ℝ)+1 ≤ 3*l := by
      push_cast [v]
      linarith
    have hk : (k₀:ℝ)+1 ≤ 2*l := by linarith
    exact hcardR.trans ((mul_le_mul hk hv (by positivity) (by linarith)).trans_eq (by ring))

end ChaosF.S7
