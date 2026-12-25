module
public import ChaosF.Section7.Proofs.SignedActualNearDyadics

@[expose] public section
namespace ChaosF.S7

/-- One explicit polynomial mesh resolves every radius and speed class
in the actual near-impulse catalogue. -/
theorem signed_actual_near_mesh {N : ℕ} (hN : 1 ≤ N) (L : Restart N) (hL : L.Outer)
    (Cf : ℝ) :
    let x : ℝ := N
    let b := signedNearRadius N
    let k₀ := (Nat.log 2 N).succ
    let v := 2*k₀+3
    let r := fun k : ℕ => b/(2:ℝ)^k
    let U := fun k => (Finset.range (v+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
    let δ := 1/(2*Real.exp (1+Cf)*x^2)
    0<δ ∧ ∀ k∈Finset.range (k₀+1), ∀ u∈U k,
      0<r k ∧ 0<u ∧ r k≤L.I.h*u ∧ Real.exp (1+Cf)*δ≤r k ∧ Real.exp (1+Cf)*δ≤u := by
  classical
  let x : ℝ := N
  let b := signedNearRadius N
  let k₀ := (Nat.log 2 N).succ
  let v := 2*k₀+3
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let δ := 1/(2*Real.exp (1+Cf)*x^2)
  have hx : 1≤x := by change (1:ℝ)≤(N:ℝ); exact_mod_cast hN
  have hx₀ : 0<x := by linarith
  have hb : 0<b := Real.rpow_pos_of_pos hx₀ _
  have hh : L.I.h=x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
  have hh₀ : 0<L.I.h := by rw [hh]; positivity
  have hh₁ : L.I.h≤1 := by rw [hh]; exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hb' : 1/x≤b := by
    change 1/x≤x^(-0.09:ℝ)
    rw [one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hmesh : Real.exp (1+Cf)*δ=1/(2*x^2) := by unfold δ; field_simp
  have hkp : (2:ℝ)^k₀ ≤ 2*x := by
    have hlog : (2:ℝ)^Nat.log 2 N≤x := by
      change (2:ℝ)^Nat.log 2 N ≤ (N:ℝ)
      exact_mod_cast Nat.pow_log_le_self 2 (show N≠0 by omega)
    unfold k₀
    rw [pow_succ,mul_comm]
    gcongr
  refine ⟨by change 0<δ; unfold δ; positivity,?_⟩
  intro k hk u hu
  have hkk : k ≤ k₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hkpow : (2:ℝ)^k≤2*x := (pow_le_pow_right₀ (by norm_num) hkk).trans hkp
  have hk₀ : 0 < (2:ℝ)^k := by positivity
  have hr : 0<r k := by unfold r; positivity
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
  have hru : r k≤L.I.h*((2:ℝ)^j*(r k/L.I.h)) := by
    rw [show L.I.h*((2:ℝ)^j*(r k/L.I.h)) = (2:ℝ)^j*r k by field_simp]
    exact le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
  have hu₀ : 0 < (2:ℝ)^j*(r k/L.I.h) := by positivity
  have hru' := hru.trans (mul_le_of_le_one_left hu₀.le hh₁)
  have hd : Real.exp (1+Cf)*δ ≤ r k := by
    rw [hmesh]
    unfold r
    calc
      _ = (1/x)/(2*x) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hk₀ hkpow |>.trans
        (div_le_div_of_nonneg_right hb' hk₀.le)
  exact ⟨hr,hu₀,hru,hd,hd.trans hru'⟩

end ChaosF.S7
