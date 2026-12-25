module

public import ChaosF.Section7.Proofs.OutOScale
public import ChaosF.Section6.Proofs.CoarseScales

/-! # Far exterior cutoff and the outer impulse budget -/

@[expose] public section
namespace ChaosF.Proofs

open S6 S7

noncomputable def out_o_far (N : ℕ) := (N : ℝ)^(-0.06 : ℝ)

private theorem out_o_far_identities {N : ℕ} (hn : 0 < (N : ℝ)) (L : Restart N)
    (ho : L.Outer) :
    charge N * L.I.h = (N : ℝ)^(-1.219583 : ℝ) ∧
    rr L = (N : ℝ)^(-0.4989675 : ℝ) ∧
    T0 L = (N : ℝ)^(-0.5009725 : ℝ) := by
  have hqh : charge N * L.I.h = (N : ℝ)^(-1.219583 : ℝ) := by
    rw [charge, ho.1, sch1, powScale, ← Real.rpow_neg_one, ← Real.rpow_add hn]
    congr 1
    norm_num [eta]
  refine ⟨hqh, ?_, ?_⟩
  · rw [rr, ho.1]
    unfold dPlus sch1 scLam powScale
    conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hn, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
    congr 1
    norm_num [eta]
  · rw [T0, Restart.sq, hqh, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    unfold scGam powScale
    rw [← Real.rpow_add hn]
    congr 1
    norm_num [eta]

private theorem out_o_far_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x+1 := by
  have hs := Real.sq_sqrt hx
  have hh := sq_nonneg (Real.sqrt x - 1)
  linarith

theorem out_o_far_scale (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → ∀ (L : Restart N), L.Outer →
      let t := a*likelihoodScale N
      let B := 32*charge N*L.I.h/out_o_far N^2
      1 ≤ t ∧ charge N ≤ rr L ∧ rr L ≤ out_o_far N ∧ out_o_far N ≤ 1 ∧
      Real.sqrt (C*logScale N^3*charge N*L.I.h) +
        16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) ≤ T0 L/8 := by
  let D := C+1+512*(Real.sqrt a+a)
  obtain ⟨n, hsmall⟩ := pth_log_small (4*D) 0.048453 3 (by norm_num)
  obtain ⟨n', hlarge⟩ := pth_log_small (1/a) 0.100315 0 (by norm_num)
  refine ⟨max 2 (max n n'), ?_⟩
  intro N hN L ho t B
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hn₀ := zero_lt_one.trans_le hn₁
  obtain ⟨hqh, hrr, hT⟩ := out_o_far_identities hn₀ L ho
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hlog,_⟩ := coarse_scale_bounds N (by omega)
  have hl : 1 ≤ logScale N ^ 3 := one_le_pow₀ hlog
  have hL : 0 ≤ logScale N ^ 3 := zero_le_one.trans hl
  have hp : likelihoodScale N = (N : ℝ)^(0.100315 : ℝ) := by
    unfold likelihoodScale
    congr 1
    norm_num [eta]
  have ht : 1 ≤ t := by
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (0.100315 : ℝ))).mp
      (hlarge N (by omega))
    simp only [pow_zero, mul_one] at hh
    have he := mul_le_mul_of_nonneg_left hh ha.le
    rw [← mul_div_assoc, mul_one, div_self ha.ne'] at he
    change 1 ≤ a*likelihoodScale N
    rw [hp]
    linarith
  refine ⟨ht, ?_, ?_, ?_, ?_⟩
  · rw [hrr, charge, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  · rw [hrr, out_o_far]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  · unfold out_o_far
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num)
  · have hB : B = 32*(N:ℝ)^(-1.099583 : ℝ) := by
      change 32*charge N*L.I.h/out_o_far N^2 = _
      rw [mul_assoc, hqh, out_o_far, ← Real.rpow_mul_natCast hn₀.le,
        mul_div_assoc, ← Real.rpow_sub hn₀]
      congr 1
      norm_num
    have hB₂ : B^2 = 32^2*(N:ℝ)^(-2.199166 : ℝ) := by
      rw [hB, mul_pow, ← Real.rpow_mul_natCast hn₀.le]
      congr 1
      norm_num
    have htB : t*B = 32*a*(N:ℝ)^(-0.999268 : ℝ) := by
      change (a*likelihoodScale N)*B = _
      rw [hp,hB]
      calc
        _ = (32*a)*((N:ℝ)^(0.100315 : ℝ)*(N:ℝ)^(-1.099583 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hn₀]; norm_num
    have htB₂ : t*((N:ℝ)*B^2) = (32^2*a)*(N:ℝ)^(-1.098851 : ℝ) := by
      change (a*likelihoodScale N)*((N:ℝ)*B^2) = _
      rw [hp,hB₂]
      calc
        _ = (32^2*a)*(((N:ℝ)^(0.100315 : ℝ)*(N:ℝ)^(1 : ℝ))*(N:ℝ)^(-2.199166 : ℝ)) := by
          rw [Real.rpow_one]; ring
        _ = _ := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
    let X := (N:ℝ)^(-0.5494255 : ℝ)
    have hX : 0 ≤ X := Real.rpow_nonneg hn₀.le _
    have hmean : Real.sqrt (C*logScale N^3*charge N*L.I.h) ≤ (C+1)*logScale N^3*X := by
      rw [mul_assoc (C*logScale N^3), hqh, Real.sqrt_mul (mul_nonneg hC.le hL),
        Real.sqrt_eq_rpow ((N:ℝ)^(-1.219583 : ℝ)), ← Real.rpow_mul hn₀.le]
      have h₁ : Real.sqrt (C*logScale N^3) ≤ (C+1)*logScale N^3 :=
        (out_o_far_sqrt (mul_nonneg hC.le hL)).trans (by linarith)
      have h₂ : (N:ℝ)^((-1.219583 : ℝ)*(1/2)) ≤ X :=
        Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
      exact mul_le_mul h₁ h₂ (Real.rpow_nonneg hn₀.le _) (by positivity)
    have hstd : Real.sqrt (t*((N:ℝ)*B^2)) = 32*Real.sqrt a*X := by
      rw [htB₂, Real.sqrt_mul (by positivity : 0 ≤ 32^2*a), Real.sqrt_mul (by positivity : 0 ≤ (32:ℝ)^2),
        Real.sqrt_sq (by norm_num : 0 ≤ (32:ℝ)), Real.sqrt_eq_rpow ((N:ℝ)^(-1.098851 : ℝ)),
        ← Real.rpow_mul hn₀.le]
      change _ = 32*Real.sqrt a*(N:ℝ)^(-0.5494255 : ℝ)
      norm_num
    have hlin : t*B ≤ 32*a*X := by
      rw [htB]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)) (by positivity)
    have hdev := mul_le_mul_of_nonneg_left (add_le_add hstd.le hlin) (show (0:ℝ) ≤ 16 by norm_num)
    have hcut := (div_le_iff₀ (Real.rpow_pos_of_pos hn₀ (0.048453 : ℝ))).mp (hsmall N (by omega))
    have htail : 0 ≤ 512*(Real.sqrt a+a)*X := by positivity
    calc
      _ ≤ D*logScale N^3*X := by
        have he := mul_le_mul_of_nonneg_left hl htail
        dsimp [D]
        nlinarith only [hmean,hdev,he]
      _ ≤ (1/8 : ℝ)*((N:ℝ)^(0.048453 : ℝ)*X) := by
        have hh := mul_le_mul_of_nonneg_right hcut hX
        linarith
      _ = _ := by
        rw [hT, show (N:ℝ)^(0.048453 : ℝ)*X = (N:ℝ)^(-0.5009725 : ℝ) by
          dsimp [X]; rw [← Real.rpow_add hn₀]; norm_num]
        ring

end ChaosF.Proofs
