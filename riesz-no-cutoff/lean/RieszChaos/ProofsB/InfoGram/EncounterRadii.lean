module

public import RieszChaos.Proofs.TbGrid4

/-! # Logarithmically many radii above the cell scale -/

@[expose] public section
namespace RieszChaos
open Set

/-- The logarithmic lower time cutoff is above the algebraic one used to
count radii, for all sufficiently fine grids. -/
theorem infoGram_log_time_cutoff {m : ℝ} (hm : 64^4 ≤ m) :
    m ^ (-(1/2:ℝ)) ≤ ((Real.log m)^2)⁻¹ := by
  have hp : 0 < m := by linarith
  have hm1 : 1 < m := by linarith
  have hl := Real.log_pos hm1
  have hlog := Real.log_le_rpow_div hp.le (show 0 < (1/8:ℝ) by norm_num)
  have hs := pow_le_pow_left₀ hl.le hlog 2
  have he : (m^(1/8:ℝ)/(1/8:ℝ))^2 = 64*m^(1/4:ℝ) := by
    rw [div_pow,← Real.rpow_mul_natCast hp.le (1/8:ℝ) 2]
    norm_num <;> ring
  rw [he] at hs
  have hr : (64:ℝ) ≤ m^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (64:ℝ)^4) hm (by norm_num : 0 ≤ (1/4:ℝ))
    have ex : ((64:ℝ)^4)^(1/4:ℝ) = 64 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 64)]
      norm_num
    rwa [ex] at h
  have h₂ : (Real.log m)^2 ≤ m^(1/2:ℝ) := by
    have E : m^(1/4:ℝ)*m^(1/4:ℝ) = m^(1/2:ℝ) := by rw [← Real.rpow_add hp]; norm_num
    exact hs.trans ((mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq E)
  rw [Real.rpow_neg hp.le]
  exact inv_anti₀ (sq_pos_of_pos hl) h₂

/-- Uniform count of admissible geometric radii, with only the starting
grid threshold depending on the compact-set Lipschitz constants. -/
theorem infoGram_encounter_radii (k u : ℝ) (hk : 0 < k) (hu : 0 < u) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t : ℝ, (m:ℝ)^(-(1/2:ℝ)) ≤ t →
      ∃ J : ℕ, Real.log m/(4*Real.log 16) ≤ J ∧
        ∀ j < J, (16:ℝ)^j*(k/m) ∈ Icc (k/m) (u*t) := by
  let A := 4*(|Real.log k|+|Real.log u|+Real.log 16)
  have h16 := Real.log_pos (show (1:ℝ) < 16 by norm_num)
  refine ⟨⌈Real.exp A⌉₊+1,?_⟩
  intro m hm t ht
  have hmR : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmA : Real.exp A ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp A⌉₊ ≤ m by omega))
  have hlogm : A ≤ Real.log m := by
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos _) hmA
  have ht0 : 0 < t := (Real.rpow_pos_of_pos hmR _).trans_le ht
  have hlogt : -(1/2:ℝ)*Real.log m ≤ Real.log t := by
    rw [← Real.log_rpow hmR]
    exact Real.log_le_log (Real.rpow_pos_of_pos hmR _) ht
  let r₀ := k/m
  have hr₀ : 0 < r₀ := div_pos hk hmR
  let N := ⌊u*t/r₀⌋₊
  let J := Nat.log 16 N
  have hNle : (N:ℝ) ≤ u*t/r₀ := Nat.floor_le (by positivity)
  have hNlt : u*t/r₀ < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hNr : (N:ℝ)*r₀ ≤ u*t := by rwa [← le_div_iff₀ hr₀]
  have hJlt : u*t/r₀ < (16:ℝ)^(J+1) := by
    have hn : N+1 ≤ 16^(J+1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hh : (N:ℝ)+1 ≤ (16:ℝ)^(J+1) := by exact_mod_cast hn
    exact hNlt.trans_le hh
  have hlogJ := Real.log_lt_log (by positivity : 0 < u*t/r₀) hJlt
  rw [Real.log_pow] at hlogJ
  push_cast at hlogJ
  have hlogR : Real.log (u*t/r₀) = Real.log u+Real.log t+Real.log m-Real.log k := by
    have e : u*t/r₀ = u*t*m/k := by dsimp [r₀]; field_simp
    rw [e,Real.log_div (by positivity : 0 < u*t*m).ne' hk.ne',
      Real.log_mul (mul_pos hu ht0).ne' hmR.ne',Real.log_mul hu.ne' ht0.ne']
  rw [hlogR] at hlogJ
  have hlogm' : |Real.log k|+|Real.log u|+Real.log 16 ≤ Real.log m/4 := by
    dsimp only [A] at hlogm
    linarith
  refine ⟨J, (div_le_iff₀ (by positivity)).mpr ?_,?_⟩
  · linarith [le_abs_self (Real.log k),neg_le_abs (Real.log u)]
  · intro j hj
    have hNne : N ≠ 0 := by
      intro h0
      have he : J = 0 := by simp [J,h0]
      omega
    have hp : (16:ℝ)^j ≤ N := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 16) hj.le).trans
        (Nat.pow_log_le_self 16 hNne)
    exact ⟨le_mul_of_one_le_left hr₀.le (one_le_pow₀ (by norm_num)),
      (mul_le_mul_of_nonneg_right hp hr₀.le).trans hNr⟩

end RieszChaos
