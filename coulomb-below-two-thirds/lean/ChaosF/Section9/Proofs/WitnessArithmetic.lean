module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

theorem witness_factorial_exp (b : ℕ) (μ t : ℝ) (hμ : 0 ≤ μ)
    (hb : μ ≤ (b : ℝ) * Real.exp (-1-t)) :
    μ ^ b / (b.factorial : ℝ) ≤ Real.exp (-t * b) := by
  have hfac : 0 < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  calc
    _ ≤ ((b : ℝ)*Real.exp (-1-t))^b / (b.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hμ hb _) hfac.le
    _ = Real.exp ((-1-t)*b) * ((b : ℝ)^b / (b.factorial : ℝ)) := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      ring_nf
    _ ≤ Real.exp ((-1-t)*b) * Real.exp (b : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (b : ℝ) (by positivity) b) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem witness_scale_eventually (α : ℝ) (hα : 0 < α) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Real.log (2*(N:ℝ)) ≤ (N:ℝ)^α := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4/α) ^ (2/α))
  refine ⟨N₀, fun N hN h2 => ?_⟩
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h2r : (2:ℝ) ≤ N := by exact_mod_cast h2
  have hv : 4/α ≤ (N:ℝ)^(α/2) := by
    have hh : (4/α) ^ (2/α) ≤ (N:ℝ) := hN₀.le.trans (by exact_mod_cast hN)
    have hx := Real.rpow_le_rpow (by positivity : 0 ≤ (4/α)^(2/α)) hh (by positivity : 0 ≤ α/2)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 4/α), show 2/α*(α/2)=1 by field_simp, Real.rpow_one] at hx
  have hlog := Real.log_le_rpow_div hNpos.le (show 0 < α/2 by positivity)
  have hlog2 := Real.strictMonoOn_log.monotoneOn (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (N:ℝ) ∈ Set.Ioi 0 from hNpos) h2r
  rw [Real.log_mul (by norm_num) hNpos.ne']
  have hprod : (N:ℝ)^(α/2) * (4/α) ≤ (N:ℝ)^α := by
    calc
      _ ≤ (N:ℝ)^(α/2) * (N:ℝ)^(α/2) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by rw [← Real.rpow_add hNpos]; congr 1; ring
  linarith [show 2*((N:ℝ)^(α/2)/(α/2))=(N:ℝ)^(α/2)*(4/α) by ring]


theorem witness_tail_numeric (N b : ℕ) (C κ A μ p K : ℝ)
    (hN : 2 ≤ N) (hκ : 0 < κ) (hA : 0 ≤ A) (hμ : 0 ≤ μ)
    (hC : Real.exp 1 ≤ C) (hp : 0 ≤ p) (hK : K = κ*C/2)
    (hb : C*(A+p/Real.log (2*(N:ℝ))+(N:ℝ)^κ*μ) ≤ b) :
    μ^b/(b.factorial:ℝ) ≤ Real.exp (-K*(A*Real.log (2*(N:ℝ))+p)) := by
  let L := Real.log (2*(N:ℝ))
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := by positivity
  have hL : 0 < L := Real.log_pos (by linarith)
  have hCpos : 0 < C := (Real.exp_pos _).trans_le hC
  have hnκ : 0 ≤ (N:ℝ)^κ := by positivity
  have hnlog : L/2 ≤ Real.log (N:ℝ) := by
    dsimp [L]
    rw [Real.log_mul (by norm_num) hNp.ne']
    have hh := Real.strictMonoOn_log.monotoneOn (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (N:ℝ) ∈ Set.Ioi 0 from hNp) hNr
    linarith
  have hpow : Real.exp (κ*L/2) ≤ (N:ℝ)^κ := by
    rw [Real.rpow_def_of_pos hNp]
    exact Real.exp_le_exp.mpr (by nlinarith)
  change C*(A+p/L+(N:ℝ)^κ*μ) ≤ b at hb
  have hmul : Real.exp (1+κ*L/2)*μ ≤ b := by
    rw [Real.exp_add]
    calc
      _ ≤ C*((N:ℝ)^κ*μ) := by
        rw [mul_assoc]
        gcongr
      _ ≤ _ := by
        apply le_trans _ hb
        gcongr
        linarith [div_nonneg hp hL.le]
  have hm : μ ≤ (b:ℝ)*Real.exp (-1-κ*L/2) := by
    have hpos := Real.exp_pos (1+κ*L/2)
    have hh := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(1+κ*L/2))).le
    rw [show Real.exp (1+κ*L/2)*μ*Real.exp (-(1+κ*L/2)) =
      μ*(Real.exp (1+κ*L/2)*Real.exp (-(1+κ*L/2))) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hh
    simpa only [neg_add_rev, add_comm, sub_eq_add_neg] using hh
  apply (witness_factorial_exp b μ (κ*L/2) hμ hm).trans
  apply Real.exp_le_exp.mpr
  have hb' : C*(A+p/L) ≤ b := by
    apply le_trans _ hb
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hnκ hμ)) hCpos.le
  have hh := mul_le_mul_of_nonneg_right hb' hL.le
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hL.ne'] at hh
  rw [hK]
  nlinarith [mul_le_mul_of_nonneg_left hh hκ.le]

end ChaosF.Proofs
