module

public import RieszChaos.ProofsB.Cut.RepRowScales
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set

noncomputable def cut_shell_count (a h : ℝ) : ℕ := Nat.log 2 ⌊h/a⌋₊

noncomputable def cut_shell_top (a h : ℝ) : ℝ := a * (2:ℝ)^cut_shell_count a h

/-- The dyadic mesh is anchored at the microscopic radius. Its largest
element is within a factor of two of the prescribed outer radius. -/
theorem cut_shell_top_bounds {a h : ℝ} (ha : 0 < a) (hh : a ≤ h) :
    0 < cut_shell_top a h ∧ cut_shell_top a h ≤ h ∧ h < 2 * cut_shell_top a h := by
  let n := ⌊h/a⌋₊
  have h₁ : 1 ≤ h/a := (le_div_iff₀ ha).2 (by simpa)
  have hn : 1 ≤ n := Nat.le_floor (by simpa using h₁)
  have hnf : (n : ℝ) ≤ h/a := Nat.floor_le (zero_le_one.trans h₁)
  have hN := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hN' : (2:ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast hN
  have hm : (2:ℝ)^Nat.log 2 n ≤ h/a := hN'.trans hnf
  have hN₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hN₂ : (n:ℝ)+1 ≤ (2:ℝ)^(Nat.log 2 n+1) := by
    exact_mod_cast (show n+1 ≤ 2^(Nat.log 2 n+1) from hN₁)
  have hh' : h/a < (2:ℝ)^(Nat.log 2 n+1) := (Nat.lt_floor_add_one (h/a)).trans_le hN₂
  refine ⟨by unfold cut_shell_top; positivity, ?_, ?_⟩
  · change a * (2:ℝ)^Nat.log 2 n ≤ h
    rw [mul_comm]
    exact (le_div_iff₀ ha).1 hm
  · have hb := (div_lt_iff₀ ha).1 hh'
    rw [pow_succ] at hb
    change h < 2 * (a * (2:ℝ)^Nat.log 2 n)
    linarith only [hb]

theorem cut_shell_radius_bounds {a h : ℝ} (ha : 0 < a) (hh : a ≤ h)
    {k : ℕ} (hk : k ≤ cut_shell_count a h) :
    a ≤ cut_shell_top a h / (2:ℝ)^k ∧ cut_shell_top a h / (2:ℝ)^k ≤ h := by
  have hpow : (2:ℝ)^k ≤ (2:ℝ)^cut_shell_count a h := pow_le_pow_right₀ (by norm_num) hk
  have hp : 0 < (2:ℝ)^k := by positivity
  have ⟨ht, htop,_⟩ := cut_shell_top_bounds ha hh
  refine ⟨(le_div_iff₀ hp).2 ?_, (div_le_self ht.le (one_le_pow₀ (by norm_num))).trans htop⟩
  exact mul_le_mul_of_nonneg_left hpow ha.le

theorem cut_coul_shell_window {N k : ℕ} (hN : 2 ≤ N)
    (hk : k ≤ cut_shell_count (signRstar scalesRowCoulomb N) (signH scalesRowCoulomb N)) :
    ∃ ζ ∈ Icc ((95:ℝ)/1000) (5457/10000),
      cut_shell_top (signRstar scalesRowCoulomb N) (signH scalesRowCoulomb N) / (2:ℝ)^k =
        (N : ℝ)^(-ζ) := by
  have hN₁ : 1 ≤ N := by omega
  have hn₁ : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have ha := signRstar_pos scalesRowCoulomb hN₁
  have hh : signRstar scalesRowCoulomb N ≤ signH scalesRowCoulomb N := by
    change (N : ℝ)^(-(scalesRowCoulomb.Rstar : ℝ)) ≤ (N : ℝ)^(-(scalesRowCoulomb.h : ℝ))
    exact Real.rpow_le_rpow_of_exponent_le hn₁.le (by norm_num [scalesRowCoulomb])
  obtain ⟨hr₁,hr₂⟩ := cut_shell_radius_bounds ha hh hk
  let r := cut_shell_top (signRstar scalesRowCoulomb N) (signH scalesRowCoulomb N) / (2:ℝ)^k
  have hr : 0 < r := ha.trans_le hr₁
  let ζ := -Real.logb (N : ℝ) r
  have hζ : (N : ℝ)^(-ζ) = r := by
    unfold ζ
    rw [neg_neg]
    exact Real.rpow_logb (zero_lt_one.trans hn₁) hn₁.ne' hr
  have eh : signH scalesRowCoulomb N = (N : ℝ)^(-((95:ℝ)/1000)) := by
    unfold signH lengthScale
    congr 1
    norm_num [scalesRowCoulomb]
  have er : signRstar scalesRowCoulomb N = (N : ℝ)^(-((5457:ℝ)/10000)) := by
    unfold signRstar lengthScale
    congr 1
    norm_num [scalesRowCoulomb]
  refine ⟨ζ, ⟨?_,?_⟩, hζ.symm⟩
  · have hle : (N : ℝ)^(-ζ) ≤ (N : ℝ)^(-((95:ℝ)/1000)) := by
      rw [hζ, ← eh]
      exact hr₂
    have he := (Real.rpow_le_rpow_left_iff hn₁).1 hle
    linarith
  · have hle : (N : ℝ)^(-((5457:ℝ)/10000)) ≤ (N : ℝ)^(-ζ) := by
      rw [hζ, ← er]
      exact hr₁
    have he := (Real.rpow_le_rpow_left_iff hn₁).1 hle
    linarith

end RieszChaos.ProofsB
