module

public import RieszChaos.ProofsB.Cut.CoulShellGrid
public import RieszChaos.Estimates.MidDefs

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

/-- Power used for the independent-shell force splitting radius. -/
noncomputable def cut_sub_independent_split (ζ : ℝ) : ℝ :=
  1 - (12:ℝ)/17 * ζ

/-- Both transport errors for independent shells decay uniformly up
to the crossover radius, with room for a common exponent loss. -/
theorem cut_sub_independent_affine (ζ : ℝ) (hz : ζ ∈ Icc (0:ℝ) (17/100)) :
    let d := (73:ℝ)/1000
    let ξ := midSubXi
    let y := cut_sub_independent_split ζ
    1 - (2*ξ+d)*ζ + 1/1000 ≤ (1+d)*y ∧
    (1-d-3*ξ/2)*ζ + (1/2-d)*y + 1/1000 ≤ 1/2 := by
  intro d ξ y
  have h₁ := hz.1
  have h₂ := hz.2
  dsimp [d,ξ,y]
  unfold cut_sub_independent_split midSubXi
  constructor <;> linarith

theorem cut_sub_midpoint_exponent (ζ : ℝ) (hz : ζ ∈ Icc ((17:ℝ)/100) (5612/10000)) :
    (1:ℝ)/10000 ≤ ((73:ℝ)/1000-midSubXi/2)*ζ ∧
    (1:ℝ)/10000 ≤ ((73:ℝ)/1000+midSubXi/2)*ζ ∧
    (1:ℝ)/10000 ≤ midSubL ζ := by
  have h₁ := hz.1
  have h₂ := hz.2
  unfold midSubXi midSubL
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- The fixed-law subcritical midpoint estimates have uniform power
decay on the entire compact shell interval. -/
theorem cut_sub_midpoint_rates (ζ σ : ℝ) (hz : ζ ∈ Icc ((17:ℝ)/100) (5612/10000))
    (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    let sc := expScalesSubcritical ζ
    Real.sqrt (sc.h N) * sc.r N ^ sc.d + sc.L N * sc.H N ≤
      2 * (N : ℝ)^(-(1:ℝ)/10000) ∧
    sc.h N ^ (-(1:ℝ)/2) * sc.r N ^ sc.d + (N : ℝ)^(-σ) * sc.H N ≤
      2 * (N : ℝ)^(-min ((1:ℝ)/10000) σ) := by
  intro sc
  obtain ⟨hr,hp,hL⟩ := cut_sub_midpoint_exponent ζ hz
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hNp := zero_lt_one.trans_le hn
  have hzero : lengthScale 0 N = 1 := by simp [lengthScale]
  simp only [sc,expScalesSubcritical,expScales,neg_zero,hzero,mul_one]
  constructor
  · rw [two_mul]
    refine add_le_add ?_ ?_
    · rw [lengthScale_sqrt',lengthScale_rpow']
      unfold lengthScale
      rw [← Real.rpow_add hNp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      linarith [hp]
    · unfold lengthScale
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · rw [two_mul]
    refine add_le_add ?_ ?_
    · rw [lengthScale_rpow',lengthScale_rpow']
      unfold lengthScale
      rw [← Real.rpow_add hNp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      linarith [min_le_left ((1:ℝ)/10000) σ]
    · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [min_le_right ((1:ℝ)/10000) σ])

/-- The analogous anchored midpoint mesh starts exactly at the
microscopic radius and stops just below the independent-shell crossover. -/
theorem cut_sub_midpoint_window {N k : ℕ} (hN : 2 ≤ N)
    (hk : k ≤ cut_shell_count (signRstar scalesRowSubcritical N) ((N:ℝ)^(-((17:ℝ)/100)))) :
    ∃ ζ ∈ Icc ((17:ℝ)/100) (5612/10000),
      cut_shell_top (signRstar scalesRowSubcritical N) ((N:ℝ)^(-((17:ℝ)/100))) / (2:ℝ)^k =
        (N:ℝ)^(-ζ) := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have ha := signRstar_pos scalesRowSubcritical (show 1 ≤ N by omega)
  have hR : signRstar scalesRowSubcritical N = (N:ℝ)^(-((5612:ℝ)/10000)) := by
    unfold signRstar lengthScale
    congr 1
    norm_num [scalesRowSubcritical]
  have hah : signRstar scalesRowSubcritical N ≤ (N:ℝ)^(-((17:ℝ)/100)) := by
    rw [hR]
    exact Real.rpow_le_rpow_of_exponent_le hn.le (by norm_num)
  obtain ⟨hlo,hhi⟩ := cut_shell_radius_bounds ha hah hk
  let r := cut_shell_top (signRstar scalesRowSubcritical N) ((N:ℝ)^(-((17:ℝ)/100))) / (2:ℝ)^k
  have hp : 0 < r := ha.trans_le hlo
  let ζ := -Real.logb (N:ℝ) r
  have he : (N:ℝ)^(-ζ) = r := by
    unfold ζ
    rw [neg_neg]
    exact Real.rpow_logb (zero_lt_one.trans hn) hn.ne' hp
  refine ⟨ζ,⟨?_,?_⟩,he.symm⟩
  · have h : (N:ℝ)^(-ζ) ≤ (N:ℝ)^(-((17:ℝ)/100)) := he ▸ hhi
    have := (Real.rpow_le_rpow_left_iff hn).1 h
    linarith
  · have h : (N:ℝ)^(-((5612:ℝ)/10000)) ≤ (N:ℝ)^(-ζ) := by
      rw [he,← hR]
      exact hlo
    have := (Real.rpow_le_rpow_left_iff hn).1 h
    linarith

end RieszChaos.ProofsB
