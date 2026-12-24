module

public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.S7
open S6

/-- A single conservative margin suffices for the five concentration
costs at the frozen outer scales. Even the largest projection power
and the smallest of the four tuple masses have this margin together. -/
theorem signed_impulse_rate_margins {N : ℕ} (L : Restart N) (hL : L.Outer) (hN : 1 ≤ N) :
    let x : ℝ := N
    let q := charge N
    let τ := scTau N
    let h := L.I.h
    let Γ := scGam N
    let p := pPlus h N
    let y := x^(-0.09:ℝ)
    let B := q/scRf N^2
    let W := x*τ^5*ff N
    p*Γ^2*B/W ≤ 2*x^(-0.01:ℝ) ∧
      p*Γ*L.sq*y ≤ 2*x^(-0.01:ℝ) ∧
      p*Γ^2*h*y^2 ≤ 2*x^(-0.01:ℝ) ∧
      Γ*h/τ ≤ x^(-0.01:ℝ) ∧
      Γ*q/(τ*gg N*L.sq) ≤ x^(-0.01:ℝ) := by
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have mono {a b : ℝ} (h : a ≤ b) : x^a ≤ x^b := Real.rpow_le_rpow_of_exponent_le hx h
  have hq : charge N = x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
  have hτ : scTau N = x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
  have hΓ : scGam N = x^(0.108819:ℝ) := by norm_num [scGam,powScale,eta,x]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hsq : L.sq = x^(-0.6097915:ℝ) := by
    rw [Restart.sq,hq,hh,←Real.rpow_add hx0,Real.sqrt_eq_rpow,←Real.rpow_mul hx0.le]; norm_num
  have hff : ff N = x^(-0.104032:ℝ) := by
    change x*scTau N*scRf N^2 = _
    rw [hτ,hR,←Real.rpow_mul_natCast hx0.le]
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0,←Real.rpow_add hx0]
    norm_num
  have hgg : gg N = x^(-0.096356:ℝ) := by
    rw [gg,hq,hτ,hR,←Real.rpow_mul_natCast hx0.le,←Real.rpow_add hx0,←Real.rpow_sub hx0]; norm_num
  have hB : charge N/scRf N^2 = x^(0.003838:ℝ) := by
    rw [hq,hR,←Real.rpow_mul_natCast hx0.le,←Real.rpow_sub hx0]; norm_num
  have hW : x*scTau N^5*ff N = x^(0.394998:ℝ) := by
    rw [hτ,hff,←Real.rpow_mul_natCast hx0.le]
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
  have hhc : hc L.I.h N = x^(-0.279816:ℝ) := by
    unfold hc scD scW powScale
    rw [hh,←Real.rpow_mul hx0.le,←Real.rpow_add hx0,min_eq_right]
    · norm_num [x,eta]
    · apply mono
      norm_num [eta]
  have hp : pPlus L.I.h N ≤ 2*x^(0.160548:ℝ) := by
    have hp₀ : likelihoodScale N = x^(0.100315:ℝ) := by norm_num [likelihoodScale,eta,x]
    unfold pPlus muPlus
    have he : (-0.219583:ℝ)-(-0.279816:ℝ) = 0.060233 := by norm_num
    rw [hp₀,hhc,hh,←Real.rpow_sub hx0,he]
    have h₁ : 1 ≤ x^(0.060233:ℝ) := Real.one_le_rpow hx (by norm_num)
    calc
      _ ≤ x^(0.100315:ℝ) * (x^(0.060233:ℝ)+x^(0.060233:ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) (Real.rpow_nonneg hx0.le _)
      _ = 2*(x^(0.100315:ℝ)*x^(0.060233:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hx0] <;> norm_num
  have hp' : pPlus (x^(-0.219583:ℝ)) N ≤ 2*x^(0.160548:ℝ) := by rwa [←hh]
  dsimp only
  rw [hΓ,hB,show (N:ℝ)*scTau N^5*ff N = x^(0.394998:ℝ) from hW,hsq,hh,hτ,hq,hgg]
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ 2*x^(0.160548:ℝ)*(x^(0.108819:ℝ))^(2:ℕ)*x^(0.003838:ℝ)/x^(0.394998:ℝ) := by gcongr
      _ = 2*x^(-0.012974:ℝ) := by
        rw [←Real.rpow_mul_natCast hx0.le]
        calc
          _ = 2*((x^(0.160548:ℝ)*x^(0.108819*2:ℝ)*x^(0.003838:ℝ))/x^(0.394998:ℝ)) := by ring
          _ = _ := by rw [←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_sub hx0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono (by norm_num)) (by norm_num)
  · calc
      _ ≤ 2*x^(0.160548:ℝ)*x^(0.108819:ℝ)*x^(-0.6097915:ℝ)*x^(-0.09:ℝ) := by gcongr
      _ = 2*x^(-0.4304245:ℝ) := by
        rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
        rw [←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono (by norm_num)) (by norm_num)
  · calc
      _ ≤ 2*x^(0.160548:ℝ)*(x^(0.108819:ℝ))^(2:ℕ)*x^(-0.219583:ℝ)*(x^(-0.09:ℝ))^(2:ℕ) := by gcongr
      _ = 2*x^(-0.021397:ℝ) := by
        simp only [←Real.rpow_mul_natCast hx0.le]
        rw [mul_assoc (2:ℝ),mul_assoc (2:ℝ),mul_assoc (2:ℝ)]
        rw [←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (mono (by norm_num)) (by norm_num)
  · rw [←Real.rpow_add hx0,←Real.rpow_sub hx0]
    exact mono (by norm_num)
  · rw [←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_sub hx0]
    exact mono (by norm_num)

end ChaosF.S7
