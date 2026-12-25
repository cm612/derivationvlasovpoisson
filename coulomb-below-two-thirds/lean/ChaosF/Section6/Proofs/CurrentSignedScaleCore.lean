module
public import ChaosF.Section4.Proofs.FrameOmitScaleCore
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

noncomputable def curSigR (N : ℕ) : ℝ := ((N:ℝ)*scH N)^(-(1/2:ℝ))*powScale (-11500) N

/-- Raw numerical margins of the protected current comparison;
the variance margin is the limiting one. -/
theorem cur_sig_raw (N : ℕ) (hN : 2≤N) (β : ℝ) (hβ : BetaRange β) :
    let h := scH N
    let r := curSigR N
    let Δ := h^2*charge N/r^2
    let B := charge N/scRf N^2
    let M := charge N/(coreRadius β N)^2
    let W := (N:ℝ)*h^2*charge N/r
    let p := likelihoodScale N
    let J := charge N*scRho N/scRf N^2
    let loss := scRf N/powScale (-90000) N+(scRho N/scRf N)^8
    r=(N:ℝ)^(-0.381060:ℝ) ∧ Δ=(N:ℝ)^(-0.759640:ℝ) ∧
      M*Δ*W≤(N:ℝ)^(-0.000895:ℝ)*(p*h^2) ∧
      charge N/coreRadius β N≤(N:ℝ)^(-0.000120:ℝ)*h ∧
      (N:ℝ)*h*scRho N*loss+p*J≤3*(N:ℝ)^(-0.077985:ℝ)*(p*h) ∧
      frameOmitPPlus h N*charge N*h*((N:ℝ)*h+p*B/r^2)≤
        6*(N:ℝ)^(-0.395536:ℝ)*((N:ℝ)*h*charge N/r) ∧
      frameOmitPPlus h N*charge N*h^2*((N:ℝ)*h)*((N:ℝ)*h+p*B/r^2)≤
        6*(N:ℝ)^(-0.037476:ℝ)*((N:ℝ)*h*charge N/r)^2 := by
  intro h r Δ B M W p J loss
  let x : ℝ := N
  have hx : 1≤x := by
    change (1:ℝ)≤(N:ℝ)
    exact_mod_cast (show 1≤N by omega)
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hq : charge N=x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
  have hh : h=x^(-0.260880:ℝ) := by norm_num [h,scH,powScale,eta,x]
  have hR : scRf N=x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hρ : scRho N=x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hb : powScale (-90000) N=x^(-0.09:ℝ) := by norm_num [powScale,eta,x]
  have hp : p=x^(0.100315:ℝ) := by norm_num [p,likelihoodScale,eta,x]
  have he : coreRadius β N=x^(-β) := rfl
  have hNh : (N:ℝ)*h=x^(0.739120:ℝ) := by
    change x*h=_
    rw [hh]
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0]
    norm_num
  have hr : r=x^(-0.381060:ℝ) := by
    unfold r curSigR
    change ((N:ℝ)*h)^(-(1/2:ℝ))*powScale (-11500) N=_
    rw [hNh,←Real.rpow_mul hx0.le,show powScale (-11500) N=x^(-0.011500:ℝ) by norm_num [powScale,eta,x],←Real.rpow_add hx0]
    norm_num
  have hΔ : Δ=x^(-0.759640:ℝ) := by
    unfold Δ
    rw [hh,hq,hr,←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_add hx0,
      ←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_sub hx0]
    norm_num
  have hB : B=x^(0.003838:ℝ) := by
    unfold B
    rw [hq,hR,←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_sub hx0]
    norm_num
  have hM : M≤x^(0.478:ℝ) := by
    unfold M
    rw [hq,he,←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_sub hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hβ.2])
  have hW : W=x^(-0.140700:ℝ) := by
    unfold W
    change x*h^2*charge N/r=_
    rw [hh,hq,hr,←Real.rpow_natCast,←Real.rpow_mul hx0.le]
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_sub hx0]
    norm_num
  have hph2 : p*h^2=x^(-0.421445:ℝ) := by
    rw [hp,hh,←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_add hx0]
    norm_num
  have hcap : charge N/coreRadius β N≤x^(-0.261:ℝ) := by
    rw [hq,he,←Real.rpow_sub hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith [hβ.2])
  have hJ : J=x^(-0.561913:ℝ) := by
    unfold J
    rw [hq,hρ,hR,←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_add hx0,←Real.rpow_sub hx0]
    norm_num
  have hloss₁ : scRf N/powScale (-90000) N=x^(-0.411919:ℝ) := by rw [hR,hb,←Real.rpow_sub hx0]; norm_num
  have hloss₂ : (scRho N/scRf N)^8=x^(-0.510656:ℝ) := by
    rw [hρ,hR,←Real.rpow_sub hx0,←Real.rpow_natCast,←Real.rpow_mul hx0.le]
    norm_num
  have hloss : loss≤2*x^(-0.411919:ℝ) := by
    unfold loss
    rw [hloss₁,hloss₂]
    linarith [Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (-0.510656:ℝ)≤-0.411919)]
  have hNhρ : (N:ℝ)*h*scRho N=x^(0.173369:ℝ) := by rw [hNh,hρ,←Real.rpow_add hx0]; norm_num
  have hph : p*h=x^(-0.160565:ℝ) := by rw [hp,hh,←Real.rpow_add hx0]; norm_num
  have hP : frameOmitPPlus h N≤3*x^(0.119251:ℝ) := by
    simpa only [h,x,show (119251:ℝ)*eta=0.119251 from by norm_num [eta]] using (frame_omit_pplus_num_le N hN).2
  have hPb : p*B/r^2=x^(0.866273:ℝ) := by
    rw [hp,hB,hr,←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_add hx0,←Real.rpow_sub hx0]
    norm_num
  have hsum : (N:ℝ)*h+p*B/r^2≤2*x^(0.866273:ℝ) := by
    rw [hNh,hPb]
    linarith [Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (0.739120:ℝ)≤0.866273)]
  have hTgt : (N:ℝ)*h*charge N/r=x^(0.120180:ℝ) := by rw [hNh,hq,hr,←Real.rpow_add hx0,←Real.rpow_sub hx0]; norm_num
  have hsum0 : 0≤(N:ℝ)*h+p*B/r^2 := by rw [hNh,hPb]; positivity
  have hh0 : 0≤h := by rw [hh]; positivity
  refine ⟨hr,hΔ,?_,?_,?_,?_,?_⟩
  · rw [hΔ,hW,hph2]
    calc
      _ ≤ x^(0.478:ℝ)*x^(-0.759640:ℝ)*x^(-0.140700:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
  · rw [hh,←Real.rpow_add hx0,show (-0.000120:ℝ)+(-0.260880)=-0.261 by norm_num]
    exact hcap
  · rw [hph,hNhρ,hp,hJ]
    calc
      _ ≤ x^(0.173369:ℝ)*(2*x^(-0.411919:ℝ))+x^(0.100315:ℝ)*x^(-0.561913:ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hloss (by positivity)) le_rfl
      _ = 2*x^(-0.238550:ℝ)+x^(-0.461598:ℝ) := by
        rw [show x^(0.173369:ℝ)*(2*x^(-0.411919:ℝ))=2*(x^(0.173369:ℝ)*x^(-0.411919:ℝ)) by ring,
          ←Real.rpow_add hx0,←Real.rpow_add hx0]; norm_num
      _ ≤ 3*x^(-0.238550:ℝ) := by linarith [Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (-0.461598:ℝ)≤-0.238550)]
      _ = _ := by rw [mul_assoc,←Real.rpow_add hx0]; norm_num
  · rw [hTgt]
    calc
      _ ≤ (3*x^(0.119251:ℝ))*charge N*h*(2*x^(0.866273:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by unfold charge; positivity))
          hh0) hsum hsum0
          (by rw [hq,hh]; positivity)
      _ = _ := by
        rw [hq,hh]
        rw [show 3*x^(0.119251:ℝ)*x^(-1:ℝ)*x^(-0.260880:ℝ)*(2*x^(0.866273:ℝ))=
          6*(x^(0.119251:ℝ)*x^(-1:ℝ)*x^(-0.260880:ℝ)*x^(0.866273:ℝ)) by ring]
        change 6*(x^(0.119251:ℝ)*x^(-1:ℝ)*x^(-0.260880:ℝ)*x^(0.866273:ℝ))=
          6*x^(-0.395536:ℝ)*x^(0.120180:ℝ)
        rw [mul_assoc (6:ℝ),←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0]
        congr 2 <;> norm_num
  · rw [hTgt]
    calc
      _ ≤ (3*x^(0.119251:ℝ))*charge N*h^2*((N:ℝ)*h)*(2*x^(0.866273:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hP (by unfold charge; positivity)) (sq_nonneg h))
          (by rw [hNh]; positivity)) hsum hsum0 (by rw [hNh,hq,hh]; positivity)
      _ = _ := by
        rw [hq,hNh,hh]
        rw [←Real.rpow_natCast,←Real.rpow_mul hx0.le,←Real.rpow_natCast,←Real.rpow_mul hx0.le]
        have hmul (a b c d e : ℝ) : 3*a*b*c*d*(2*e)=6*(a*b*c*d*e) := by ring
        rw [hmul,←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0,
          mul_assoc (6:ℝ),←Real.rpow_add hx0]
        congr 2 <;> norm_num

end ChaosF.Proofs
