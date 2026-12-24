module
public import ChaosF.Section4.Proofs.FdiffScalarScales
public import ChaosF.Section4.Proofs.PriceImpulseScalars

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem fdiff_sqrt_mixed (N : ℕ) (h x y : ℝ) (hh : 0≤h) (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x*h)*Real.sqrt (y*(N:ℝ))≤(1+x)*(1+y)*Real.sqrt ((N:ℝ)*h) := by
  have h1 : Real.sqrt x≤1+x := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  have h2 : Real.sqrt y≤1+y := (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  rw [Real.sqrt_mul hx,Real.sqrt_mul hy,Real.sqrt_mul (by positivity : (0:ℝ)≤N)]
  calc
    _ = Real.sqrt x*Real.sqrt y*(Real.sqrt (N:ℝ)*Real.sqrt h) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)

theorem fdiff_final_scale_combine {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (hN : 2≤N) (hI : I.Inner)
    (Cl Cf₁ Ccut Cs Cp Cpair : ℝ) (hCl : 0≤Cl) (hCf₁ : 0≤Cf₁) (hCcut : 0≤Ccut)
    (hCs : 0≤Cs) (hCp : 0≤Cp) (hCpair : 0≤Cpair)
    (ml mf mp mc : ℕ)
    (Fsum Nsum Msum : ℝ)
    (hfar : Fsum≤2*Cf₁*I.h^2*Real.sqrt ((Cl*logScale N^ml)*I.h)*Real.sqrt ((Cf₁*logScale N^mf)*(N:ℝ)))
    (hnear : Nsum≤Cpair*logScale N^mc*
      (1792*logScale N*(Cl*logScale N^ml)*I.h+
        128*(2*(Cl*logScale N^ml)*(I.h*Real.sqrt ((N:ℝ)*I.h^3)))+
        (1+2*Cf)*2*Cp*logScale N^mp*(I.h*CPlus (E.ε N) I.h I.d N)+
        12*Cs*(1+Cl*logScale N^ml)^3*logScale N*(I.h*Real.sqrt ((N:ℝ)*I.h^3))+
        2*Omega (E.ε N) I.h N*(Cl*logScale N^ml)*((Cl*logScale N^ml)*(I.h*likelihoodScale N*(charge N/I.d^2+I.h)))))
    (hmiss : Msum≤Ccut*(Cl*logScale N^ml)*(I.h*likelihoodScale N*(charge N/I.d^2+I.h))) :
    let Epow := mc+3*ml+mf+mp+2
    let CC := 2*Cf₁*(1+Cl)*(1+Cf₁)+Ccut*Cl+
      Cpair*(1792*Cl+256*Cl+(1+2*Cf)*2*Cp+12*Cs*(1+Cl)^3+2*Cl^2)+1
    Fsum+Nsum+Msum≤CC*logScale N^Epow*(I.h*CPlus (E.ε N) I.h I.d N) := by
  dsimp only
  let L := logScale N
  let Λ := Cl*L^ml
  let p := likelihoodScale N
  let Ω := Omega (E.ε N) I.h N
  let W := I.h*CPlus (E.ε N) I.h I.d N
  let H := I.h*Real.sqrt ((N:ℝ)*I.h^3)
  let m := mc+3*ml+mf+mp+2
  have hL : 1≤L := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hL0 : 0≤L := by linarith
  have hLpow (k : ℕ) : 1≤L^k := one_le_pow₀ hL
  have hpow (k l : ℕ) (hkl : k≤l) : L^k≤L^l := pow_le_pow_right₀ hL hkl
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN (Or.inl hI)
  have hCf := hE.data.C_pos
  have hΛ : 0≤Λ := by unfold Λ; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  have hp : 0≤p := by unfold p likelihoodScale; positivity
  have hΩ : 1≤Ω := (price_omega_range I E hE hN (Or.inl hI)).1
  have hA : 0 ≤ scD N*likelihoodScale N^(1/3:ℝ) := by unfold scD likelihoodScale; positivity
  have hY : 0≤p*Ω*I.h*(a0 I.d N+I.h) := by unfold a0; positivity
  have hH : 0≤H := by unfold H; positivity
  have hDecomp : W=H+p*Ω*I.h*(a0 I.d N+I.h) := by unfold W H CPlus p Ω; ring
  have hHW : H≤W := by rw [hDecomp]; linarith
  have hW : 0≤W := hH.trans hHW
  have hhW : I.h≤W := by
    have hh' := (fdiff_inner_scale I E hE hN hI).2
    rw [←fdiff_sqrt_identity I.h hh.le] at hh'
    exact hh'.trans hHW
  have hmissW : Ω*(I.h*p*(charge N/I.d^2+I.h))≤W := by
    have h1 : charge N/I.d^2+I.h≤a0 I.d N+I.h := by unfold a0; linarith
    rw [hDecomp]
    exact (by calc
      _ = p*Ω*I.h*(charge N/I.d^2+I.h) := by ring
      _ ≤ p*Ω*I.h*(a0 I.d N+I.h) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := by linarith)
  have hmissW' : I.h*p*(charge N/I.d^2+I.h)≤W :=
    (le_mul_of_one_le_left (by positivity) hΩ).trans hmissW
  have h1Λ : 1+Λ≤(1+Cl)*L^ml := by unfold Λ; nlinarith [hLpow ml]
  have hm1 : 1+Cf₁*L^mf≤(1+Cf₁)*L^mf := by nlinarith [hLpow mf]
  have hfar' : Fsum≤2*Cf₁*(1+Cl)*(1+Cf₁)*L^(ml+mf)*W := by
    refine hfar.trans ?_
    calc
      _ ≤ 2*Cf₁*I.h^2*((1+Λ)*(1+Cf₁*L^mf)*Real.sqrt ((N:ℝ)*I.h)) := by
        have hh' := fdiff_sqrt_mixed N I.h Λ (Cf₁*L^mf) hh.le hΛ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hh' (show 0≤2*Cf₁*I.h^2 by positivity)]
      _ ≤ 2*Cf₁*I.h^2*(((1+Cl)*L^ml)*((1+Cf₁)*L^mf)*Real.sqrt ((N:ℝ)*I.h)) := by
        gcongr
      _ = 2*Cf₁*(1+Cl)*(1+Cf₁)*L^(ml+mf)*H := by unfold H; rw [fdiff_sqrt_identity I.h hh.le,pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHW (by positivity)
  have hmiss' : Msum≤Ccut*Cl*L^ml*W := hmiss.trans ((mul_le_mul_of_nonneg_left hmissW' (show 0≤Ccut*(Cl*L^ml) by positivity)).trans_eq (by ring))
  let D := 1792*Cl+256*Cl+(1+2*Cf)*2*Cp+12*Cs*(1+Cl)^3+2*Cl^2
  let k := 3*ml+mp+1
  have hnear' : Nsum≤Cpair*D*L^(mc+k)*W := by
    refine hnear.trans ?_
    have j1 : 1792*L*Λ*I.h≤1792*Cl*L^k*W := by
      calc
        _ ≤ 1792*L*Λ*W := mul_le_mul_of_nonneg_left hhW (by positivity)
        _ = 1792*Cl*L^(ml+1)*W := by unfold Λ; rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold k; omega)) (by positivity)) hW
    have j2 : 128*(2*Λ*H)≤256*Cl*L^k*W := by
      calc
        _ ≤ 128*(2*Λ*W) := by gcongr
        _ = 256*Cl*L^ml*W := by unfold Λ; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold k; omega)) (by positivity)) hW
    have j3 : (1+2*Cf)*2*Cp*L^mp*W≤(1+2*Cf)*2*Cp*L^k*W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold k; omega)) (by positivity)) hW
    have j4 : 12*Cs*(1+Λ)^3*L*H≤12*Cs*(1+Cl)^3*L^k*W := by
      calc
        _ ≤ 12*Cs*((1+Cl)*L^ml)^3*L*W := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1Λ 3) (by positivity)) hL0) hHW hH (by positivity)
        _ = 12*Cs*(1+Cl)^3*L^(ml*3+1)*W := by rw [mul_pow,←pow_mul,pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold k; omega)) (by positivity)) hW
    have j5 : 2*Ω*Λ*(Λ*(I.h*p*(charge N/I.d^2+I.h)))≤2*Cl^2*L^k*W := by
      calc
        _ = 2*Λ^2*(Ω*(I.h*p*(charge N/I.d^2+I.h))) := by ring
        _ ≤ 2*Λ^2*W := mul_le_mul_of_nonneg_left hmissW (by positivity)
        _ = 2*Cl^2*L^(ml*2)*W := by unfold Λ; rw [mul_pow,←pow_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold k; omega)) (by positivity)) hW
    have htotal : 1792*L*Λ*I.h+128*(2*Λ*H)+(1+2*Cf)*2*Cp*L^mp*W+
      12*Cs*(1+Λ)^3*L*H+2*Ω*Λ*(Λ*(I.h*p*(charge N/I.d^2+I.h)))≤D*L^k*W := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add j1 j2) j3) j4) j5).trans_eq (by unfold D; ring)
    change Cpair*L^mc*(_+_+_+_+_)≤_
    exact (mul_le_mul_of_nonneg_left htotal (by positivity)).trans_eq (by rw [pow_add]; ring)
  have hf : Fsum≤2*Cf₁*(1+Cl)*(1+Cf₁)*L^m*W := hfar'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold m; omega)) (by positivity)) hW)
  have hm : Msum≤Ccut*Cl*L^m*W := hmiss'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold m; omega)) (by positivity)) hW)
  have hn : Nsum≤Cpair*D*L^m*W := hnear'.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow _ _ (by unfold m k; omega)) (by unfold D; positivity)) hW)
  refine (add_le_add (add_le_add hf hn) hm).trans ?_
  calc
    _ = (2*Cf₁*(1+Cl)*(1+Cf₁)+Ccut*Cl+Cpair*D)*L^m*W := by ring
    _ ≤ (2*Cf₁*(1+Cl)*(1+Cf₁)+Ccut*Cl+Cpair*D+1)*L^m*W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (by positivity)) hW
    _ = _ := rfl
end ChaosF.Proofs
