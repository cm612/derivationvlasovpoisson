module
public import ChaosF.Section7.Proofs.CurShiftStarTrim
public import ChaosF.Section7.Proofs.CurShiftCostScales
public import ChaosF.Section7.Proofs.CurShiftCubeScale
public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.Proofs
open S6 S7
set_option backward.isDefEq.respectTransparency false

theorem cur_trim_numerics (H p m b D E : ℝ) (n : ℕ)
    (hH : 1≤H) (hp : 1≤p) (hm : 0≤m) (hb : 0<b) (hm' : m≤H*b)
    (hn : (n:ℝ)≤H*p) (hD : 0≤D) (hD' : D≤H) (hE : 0≤E) (hE' : E≤1000*H) :
    let ell := b/p
    (3:ℝ)*⌈2*Real.exp 1*m/ell+2*(n:ℝ)*3⌉₊*⌈3*D*E⌉₊≤120000*H^3*p ∧
    2*Real.exp 1*m+2*(n:ℝ)*3*(ell*⌈3*D*E⌉₊)≤20000*H^3*b := by
  intro ell
  have hH0 : 0≤H := by linarith
  have hp0 : 0<p := by linarith
  have he : Real.exp 1≤3 := by linarith [Real.exp_one_lt_d9]
  have he0 := (Real.exp_pos 1).le
  have hell : 0<ell := div_pos hb hp0
  have hmb : m/ell≤H*p := by
    apply (div_le_iff₀ hell).mpr
    have h : H*p*ell=H*b := by unfold ell; field_simp
    rwa [h]
  have hHp : 1≤H*p := one_le_mul_of_one_le_of_one_le hH hp
  have hH2 : 1≤H^2 := one_le_pow₀ hH
  have hH3 : H≤H^3 := by nlinarith [mul_le_mul_of_nonneg_left hH2 hH0]
  have hce1 : (⌈2*Real.exp 1*m/ell+2*(n:ℝ)*3⌉₊:ℝ)≤13*H*p := by
    have hx : 0≤2*Real.exp 1*m/ell+2*(n:ℝ)*3 := by positivity
    have h : 2*Real.exp 1*m/ell≤6*H*p := by
      rw [mul_div_assoc]
      have H' : Real.exp 1*(m/ell)≤3*(H*p) := mul_le_mul he hmb (by positivity) (by norm_num)
      linarith
    have H' := Nat.ceil_lt_add_one hx
    linarith
  have hce2 : (⌈3*D*E⌉₊:ℝ)≤3001*H^2 := by
    have hx := Nat.ceil_lt_add_one (show 0≤3*D*E by positivity)
    have H' : D*E≤H*(1000*H) := mul_le_mul hD' hE' hE (by positivity)
    nlinarith
  have hconst : 2*Real.exp 1*m≤6*H*b := by
    have H' := mul_le_mul he hm' hm (by norm_num : (0:ℝ)≤3)
    linarith
  constructor
  · calc
      _ ≤ 3*(13*H*p)*(3001*H^2) := by gcongr
      _ = 117039*H^3*p := by ring
      _ ≤ _ := by gcongr; norm_num
  · calc
      _ ≤ 6*H*b+2*(H*p)*3*(ell*(3001*H^2)) := by gcongr
      _ = 6*H*b+18006*H^3*b := by unfold ell; field_simp; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hH3 hb.le,mul_nonneg (pow_nonneg hH0 3) hb.le]

/-- Uniform dense-shell bound: the price must only be bounded by M
and the source row by a polylog times Q. -/
theorem cur_dense_numerics (H p m b D c M E Q : ℝ) (n : ℕ)
    (hH : 1≤H) (hp : 0≤p) (hm : 0≤m) (hb : 0≤b) (hm' : m≤H*b)
    (hn : (n:ℝ)≤H*p) (hD : 0≤D) (hD' : D≤H) (hc : 0≤c) (hc' : c≤M)
    (hE : 0≤E) (hQ : 1≤Q) (hE' : E≤3*H*Q) :
    2*Real.exp 1*m+2*(n:ℝ)*3*(3*(D*c)*E)≤60*H^3*(b+p*M*Q) := by
  have hH0 : 0≤H := by linarith
  have hM0 := hc.trans hc'
  have he : Real.exp 1≤3 := by linarith [Real.exp_one_lt_d9]
  have hconst : 2*Real.exp 1*m≤6*H*b := by
    have H' := mul_le_mul he hm' hm (by norm_num : (0:ℝ)≤3)
    linarith
  have hH2 : 1≤H^2 := one_le_pow₀ hH
  have hH3 : H≤H^3 := by nlinarith [mul_le_mul_of_nonneg_left hH2 hH0]
  calc
    _ ≤ 6*H*b+2*(H*p)*3*(3*(H*M)*(3*H*Q)) := by gcongr
    _ = 6*H*b+54*H^3*(p*M*Q) := by ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hH3 hb,
      mul_nonneg (pow_nonneg hH0 3) (show 0≤p*M*Q by positivity [hc.trans hc',show 0≤Q by linarith])]

/-- The multiplier correction and q/r_c³ dominance leave the same
power saving as the near-impulse term. -/
theorem cur_shift_all_cost_scales {N : ℕ} (hN : 2≤N) {β : ℝ} (hβ : BetaRange β) :
    let h := scH N
    let r := (N:ℝ)^(-381060*eta)
    let R := scRf N
    let p := likelihoodScale N
    let b0 := (N:ℝ)*h
    let b1 := (N:ℝ)*h*r^(-(1/4:ℝ))
    let b2 := (N:ℝ)*h^2*r
    let b3 := (N:ℝ)*h*scRho N*(ff N*GG N^4)
    let Q := charge N/r^3
    1≤Q ∧ h^2*R*(b0+b1+2*p*scM β N*Q)+h*b2+b3≤
      8*(N:ℝ)^(-3135*eta)*(p*h) := by
  intro h r R p b0 b1 b2 b3 Q
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn' : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hQ : 1≤Q := by
    unfold Q charge r
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
    apply Real.one_le_rpow hn'
    norm_num [eta]
  have hff : ff N=(N:ℝ)^(-104032*eta) := by
    unfold ff scTau scRf powScale
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    congr 1
    norm_num [eta]
  have hGG : GG N=(N:ℝ)^(-96355.96*eta) := by
    unfold GG gg gz charge scTau scRf powScale
    rw [←Real.rpow_neg_one]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    congr 1
    norm_num [eta]
  have hmult : b3=(N:ℝ)^(-155521.84*eta)*(p*h) := by
    unfold b3 p h likelihoodScale scH scRho powScale
    rw [hff,hGG]
    nth_rw 1 [←Real.rpow_one (N:ℝ)]
    simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
    congr 1
    norm_num [eta]
  have hp : 0≤p*h := by unfold p h likelihoodScale scH powScale; positivity
  have h₁ := cur_shift_cost_scales hN hβ
  have h₂ := cur_shift_cube_cost hN
  dsimp only at h₁ h₂
  have h₃ : b3≤(N:ℝ)^(-3135*eta)*(p*h) := by
    rw [hmult]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num [eta])) hp
  have h₄ : (N:ℝ)*h^3*R*r^(-(1/4:ℝ))≤(N:ℝ)^(-3135*eta)*(p*h) := by
    change (N:ℝ)*h^3*R*r^(-(1/4:ℝ))=(N:ℝ)^(-28729*eta)*(p*h) at h₂
    rw [h₂]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num [eta])) hp
  have h₁' : (N:ℝ)*h^3*(R+r)+p*h^2*R*scM β N*Q≤3*(N:ℝ)^(-3135*eta)*(p*h) := by
    unfold Q
    convert h₁ using 1 <;> ring
  have hR0 : 0≤R := Real.rpow_nonneg hn.le _
  have hr0 : 0≤r := Real.rpow_nonneg hn.le _
  have hh0 : 0≤h := Real.rpow_nonneg hn.le _
  have hcost : 0≤(N:ℝ)*h^3*(R+r) := by positivity
  refine ⟨hQ,?_⟩
  unfold b0 b1 b2
  nlinarith [h₁',h₄,h₃,hcost]

end ChaosF.Proofs
