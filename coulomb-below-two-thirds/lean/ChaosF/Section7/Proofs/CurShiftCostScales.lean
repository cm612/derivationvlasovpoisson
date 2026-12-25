module
public import ChaosF.Section7.Proofs.CurScaledExponents

@[expose] public section
namespace ChaosF.Proofs

/-- The three current-shift costs have a common saving of (3135\eta)
against (ph), uniformly at the upper endpoint of the allowed beta
range. The near term (Nh^3r_c) is the limiting one. -/
theorem cur_shift_cost_scales {N : ℕ} (hN : 2≤N) {β : ℝ} (hβ : BetaRange β) :
    let h := scH N
    let r := (N:ℝ)^(-381060*eta)
    let R := scRf N
    let p := likelihoodScale N
    (N:ℝ)*h^3*(R+r)+p*h^2*R*scM β N*charge N/r^3≤
      3*(N:ℝ)^(-3135*eta)*(p*h) := by
  intro h r R p
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hprod (x y : ℝ) : (N:ℝ)*(N:ℝ)^x*(N:ℝ)^y=(N:ℝ)^(1+x+y) := by
    rw [Real.rpow_add hn,Real.rpow_add hn,Real.rpow_one]
  have h₁ : (N:ℝ)*h^3*R=(N:ℝ)^(-123994*eta)*(p*h) := by
    unfold h R p scH scRf powScale likelihoodScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,hprod]
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    congr 1; norm_num [eta]
  have h₂ : (N:ℝ)*h^3*r=(N:ℝ)^(-3135*eta)*(p*h) := by
    unfold h r p scH powScale likelihoodScale
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,hprod]
    rw [←Real.rpow_add hn,←Real.rpow_add hn]
    congr 1; norm_num [eta]
  have h₃ : p*h^2*R*scM β N*charge N/r^3≤(N:ℝ)^(-141619*eta)*(p*h) := by
    have he : scM β N≤(N:ℝ)^(478000*eta) := by
      unfold scM coreRadius charge
      rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_sub hn]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      norm_num [eta]
      linarith [hβ.2]
    calc
      _ ≤ p*h^2*R*(N:ℝ)^(478000*eta)*charge N/r^3 := by gcongr <;> simp only [p,h,R,likelihoodScale,scH,scRf,powScale,charge] <;> positivity
      _ = _ := by
        unfold p h R r likelihoodScale scH scRf powScale charge
        rw [←Real.rpow_neg_one]
        simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
        congr 1
        norm_num [eta]
  rw [mul_add,h₁,h₂]
  have hp : 0≤p*h := by unfold p h likelihoodScale scH powScale; positivity
  have hv₁ : (N:ℝ)^(-123994*eta)≤(N:ℝ)^(-3135*eta) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hv₃ : (N:ℝ)^(-141619*eta)≤(N:ℝ)^(-3135*eta) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have H₁ := mul_le_mul_of_nonneg_right hv₁ hp
  have H₃ := h₃.trans (mul_le_mul_of_nonneg_right hv₃ hp)
  linarith

end ChaosF.Proofs
