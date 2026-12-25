module
public import ChaosF.Section4.Proofs.ContactStepRates

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- Numerical budget for one speed-class step test, with no power loss.
The only N-dependent smallness required of the signed constant C is that
the jump charge be absorbable. -/
theorem contact_step_cost (N : ℕ) (hN : 1≤N) (β CR C Ce : ℝ) (hβ : BetaRange β)
    (hCR : 1≤CR) (hC : 0≤C) (hCe : 0≤Ce)
    (P : Work.Pars) (hW : P.U=scW N) (hε : P.ε=coreRadius β N)
    (hk0 : 0≤P.k) (hk : P.k≤CR*likelihoodScale N)
    (B G Price Ext : ℝ) (hB : 1≤B) (hG : 0≤G) (hPrice : 0≤Price) (hExt : 0≤Ext)
    (hP : Price≤P.k^2*Work.s P N^2*scH N)
    (hE : Ext≤Ce*P.k*scBigH N)
    (hsmall : C*144*CR*(N:ℝ)^(-(133:ℝ)/1000000)≤1/2) :
    let a := hc (scH N) N/B
    let r := contactRPlus N
    let A := 6/B
    let L := a/r
    let K := A+6*L
    let X := (36*L+6*A)*r⁻¹
    let D := 72*r⁻¹*L+12*r⁻¹*A
    C*Work.s P N^2*P.k*K^2≤1/2 ∧
    (N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N +
      (C*(D*G)+8*(X*G))*Price + (K*G)*Ext ≤
      G*P.k*(3744*CR+(144*C+576)*CR+12*Ce)*muPlus (scH N) N := by
  intro a r A L K X D
  let W := scW N
  let H := hc (scH N) N
  have hW0 : 0<W := by unfold W scW powScale; positivity
  have hH0 : 0<H := by unfold H hc scH scD scW powScale; positivity
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hH0' : 0≤scH N := by unfold scH powScale; positivity
  have hBig : scBigH N≤W := by
    unfold W scBigH scW powScale
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  obtain ⟨⟨hK0,hK⟩,⟨hX0,hX⟩,⟨hD0,hD⟩⟩ := contact_step_test_rates N hN B hB
  have hs2 : Work.s P N^2=charge N/P.ε := by unfold Work.s; exact Real.sq_sqrt (by rw [hε]; unfold RepulsiveChaos.charge coreRadius; positivity)
  have hSmall : P.k*(Work.s P N^2/W^2)≤CR*(N:ℝ)^(-(133:ℝ)/1000000) := by
    unfold W; rw [hs2,hε]
    exact contact_jump_small CR hCR N hN β P.k hβ hk
  have hsmall' : P.k*(Work.s P N^2/W^2)≤CR := hSmall.trans
    (mul_le_of_le_one_right (by linarith) (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)))
  have hCg : K^2*G+P.U*(K^3*G)≤1872*G/W^2 := by
    rw [hW]
    calc
      _ ≤ (12/W)^2*G+W*((12/W)^3*G) :=
        add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hK _) hG)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK0 hK _) hG) hW0.le)
      _ = _ := by field_simp; ring
  have hGain0 : 0≤Work.gain P N := by unfold Work.gain Work.s; rw [hW]; positivity
  have hgain : (N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N≤3744*G*CR*P.k := by
    calc
      _ ≤ (N:ℝ)^eta*(1872*G/W^2)*Work.gain P N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCg (by positivity)) hGain0
      _ = 1872*G*((N:ℝ)^eta*Work.gain P N/W^2) := by ring
      _ ≤ 1872*G*(2*CR*P.k) := mul_le_mul_of_nonneg_left (contact_step_gain N hN β CR hβ hCR P hW hε hk0 hk) (by positivity)
      _ = _ := by ring
  have hcoef : C*(D*G)+8*(X*G)≤(144*C+576)*G/(H*W^2) := by
    calc
      _ ≤ C*((144/(H*W^2))*G)+8*((72/(H*W^2))*G) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD hG) hC)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX hG) (by norm_num))
      _ = _ := by ring
  have hprice : (C*(D*G)+8*(X*G))*Price≤
      (144*C+576)*G*P.k*CR*(scH N/H) := by
    calc
      _ ≤ ((144*C+576)*G/(H*W^2))*(P.k^2*Work.s P N^2*scH N) :=
        mul_le_mul hcoef hP hPrice (by positivity)
      _ = ((144*C+576)*G*P.k*(scH N/H))*(P.k*(Work.s P N^2/W^2)) := by ring
      _ ≤ ((144*C+576)*G*P.k*(scH N/H))*CR :=
        mul_le_mul_of_nonneg_left hsmall' (by positivity)
      _ = _ := by ring
  have hext : K*G*Ext≤12*G*Ce*P.k := by
    calc
      _ ≤ (12/W)*G*(Ce*P.k*scBigH N) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hK hG) hE hExt (by positivity)
      _ = (12*G*Ce*P.k)*(scBigH N/W) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hW0).mpr hBig)
  have hmu : 1≤muPlus (scH N) N := by unfold muPlus; exact le_add_of_nonneg_right (div_nonneg hH0' hH0.le)
  have hmu' : scH N/H≤muPlus (scH N) N := by unfold muPlus H; linarith
  refine ⟨?_,?_⟩
  · calc
      _ ≤ C*Work.s P N^2*P.k*(12/W)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hK _) (by positivity)
      _ = C*144*(P.k*(Work.s P N^2/W^2)) := by ring
      _ ≤ C*144*(CR*(N:ℝ)^(-(133:ℝ)/1000000)) :=
        mul_le_mul_of_nonneg_left hSmall (by positivity)
      _ = C*144*CR*(N:ℝ)^(-(133:ℝ)/1000000) := by ring
      _ ≤ _ := hsmall
  · calc
      _ ≤ 3744*G*CR*P.k+(144*C+576)*G*P.k*CR*(scH N/H)+12*G*Ce*P.k :=
        add_le_add (add_le_add hgain hprice) hext
      _ ≤ (3744*G*CR*P.k)*muPlus (scH N) N+
        ((144*C+576)*G*P.k*CR)*muPlus (scH N) N+
        (12*G*Ce*P.k)*muPlus (scH N) N := by
          exact add_le_add (add_le_add (le_mul_of_one_le_right (by positivity) hmu)
            (mul_le_mul_of_nonneg_left hmu' (by positivity))) (le_mul_of_one_le_right (by positivity) hmu)
      _ = _ := by ring

end ChaosF.Proofs
