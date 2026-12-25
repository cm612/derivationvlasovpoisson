module
public import ChaosF.Section4.Proofs.ContactBlockRates

@[expose] public section
namespace ChaosF.Proofs
open Set Classical S4
set_option backward.isDefEq.respectTransparency false

theorem contact_block_cost (N : ℕ) (hN : 1≤N) (β CR C Ce Cθ Λ : ℝ)
    (hβ : BetaRange β) (hCR : 1≤CR) (hC : 0≤C) (hCe : 0≤Ce) (hCθ : 0≤Cθ) (hΛ : 0≤Λ)
    (P : Work.Pars) (hW : P.U=scW N) (hε : P.ε=coreRadius β N) (hk0 : 0≤P.k) (hk : P.k≤CR*likelihoodScale N)
    (hstep : hc' N≤scw N) (hRatio : (scW N/scw N)^3≤scBigH N/hc' N)
    (hPriceScale : likelihoodScale N*Real.sqrt (charge N*scW N/scBigH N)≤scw N^2)
    (B G Price Ext : ℝ) (hB : 1≤B) (hG : 0≤G) (hP0 : 0≤Price) (hE0 : 0≤Ext)
    (hP : Price≤2*Λ*P.k^2*Real.sqrt (charge N*scW N*scBigH N))
    (hExt : Ext≤Ce*P.k*scBigH N)
    (hsmall : C*36*CR*(N:ℝ)^(-(133:ℝ)/1000000)≤1/2) :
    let a := hc' N/B
    let r := rc' N
    let A := 6/B
    let L := a/r
    let K := A+6*L
    let X := (36*L+6*A)*r⁻¹
    let D := Cθ/a*K^2+72*r⁻¹*L+12*r⁻¹*A
    C*Work.s P N^2*P.k*A^2≤1/2 ∧
      C*Work.s P N^2*P.k*K^2≤144*C*CR*(scBigH N/hc' N) ∧
      (N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N+
        (C*(D*G)+8*(X*G))*Price+(K*G)*Ext ≤
        G*P.k*(3744*CR+(144*C*(1+Cθ)+576)*2*Λ*CR+12*Ce)*(scBigH N/hc' N) := by
  intro a r A L K X D
  obtain ⟨hw,hwW,hW1,hh,hr,hhr⟩ := contact_block_basic_scales N hN
  have hW0 := hw.trans_le hwW
  have hH : 0<scBigH N := by unfold scBigH powScale; positivity
  have hB0 : 0<B := zero_lt_one.trans_le hB
  have hn : (1:ℝ)≤N := by exact_mod_cast hN
  have hq : 0≤charge N := by unfold RepulsiveChaos.charge; positivity
  have hε0 : 0<P.ε := by rw [hε]; unfold coreRadius; positivity
  have hS0 : 0≤Work.s P N := Real.sqrt_nonneg _
  have hS2 : Work.s P N^2=charge N/P.ε := Real.sq_sqrt (div_nonneg hq hε0.le)
  have hJ := contact_jump_small CR hCR N hN β P.k hβ hk
  have hJ' : (Work.s P N)^2*P.k/scW N^2≤CR*(N:ℝ)^(-(133:ℝ)/1000000) := by
    rw [hS2,hε]; convert hJ using 1 <;> ring
  have hc0 : (N:ℝ)^(-(133:ℝ)/1000000)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hJ'' : Work.s P N^2*P.k≤CR*(N:ℝ)^(-(133:ℝ)/1000000)*scW N^2 :=
    (div_le_iff₀ (sq_pos_of_pos hW0)).mp hJ'
  have hJ₀ : Work.s P N^2*P.k≤CR*(N:ℝ)^(-(133:ℝ)/1000000) := hJ''.trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hW0.le hW1))
  have hR1 : 1≤scW N/scw N := (le_div_iff₀ hw).mpr (by simpa using hwW)
  have hR2 : (scW N/scw N)^2≤scBigH N/hc' N :=
    (pow_le_pow_right₀ hR1 (by norm_num : 2≤3)).trans hRatio
  obtain ⟨⟨hA0,hA⟩,⟨hK0,hK⟩,⟨hX0,hX⟩,⟨hD0,hD⟩⟩ := contact_block_test_rates N hN B Cθ hB hCθ
  change 0≤A at hA0
  change A≤6 at hA
  change 0≤K at hK0
  change K≤12/(B*scw N) at hK
  change 0≤X at hX0
  change X≤72/(hc' N*scw N^2) at hX
  change 0≤D at hD0
  change D≤144*(1+Cθ)/(hc' N*scw N^2) at hD
  have hK' : K≤12/scw N := hK.trans (div_le_div_of_nonneg_left (by norm_num) hw (le_mul_of_one_le_left hw.le hB))
  have hsmall' : C*Work.s P N^2*P.k*A^2≤1/2 := by
    calc
      _ = C*(Work.s P N^2*P.k)*A^2 := by ring
      _ ≤ C*(CR*(N:ℝ)^(-(133:ℝ)/1000000))*6^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJ₀ hC) (pow_le_pow_left₀ hA0 hA 2) (sq_nonneg _) (by positivity)
      _ = C*36*CR*(N:ℝ)^(-(133:ℝ)/1000000) := by ring
      _ ≤ _ := hsmall
  have hplus : C*Work.s P N^2*P.k*K^2≤144*C*CR*(scBigH N/hc' N) := by
    calc
      _ = C*(Work.s P N^2*P.k)*K^2 := by ring
      _ ≤ C*(CR*(N:ℝ)^(-(133:ℝ)/1000000)*scW N^2)*(12/scw N)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJ'' hC) (pow_le_pow_left₀ hK0 hK' 2) (sq_nonneg _) (by positivity)
      _ = 144*C*CR*((N:ℝ)^(-(133:ℝ)/1000000)*(scW N/scw N)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (sq_nonneg _) hc0).trans hR2) (by positivity)
  have hGai := contact_step_gain N hN β CR hβ hCR P hW hε hk0 hk
  have hGai' : (N:ℝ)^eta*Work.gain P N≤2*CR*P.k*scW N^2 :=
    (div_le_iff₀ (sq_pos_of_pos hW0)).mp hGai
  have hg0 : 0≤Work.gain P N := by unfold Work.gain; rw [hW]; positivity
  have hCoef : K^2+P.U*K^3≤1872*scW N/scw N^3 := by
    rw [hW]
    calc
      _ ≤ (12/scw N)^2+scW N*(12/scw N)^3 :=
        add_le_add (pow_le_pow_left₀ hK0 hK' 2) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hK' 3) hW0.le)
      _ = (144*scw N+1728*scW N)/scw N^3 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hg : (N:ℝ)^eta*(K^2*G+P.U*(K^3*G))*Work.gain P N ≤ G*P.k*(3744*CR)*(scBigH N/hc' N) := by
    calc
      _ = G*(K^2+P.U*K^3)*((N:ℝ)^eta*Work.gain P N) := by ring
      _ ≤ G*(1872*scW N/scw N^3)*(2*CR*P.k*scW N^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hCoef hG) hGai' (by positivity) (by positivity)
      _ = G*P.k*(3744*CR)*(scW N/scw N)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRatio (by positivity)
  have hPscale' : P.k*Real.sqrt (charge N*scW N*scBigH N)≤CR*(scw N^2)*scBigH N := by
    have hsqrt : Real.sqrt (charge N*scW N*scBigH N)=Real.sqrt (charge N*scW N/scBigH N)*scBigH N := by
      calc
        _ = Real.sqrt ((charge N*scW N/scBigH N)*scBigH N^2) := by congr 1; field_simp
        _ = _ := by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hH.le]
    -- square-root of H² is H since H>0
    rw [hsqrt]
    calc
      _ ≤ (CR*likelihoodScale N)*(Real.sqrt (charge N*scW N/scBigH N)*scBigH N) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = CR*(likelihoodScale N*Real.sqrt (charge N*scW N/scBigH N))*scBigH N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPriceScale (by positivity)) hH.le
  have hpc : Price≤2*Λ*P.k*(CR*scw N^2*scBigH N) := by
    refine hP.trans ?_
    calc
      _ = (2*Λ*P.k)*(P.k*Real.sqrt (charge N*scW N*scBigH N)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPscale' (by positivity)
  have hpx : (C*(D*G)+8*(X*G))*Price≤G*P.k*((144*C*(1+Cθ)+576)*2*Λ*CR)*(scBigH N/hc' N) := by
    calc
      _ = G*(C*D+8*X)*Price := by ring
      _ ≤ G*(C*(144*(1+Cθ)/(hc' N*scw N^2))+8*(72/(hc' N*scw N^2)))*(2*Λ*P.k*(CR*scw N^2*scBigH N)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hD hC) (mul_le_mul_of_nonneg_left hX (by norm_num))) hG) hpc hP0 (by positivity)
      _ = _ := by field_simp; ring
  have he : (K*G)*Ext≤G*P.k*(12*Ce)*(scBigH N/hc' N) := by
    have hK'' := hK'.trans (div_le_div_of_nonneg_left (by norm_num) hh hstep)
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hK'' hG) hExt hE0 (by positivity)).trans_eq (by ring)
  refine ⟨hsmall',hplus,?_⟩
  exact (add_le_add (add_le_add hg hpx) he).trans_eq (by ring)

end ChaosF.Proofs
