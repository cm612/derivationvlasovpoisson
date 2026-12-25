module
public import ChaosF.Section7.Proofs.W1NearTheta
public import ChaosF.Section7.Proofs.MktNearCls
public import ChaosF.Section7.Proofs.TasmBase

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7

/-- Dyadic classes for the full derivative guard. Above unit distance
the deterministic far price is sufficient; below it the dyadic
position and velocity indices are logarithmic. -/
theorem w1_near_theta_geometry {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hR : 0<scRf N) (hτ : 0<scTau N) (hsmall : Cf*scTau N^2≤1/16)
    (hτpad : scTau N≤pad/2) (hτ1 : scTau N≤1)
    (Umax : ℝ) (i k : Fin N) (hVi : ‖(Z i).2‖≤Umax) (hVk : ‖(Z k).2‖≤Umax)
    (K : ℕ) (hK : 2+4*Umax+4*Cf*scTau N≤scRf N*2^K) :
    Tw F L back Z (Icc F.α F.θ) i k≤charge N*scTau N^2 ∨
      ∃ a b : ℕ,a≤K ∧ b≤K ∧ let y := scRf N*2^a
      let U := max (2*(scRf N/scTau N*2^b)) (y/scTau N)
      scRf N≤y ∧ y≤2 ∧ y/scTau N≤U ∧ 0<U ∧
      (∃ t∈Icc F.α F.θ,‖(F.rel (L.I.from' back) Z i k t).1‖≤y ∧
          ‖(F.rel (L.I.from' back) Z i k t).2‖≤U) ∧
      Tw F L back Z (Icc F.α F.θ) i k≤512*charge N*scTau N/(y^2*U) ∧
      Tw F L back Z (Icc F.α F.θ) i k≤8*charge N*scTau N^2/y^3 := by
  obtain ⟨t,ht,h⟩ := w1_near_theta_cap F L back Z P Bs T pad Cf cf hF hR hτ hsmall i k
  let s := L.I.from' back
  let r := max (scRf N) ‖(F.rel s Z i k t).1‖
  let u := max (r/scTau N) (spd F L back Z i k)
  obtain ⟨hRr,hru,hu,hT,hT',_⟩ := h
  change scRf N≤r at hRr
  change 0<u at hu
  have hr : 0<r := hR.trans_le hRr
  have hq : 0≤charge N := by unfold charge; positivity
  by_cases hfar : 1≤r
  · left
    refine hT'.trans ((div_le_iff₀ (pow_pos hr _)).mpr ?_)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hfar)
  right
  have hr1 : r≤1 := le_of_not_ge hfar
  have hατ : F.α∈Icc F.α (F.α+scTau N) := ⟨le_rfl,by linarith⟩
  have hspd₁ := tasm_speed s P Bs T pad Cf cf hF (Z i) F.α hατ hτpad
  have hspd₂ := tasm_speed s P Bs T pad Cf cf hF (Z k) F.α hατ hτpad
  have hspd : spd F L back Z i k≤2*Umax+2*Cf*scTau N := by
    unfold spd Pred.rel Pred.path
    change ‖(F.E.φ F.α s (Z i)).2 - (F.E.φ F.α s (Z k)).2‖≤_
    linarith [norm_sub_le (F.E.φ F.α s (Z i)).2 (F.E.φ F.α s (Z k)).2]
  have hUmax : 0≤Umax := (norm_nonneg _).trans hVi
  have hCf : 0≤Cf := hF.env.data.C_pos.le
  have hvu : u≤2*Umax+2*Cf*scTau N+1/scTau N := by
    unfold u
    apply max_le
    · have := div_le_div_of_nonneg_right hr1 hτ.le
      linarith [mul_nonneg hCf hτ.le]
    · exact hspd.trans (le_add_of_nonneg_right (div_nonneg zero_le_one hτ.le))
  have hK1 : 2*1≤scRf N*2^K := by linarith [mul_nonneg hCf hτ.le]
  have hK2 : 2*(2*Umax+2*Cf*scTau N+1/scTau N)*scTau N≤scRf N*2^K := by
    have H := mul_le_mul_of_nonneg_right hτ1 (show 0≤2*Umax+2*Cf*scTau N by positivity)
    have h : (1/scTau N)*scTau N=1 := div_mul_cancel₀ _ hτ.ne'
    nlinarith only [H,h,hK]
  obtain ⟨a,b,ha,hb,hrlo,hrhi,hulo,huhi,hy2,_,_⟩ := mkt_dyadic_arith (scRf N) (scTau N) r u 1
    (2*Umax+2*Cf*scTau N+1/scTau N) (charge N) K hR hτ hq hRr hru hr1 hvu hK1 hK2
  let y := scRf N*2^a
  let U := max (2*(scRf N/scTau N*2^b)) (y/scTau N)
  have hy : 0<y := hr.trans_le hrlo
  have hU : 0<U := (div_pos hy hτ).trans_le (le_max_right _ _)
  have hU' : U≤4*u := by
    unfold U
    apply max_le
    · linarith [huhi]
    · apply (div_le_iff₀ hτ).mpr
      nlinarith only [hrhi,hru,mul_nonneg hτ.le hu.le]
  have htvel : ‖(F.rel s Z i k t).2‖≤2*u := by
    have hV := mkt_near_vel P Bs T pad Cf cf (scTau N) hτ (hsmall.trans (by norm_num))
      F s N hF (Z i) (Z k) F.α F.θ t t ⟨le_rfl,hF.ok.order⟩
      ⟨hF.ok.order,le_rfl⟩ hF.ok.order hF.ok.length ht ht r u
      (show ‖(F.rel s Z i k t).1‖≤r from le_max_right _ _) (show spd F L back Z i k≤u from le_max_right _ _)
      (le_max_left _ _)
    exact hV.1
  refine ⟨a,b,ha,hb,hRr.trans hrlo,(by simpa only [mul_one] using hy2),le_max_right _ _,hU,
    ⟨t,ht,(show ‖(F.rel s Z i k t).1‖≤r from le_max_right _ _).trans hrlo,
      htvel.trans ((mul_le_mul_of_nonneg_left hulo (by norm_num : (0:ℝ)≤2)).trans (le_max_left _ _))⟩,?_,?_⟩
  · exact hT.trans (by
      rw [div_le_div_iff₀ (mul_pos (pow_pos hr _) hu) (mul_pos (pow_pos hy _) hU)]
      have hY : y^2≤4*r^2 := (pow_le_pow_left₀ hy.le hrhi 2).trans_eq (by ring)
      have h := mul_le_mul hY hU' hU.le (by positivity : 0≤4*r^2)
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤32*charge N*scTau N by positivity)])
  · exact hT'.trans (by
      rw [div_le_div_iff₀ (pow_pos hr _) (pow_pos hy _)]
      have hY : y^3≤8*r^3 := (pow_le_pow_left₀ hy.le hrhi 3).trans_eq (by ring)
      nlinarith only [mul_le_mul_of_nonneg_left hY (show 0≤charge N*scTau N^2 by positivity)])

end ChaosF.Proofs
