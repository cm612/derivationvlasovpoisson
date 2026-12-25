module
public import ChaosF.Section7.Proofs.PthMultDwell
public import ChaosF.Section7.Proofs.MktNearVel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7

/-- The radius and relative speed of the closest approach on the whole
coarse interval. The lower cutoff is R, not epsilon; we never spend
a logarithmic loss in speed at a slow encounter. -/
theorem w1_near_theta_cap {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N)
    (hR : 0<scRf N) (hτ : 0<scTau N) (hsmall : Cf*scTau N^2≤1/16)
    (i k : Fin N) :
    ∃ t∈Icc F.α F.θ,let r := max (scRf N) ‖(F.rel (L.I.from' back) Z i k t).1‖
      let u := max (r/scTau N) (spd F L back Z i k)
      scRf N≤r ∧ r≤scTau N*u ∧ 0<u ∧
      Tw F L back Z (Icc F.α F.θ) i k≤32*charge N*scTau N/(r^2*u) ∧
      Tw F L back Z (Icc F.α F.θ) i k≤charge N*scTau N^2/r^3 ∧
      (∀ s∈Icc F.α F.θ,r≤max (scRf N) ‖(F.rel (L.I.from' back) Z i k s).1‖) := by
  let s := L.I.from' back
  let d := fun u=>‖(F.rel s Z i k u).1‖
  let ρ := fun u=>max (scRf N) (d u)
  have hd : ContinuousOn d (Icc F.α F.θ) :=
    (guard_rel_cont s Z P Bs T pad Cf cf hF i k).fst.norm
  have hρ : ContinuousOn ρ (Icc F.α F.θ) := continuousOn_const.sup' hd
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s,hF.mem⟩ hρ
  let r := ρ t
  let u := max (r/scTau N) (spd F L back Z i k)
  have hRr : scRf N≤r := le_max_left _ _
  have hr := hR.trans_le hRr
  have hu : 0<u := (div_pos hr hτ).trans_le (le_max_left _ _)
  have hru : r≤scTau N*u := by
    have h := (div_le_iff₀ hτ).mp (show r/scTau N≤u from le_max_left _ _)
    linarith
  have hm : ∀ v∈Icc F.α F.θ,r≤ρ v := fun v hv=>hmin hv
  have hi := pair_far_integral hF.ok.order ht r u hr hu ρ hρ hm
    (pth_mult_gap F s Z P Bs T pad Cf cf hF hτ hsmall i k t ht r hr rfl hm)
  have hf : IntegrableOn (fun v=>((scRf N+d v)^3)⁻¹) (Icc F.α F.θ) :=
    (((continuousOn_const.add hd).pow 3).inv₀ fun v _=>
      pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne').integrableOn_compact isCompact_Icc
  have hg : IntegrableOn (fun v=>r⁻¹*((ρ v)^2)⁻¹) (Icc F.α F.θ) :=
    (continuousOn_const.mul ((hρ.pow 2).inv₀ fun v hv=>pow_ne_zero _ (hr.trans_le (hm v hv)).ne')).integrableOn_compact isCompact_Icc
  have hk (v : ℝ) (hv : v∈Icc F.α F.θ) : ρ v≤scRf N+d v :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left hR.le)
  have hb : (∫ v in Icc F.α F.θ,((scRf N+d v)^3)⁻¹)≤r⁻¹*(32/(r*u)) := by
    calc
      _ ≤ ∫ v in Icc F.α F.θ,r⁻¹*((ρ v)^2)⁻¹ := by
        apply setIntegral_mono_on hf hg measurableSet_Icc
        intro v hv
        rw [←mul_inv]
        apply inv_anti₀ (mul_pos hr (pow_pos (hr.trans_le (hm v hv)) _))
        calc
          _ ≤ (scRf N+d v)*(scRf N+d v)^2 :=
            mul_le_mul ((hm v hv).trans (hk v hv)) (pow_le_pow_left₀ (hr.le.trans (hm v hv)) (hk v hv) _)
              (sq_nonneg _) (add_nonneg hR.le (norm_nonneg _))
          _ = _ := by ring
      _ = r⁻¹*∫ v in F.α..F.θ,((ρ v)^2)⁻¹ := by
        rw [integral_const_mul,intervalIntegral.integral_of_le hF.ok.order,integral_Icc_eq_integral_Ioc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hr.le)
  have hb' : (∫ v in Icc F.α F.θ,((scRf N+d v)^3)⁻¹)≤scTau N/r^3 := by
    have hconst : IntegrableOn (fun _ : ℝ=>(r^3)⁻¹) (Icc F.α F.θ) :=
      integrableOn_const (hs:=measure_Icc_lt_top.ne)
    calc
      _ ≤ ∫ _ in Icc F.α F.θ,(r^3)⁻¹ := by
        apply setIntegral_mono_on hf hconst measurableSet_Icc
        intro v hv
        exact inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le ((hm v hv).trans (hk v hv)) _)
      _ = (F.θ-F.α)*(r^3)⁻¹ := by
        rw [setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hF.ok.order),smul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hF.ok.length (inv_nonneg.mpr (pow_nonneg hr.le _))).trans_eq (by ring)
  have hq : 0≤charge N := by unfold charge; positivity
  refine ⟨t,ht,hRr,hru,hu,?_,?_,hm⟩
  · refine (min_le_right _ _).trans ?_
    unfold Pred.Bw
    change charge N*scTau N*(∫ v in Icc F.α F.θ,((scRf N+d v)^3)⁻¹)≤_
    exact (mul_le_mul_of_nonneg_left hb (mul_nonneg hq hτ.le)).trans_eq (by field_simp [hr.ne',hu.ne']; ring)
  · refine (min_le_right _ _).trans ?_
    unfold Pred.Bw
    change charge N*scTau N*(∫ v in Icc F.α F.θ,((scRf N+d v)^3)⁻¹)≤_
    exact (mul_le_mul_of_nonneg_left hb' (mul_nonneg hq hτ.le)).trans_eq (by ring)

end ChaosF.Proofs
