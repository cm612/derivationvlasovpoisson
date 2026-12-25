module

public import RieszChaos.ProofsB.Mid.MidWeightedTail
public import RieszChaos.ProofsB.IndDbBall

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- One later visit, weighted by an arbitrary initial force center.
The sharp bound uses max(a,u)^(-α), equivalent to (a+u)^(-α)
at constant cost. The proof is uniform down to the Coulomb endpoint. -/
theorem mid_force_weighted_visit {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈profileTimeInterval T,∀ r∈profileTimeInterval T,|r-s|≤u₀→
      ∀ a : ℝ,0<a→a≤1→∀ ζ : Pos,∀ p : Phase,
        ∫ z in {z : Phase | ‖position (Φ r s z)-position (Φ r s p)‖≤a},
          ‖rieszKernel α (ζ-position z)‖ ∂(vlasovMeasure f s)
          ≤ C*a^3*(max a |r-s|)^(-α) := by
  obtain ⟨Ci,hCi,hi⟩ := measure_initialBall_le hbase
  obtain ⟨Cl,hCl,hl⟩ := measure_laterBall_le hbase hframe
  obtain ⟨Cj,hCj,u₀,hu₀,hu₁,hj⟩ := mid_visit_independent_centers_le hbase hframe
  obtain ⟨Ck,hCk,hk⟩ := inddb_mu_kernel_unif hα hbase hframe
  let C := max Ci (max Cl Cj)
  have hC : 0≤C := hCi.trans (le_max_left _ _)
  have hCli : Cl≤C := (le_max_left _ _).trans (le_max_right _ _)
  have hCji : Cj≤C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨3*C,by positivity,u₀,hu₀,hu₁,?_⟩
  intro s hs r hr hu a ha ha1 ζ p
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs
  let u := |r-s|
  let v := max a u
  have hv : 0<v := ha.trans_le (le_max_left _ _)
  have hv1 : v≤1 := max_le ha1 (hu.trans hu₁)
  let E : Set Phase := {z : Phase | ‖position (Φ r s z)-position (Φ r s p)‖≤a}
  have hE : MeasurableSet E :=
    ((continuous_norm.comp ((continuous_fst.comp (continuous_flow_shifted hframe hr hs)).sub continuous_const)).measurable measurableSet_Iic)
  let ν := μ.restrict E
  have hmass : ν.real univ≤C*a^3 := by
    rw [show ν.real univ=μ.real E by simp [ν,measureReal_def]]
    exact (hl s hs r hr a ha p).trans (mul_le_mul_of_nonneg_right hCli (by positivity))
  have hball (b : ℝ) (hb : 0<b) (hb1 : b≤1) :
      ν.real {z : Phase | ‖ζ-position z‖≤b} ≤ C*a^3*b^3/v^3 := by
    let B : Set Phase := {z : Phase | ‖ζ-position z‖≤b}
    have hBm : MeasurableSet B := (measurable_const.sub measurable_fst).norm measurableSet_Iic
    have hEq : ν.real B=μ.real (B∩E) := by
      simp [ν,measureReal_def,Measure.restrict_apply hBm]
    change ν.real B≤_
    rw [hEq]
    by_cases h : u≤a
    · have hsub : B∩E⊆{z : Phase | ‖position z-position (ζ,0)‖≤b} := by
        intro z hz
        simpa [B,position,norm_sub_rev] using hz.1
      have H := (measureReal_mono hsub).trans (hi s hs b hb (ζ,0))
      have hh := mul_le_mul_of_nonneg_right (le_max_left Ci (max Cl Cj)) (show 0≤b^3 by positivity)
      have he : v=a := max_eq_left h
      rw [he]
      refine H.trans (hh.trans_eq ?_)
      field_simp
      rfl
    · have hu0 : 0<u := ha.trans (lt_of_not_ge h)
      have hrs : r≠s := by intro he; simp [u,he] at hu0
      have he : v=u := max_eq_right (le_of_not_ge h)
      rw [he]
      have hsub : B∩E⊆{z : Phase | ‖position z-ζ‖≤b ∧ ‖position (Φ r s z)-position (Φ r s p)‖≤a} := by
        intro z hz
        exact ⟨by simpa [B,norm_sub_rev] using hz.1,hz.2⟩
      refine (measureReal_mono hsub).trans ((hj s hs r hr hrs hu a b ha ha1 hb hb1 ζ (position (Φ r s p))).trans ?_)
      have H := mul_le_mul_of_nonneg_right hCji (show 0≤a^3*b^3/|r-s|^3 by positivity)
      exact H.trans_eq (by unfold u; ring)
  let F (z : Phase) := v^α*‖rieszKernel α (ζ-position z)‖
  have hKmeas : Measurable (fun z : Phase=>‖rieszKernel α (ζ-position z)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
  have hKI : Integrable (fun z : Phase=>‖rieszKernel α (ζ-position z)‖) μ := by
    refine ⟨hKmeas.aestronglyMeasurable,?_⟩
    unfold HasFiniteIntegral
    simp only [Real.enorm_eq_ofReal_abs,abs_of_nonneg (norm_nonneg _)]
    exact (hk s hs ζ).trans_lt ENNReal.ofReal_lt_top
  have hFi : Integrable F ν := (hKI.const_mul (v^α)).restrict
  have hF0 : ∀ z,0≤F z := fun _=>by unfold F; positivity
  have htail (t : ℝ) (ht : 1<t) : ν.real {z | t<F z}≤C*a^3*t^(-(3:ℝ)/2) := by
    let b := v*t^(-(1:ℝ)/2)
    have ht0 : 0<t := by linarith
    have hb : 0<b := by dsimp [b]; positivity
    have hb1 : b≤1 := (mul_le_of_le_one_right hv.le (Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num))).trans hv1
    have hsub : {z | t<F z}⊆{z : Phase | ‖ζ-position z‖≤b} := by
      intro z hz
      change t<F z at hz
      by_contra hnb
      have hd : b<‖ζ-position z‖ := lt_of_not_ge hnb
      have hn : ζ-position z≠0 := by intro he; simp [he] at hd; linarith
      have hle := Real.rpow_le_rpow_of_nonpos hb hd.le (by linarith [hα.1] : -α≤0)
      have he : v^α*b^(-α)=t^(α/2) := by
        unfold b
        rw [Real.mul_rpow hv.le (by positivity),←mul_assoc,←Real.rpow_add hv,add_neg_cancel,Real.rpow_zero,one_mul,←Real.rpow_mul ht0.le]
        congr 1; ring
      have H := (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hv.le _)).trans_eq he
      have H' := Real.rpow_le_rpow_of_exponent_le ht.le (show α/2≤1 by linarith [hα2])
      rw [Real.rpow_one] at H'
      unfold F at hz
      rw [norm_rieszKernel α hn] at hz
      exact (not_lt_of_ge (H.trans H')) hz
    refine (measureReal_mono hsub).trans ((hball b hb hb1).trans_eq ?_)
    have hpow : b^3=v^3*t^(-(3:ℝ)/2) := by
      unfold b
      rw [mul_pow,←Real.rpow_natCast (t^(-(1:ℝ)/2)) 3,←Real.rpow_mul ht0.le]
      congr 1; norm_num
    rw [hpow]
    field_simp
  have H := mid_normalized_weighted_tail F hFi hF0 (M:=C*a^3) (by positivity) hmass htail
  unfold F at H
  rw [integral_const_mul] at H
  have hvα : 0<v^α := Real.rpow_pos_of_pos hv _
  have H' : (∫ z,‖rieszKernel α (ζ-position z)‖ ∂ν)≤3*(C*a^3)/v^α :=
    (le_div_iff₀ hvα).2 (by rw [mul_comm]; exact H)
  change (∫ z,‖rieszKernel α (ζ-position z)‖ ∂ν)≤3*C*a^3*v^(-α)
  refine H'.trans_eq ?_
  rw [Real.rpow_neg hv.le,div_eq_mul_inv]
  ring

end RieszChaos.ProofsB
