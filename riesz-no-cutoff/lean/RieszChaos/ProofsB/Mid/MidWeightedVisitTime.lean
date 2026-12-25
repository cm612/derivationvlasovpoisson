module

public import RieszChaos.ProofsB.Mid.MidForceWeightedVisit

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false

/-- Time integration of the force-weighted visit row costs exactly
a^(1-α), for every horizon. This is the source of the B^(2d) weight
when multiplied by a^(3-α) from the shell force. -/
theorem mid_weighted_visit_time {α a L : ℝ} (hα : 1<α) (ha : 0<a) (hL : 0≤L) :
    ∫ u in (0:ℝ)..L,(max a u)^(-α) ≤ (1+(α-1)⁻¹)*a^(1-α) := by
  let g : ℝ→ℝ := fun u=>(max a u)^(-α)
  have he1 : ∀ u∈Ioc 0 a,g u=a^(-α) := fun u hu=>by simp [g,max_eq_left hu.2]
  have he2 : ∀ u∈Ioi a,g u=u^(-α) := fun u hu=>by simp [g,max_eq_right (le_of_lt hu)]
  have hsm : IntegrableOn g (Ioc 0 a) :=
    (integrableOn_const measure_Ioc_lt_top.ne : IntegrableOn (fun _ : ℝ=>a^(-α)) (Ioc 0 a)).congr_fun (fun u hu=>(he1 u hu).symm) measurableSet_Ioc
  have hbg : IntegrableOn g (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) ha).congr_fun (fun u hu=>(he2 u hu).symm) measurableSet_Ioi
  have hsplit : Ioc (0:ℝ) a ∪ Ioi a = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h) <;> linarith
    · intro h
      by_cases h' : t≤a
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
  have hi : IntegrableOn g (Ioi 0) := by rw [←hsplit]; exact hsm.union hbg
  rw [intervalIntegral.integral_of_le hL]
  change (∫ u in Ioc 0 L,g u)≤_
  have H := setIntegral_mono_set (s:=Ioc (0:ℝ) L) hi (ae_of_all _ (fun u=>Real.rpow_nonneg (ha.le.trans (le_max_left _ _)) _))
    (ae_of_all _ (fun u hu=>Ioc_subset_Ioi_self hu))
  refine H.trans_eq ?_
  rw [←hsplit,setIntegral_union (by
    refine disjoint_left.2 ?_
    intro t h₁ h₂
    exact (not_lt_of_ge h₁.2) h₂) measurableSet_Ioi hsm hbg]
  rw [setIntegral_congr_fun measurableSet_Ioc he1,setIntegral_congr_fun measurableSet_Ioi he2,
    setIntegral_const,smul_eq_mul,Real.volume_real_Ioc,integral_Ioi_rpow_of_lt (by linarith : -α < -1) ha]
  rw [sub_zero,max_eq_left ha.le]
  have hm : a*a^(-α)=a^(1-α) := by
    calc a*a^(-α) = a^(1:ℝ)*a^(-α) := by rw [Real.rpow_one]
      _ = a^(1-α) := by rw [←Real.rpow_add ha]; congr 1
  rw [hm]
  have he : -α+1=1-α := by ring
  rw [he]
  field_simp [show α-1 ≠ 0 by linarith,show 1-α ≠ 0 by linarith]
  ring

end RieszChaos.ProofsB
