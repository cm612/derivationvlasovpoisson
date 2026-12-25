module
public import RieszChaos.ProofsB.Mid.MidN7J
public import RieszChaos.ProofsB.Mid.MidN7JIBP
public import RieszChaos.ProofsB.Mid.MidScalarChordFirstRow
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000
/-- Physical j-column for the differentiated second mark (tilde g).
After the exact j-velocity IBP, the translated scalar primitive
difference costs its first row |t|D, and the physical centered outer
force costs κ. Uniform in the arbitrary shift t. -/
theorem mid_N7_j_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ e : ℝ,0<e→e≤1→
    ∀ i : Phase,∀ t : Pos,
    let μ := vlasovMeasure f s
    let F := midOuterForce α e μ
    ∀ p : Phase→Phase→ℝ,Measurable (Function.uncurry p)→
    (∀ x : Pos,∀ j,ContDiff ℝ 1 (fun v : Pos=>p (x,v) j))→
    (∀ x : Pos,∀ i,Differentiable ℝ (fun v : Pos=>p i (x,v)))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2)→
    ∀ B K D : ℝ,0≤B→0≤K→0≤D→(∀ i j,|p i j|≤B)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤K)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2‖≤K)→
    (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal D)→
    let V (j m : Phase) := (fderiv ℝ (fun v : Pos=>p (i.1,i.2+t) (j.1,v)) j.2-
        fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2) (F j m)
    (∫ m,(∫ j,V j m ∂μ)^2 ∂μ)≤(C*‖t‖*D*e^(-(1:ℝ)/2+d))^2 := by
  obtain ⟨CE,hCE,HE⟩ := mid_force_split_rows hα.1 hd hdhalf (by linarith) hb hframe
  obtain ⟨S,hS,HS⟩ := pr_score_bound hb.toC2
  refine ⟨CE*S,mul_nonneg hCE hS,?_⟩
  intro s hs e he he1 i t μ F p hpm hpd1 hpd2 hDm1 hDm2 B K D hB hK hD hpb hDb1 hDb2 hDr V
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hFm : Measurable (Function.uncurry F) := (mid_force_split_measurable α e μ).2
  have hψm : Measurable (velocityScore f s) := (pr_score_continuous hb.toC2 hs).measurable
  have hFb (j m : Phase) : ‖F j m‖≤2*Real.sqrt (e^(-(2*α))) := mid_outer_force_uniform (by linarith [hα.1]) he _ _
  have hFr (j : Phase) : ∫ m,‖F j m‖^2 ∂μ≤(CE*e^(-(1:ℝ)/2+d))^2 := (HE s hs e he he1 j).2.2.2.2.2.2
  have hprow : ∫ j,|p (i.1,i.2+t) j-p i j| ∂μ≤‖t‖*D := by
    have hm : Measurable (fun q : ℝ×Phase=>‖fderiv ℝ (fun v : Pos=>p (i.1,v) q.2) (i.2+q.1•t)‖) := by
      have hmap : Measurable (fun q : ℝ×Phase=>((i.1,i.2+q.1•t),q.2)) :=
        (measurable_const.prodMk (measurable_const.add (measurable_fst.smul measurable_const))).prodMk measurable_snd
      exact (hDm1.comp hmap).norm
    exact mid_scalar_chord_first_row p i.1 i.2 t hpm (hpd1 i.1) hm hB hK hD hpb (fun v j=>hDb1 (i.1,v) j) (fun v=>hDr (i.1,v))
  let q (j : Phase) := p (i.1,i.2+t) j-p i j
  have hqd (x : Pos) : Differentiable ℝ (fun v : Pos=>q (x,v)) := (hpd2 x (i.1,i.2+t)).sub (hpd2 x i)
  have hDq (j : Phase) : fderiv ℝ (fun v : Pos=>q (j.1,v)) j.2=
      fderiv ℝ (fun v : Pos=>p (i.1,i.2+t) (j.1,v)) j.2-fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2 :=
    (hpd2 j.1 (i.1,i.2+t) j.2).hasFDerivAt.sub (hpd2 j.1 i j.2).hasFDerivAt |>.fderiv
  have hmap1 : Measurable (fun j : Phase=>((i.1,i.2+t),j)) := measurable_const.prodMk measurable_id
  have hmap0 : Measurable (fun j : Phase=>(i,j)) := measurable_const.prodMk measurable_id
  have hqm : Measurable q := (hpm.comp hmap1).sub (hpm.comp hmap0)
  have hDqm : Measurable (fun j : Phase=>fderiv ℝ (fun v : Pos=>q (j.1,v)) j.2) := by
    simp_rw [hDq]
    exact (hDm2.comp hmap1).sub (hDm2.comp hmap0)
  have hqb (j : Phase) : ‖q j‖≤2*(B+K) := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hpb (i.1,i.2+t) j,hpb i j])
  have hDqb (j : Phase) : ‖fderiv ℝ (fun v : Pos=>q (j.1,v)) j.2‖≤2*(B+K) := by
    rw [hDq]
    exact (norm_sub_le _ _).trans (by linarith [hDb2 (i.1,i.2+t) j,hDb2 i j])
  have hIBP (m : Phase) : (∫ j,V j m ∂μ)=∫ j,-(p (i.1,i.2+t) j-p i j)*⟪velocityScore f s j,F j m⟫_ℝ ∂μ := by
    have hm : Measurable (fun j : Phase=>F j m) := by
      have hmap : Measurable (fun j : Phase=>(j,m)) := measurable_id.prodMk measurable_const
      change Measurable (Function.uncurry F ∘ (fun j : Phase=>(j,m)))
      exact hFm.comp hmap
    have H := mid_N7_j_ibp hb hframe hs q (fun j=>F j m) hqd (fun x v w=>rfl) hqm hm hDqm (by positivity : 0≤2*(B+K)) (by positivity : 0≤2*Real.sqrt (e^(-(2*α))))
      hqb hDqb (fun j=>hFb j m)
    simp_rw [hDq] at H
    exact H
  have H := mid_N7_j p (velocityScore f s) F i t V hpm hψm hFm hB hS (by positivity : 0≤2*Real.sqrt (e^(-(2*α)))) hD (by positivity : 0≤CE*e^(-(1:ℝ)/2+d)) hpb (HS s hs) hFb hFr hprow hIBP
  exact H.trans_eq (by ring)
end RieszChaos.ProofsB
