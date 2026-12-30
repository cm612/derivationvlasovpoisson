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
/-- Actual difference of second-mark derivative transferred to score
for arbitrary first-mark shift and physical velocity-independent F. -/
theorem mid_N7_j_diff_ibp {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s∈profileTimeInterval T)
    (i : Phase) (t : Pos) (F : Phase→Phase→Pos)
    (hFm : Measurable (Function.uncurry F))
    (hFv : ∀ x v w : Pos,∀ m,F (x,v) m=F (x,w) m)
    (p : Phase→Phase→ℝ) (hpm : Measurable (Function.uncurry p))
    (hpd2 : ∀ x : Pos,∀ i,Differentiable ℝ (fun v : Pos=>p i (x,v)))
    (hDm2 : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2))
    {B K E : ℝ} (hB : 0≤B) (hK : 0≤K) (hE : 0≤E)
    (hpb : ∀ i j,|p i j|≤B)
    (hDb2 : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2‖≤K)
    (hFb : ∀ j m,‖F j m‖≤E) (m : Phase) :
    (∫ j,(fderiv ℝ (fun v : Pos=>p (i.1,i.2+t) (j.1,v)) j.2-
        fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2) (F j m) ∂(vlasovMeasure f s))=
      ∫ j,-(p (i.1,i.2+t) j-p i j)*⟪velocityScore f s j,F j m⟫_ℝ ∂(vlasovMeasure f s) := by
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
  have hm : Measurable (fun j : Phase=>F j m) := by
    have hmap : Measurable (fun j : Phase=>(j,m)) := measurable_id.prodMk measurable_const
    change Measurable (Function.uncurry F ∘ (fun j : Phase=>(j,m)))
    exact hFm.comp hmap
  have H := mid_N7_j_ibp hb hframe hs q (fun j=>F j m) hqd (fun x v w=>hFv x v w m) hqm hm hDqm (by positivity : 0≤2*(B+K)) hE
      hqb hDqb (fun j=>hFb j m)
  simp_rw [hDq] at H
  exact H
end RieszChaos.ProofsB
