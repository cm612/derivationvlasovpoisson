module
public import RieszChaos.ProofsB.Mid.MidN7TripleTransferred
public import RieszChaos.ProofsB.Mid.MidN7JDiffIBP
public import RieszChaos.ProofsB.Mid.MidImpulseSecondRow
public import RieszChaos.ProofsB.Mid.MidImpulseUniform
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact
public import RieszChaos.ProofsB.Mid.MidN7JIBP
public import RieszChaos.ProofsB.Mid.MidScalarChordFirstRow
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 MeasureTheory Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000
/-- Physical fully integrated j,k column at fixed i, using the exact scalar second chord and centered A. -/
theorem mid_N7_triple_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
    ∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→∀ N : ℕ,0<N→∀ i : Phase,
    let A := n2A α f χ B c ν L s Φ
    let U := A i
    let μ := vlasovMeasure f s
    let F := midOuterForce α e μ
    ∀ p : Phase→Phase→ℝ,Measurable (Function.uncurry p)→
    (∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>p (x,v) j))→
    (∀ x : Pos,∀ i,Differentiable ℝ (fun v : Pos=>p i (x,v)))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2)) q.1.2)→
    ∀ P₀ K H D : ℝ,0≤P₀→0≤K→0≤H→0≤D→(∀ i j,|p i j|≤P₀)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤K)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2‖≤K)→
    (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) j)) i.2‖≤H)→
    (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) j)) i.2‖ ∂μ≤ENNReal.ofReal D)→
    let V (x j m : Phase) := (fderiv ℝ (fun v : Pos=>p (i.1,i.2+(N:ℝ)⁻¹•U x) (j.1,v)) j.2-
        fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2) (F j m)
    (∫ m,(∫ x,∫ j,V x j m ∂μ ∂μ)^2 ∂μ)≤(C*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)^2*B^(2*d)*D/(N:ℝ)^2)^2 := by
  obtain ⟨CE,hCE,HE⟩ := mid_force_split_rows hα.1 hd hdhalf (by linarith) hb hframe
  obtain ⟨S,hS,HS⟩ := pr_score_bound hb.toC2
  obtain ⟨CR,hCR,L₀,hL₀,hL₀1,HR⟩ := mid_impulse_second_row hα hα2 hb hframe
  obtain ⟨CS,hCS,Hsup⟩ := mid_impulse_uniform hα.1 hb hframe hχ
  refine ⟨L₀,CE*S*CR^2,hL₀,hL₀1,by positivity,?_⟩
  intro s hs L hL hLL c b ν e hc hcB hB4 hν he he1 N hN i A U μ F p hpm hpd1 hpd2 hDm1 hDm2 hD2m B K H D hB hK hH hD hpb hDb1 hDb2 hD2b hDr V
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs'
  have hL1 := hLL.trans hL₀1
  have htri (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,_⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri
  change Measurable (Function.uncurry A) at hAm
  have hUm : Measurable U := by
    have hm : Measurable (fun x : Phase=>(i,x)) := measurable_const.prodMk measurable_id
    change Measurable (Function.uncurry A ∘ (fun x : Phase=>(i,x)))
    exact hAm.comp hm
  have hUb (x : Phase) : ‖U x‖≤2*L*c^(-α) := (Hsup s hs L hL hL1 c b ν hc hcB hν (fun u=>1-u/L) hmtri htri i x).1
  let R := CR*Real.sqrt L*(shellJ b c:ℝ)*b^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hUr : ∫ x,‖U x‖^2 ∂μ≤R^2 :=
    (HR s hs L hL hLL c b ν d hc hcB hB4 hν hd hdhalf hdα χ hχ (fun u=>1-u/L) hmtri htri i).2.2.1
  have hUc : ∫ x,U x ∂μ=0 := mid_impulse_center_exact hα.1 hb hframe hχ hs hL hL1 hc hcB hν (fun u=>1-u/L) hmtri htri i
  have hFm : Measurable (Function.uncurry F) := (mid_force_split_measurable α e μ).2
  have hψm : Measurable (velocityScore f s) := (pr_score_continuous hb.toC2 hs').measurable
  have hFb (j m : Phase) : ‖F j m‖≤2*Real.sqrt (e^(-(2*α))) := mid_outer_force_uniform (by linarith [hα.1]) he _ _
  have hFr (j : Phase) : ∫ m,‖F j m‖^2 ∂μ≤(CE*e^(-(1:ℝ)/2+d))^2 := (HE s hs' e he he1 j).2.2.2.2.2.2
  have hm1 : Measurable (fun j=>fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2) := by
    have hm : Measurable (fun j : Phase=>(i,j)) := measurable_const.prodMk measurable_id
    exact hDm1.comp hm
  have hm2 : Measurable (fun q : Pos×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) q.2)) q.1) := by
    have hm : Measurable (fun q : Pos×Phase=>((i.1,q.1),q.2)) := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact hD2m.comp hm
  let W (q : Phase×Phase) (m : Phase) := -(p (i.1,i.2+(N:ℝ)⁻¹•U q.1) q.2-p i q.2)*⟪velocityScore f s q.2,F q.2 m⟫_ℝ
  have hIBP (x m : Phase) : (∫ j,V x j m ∂μ)=∫ j,W (x,j) m ∂μ :=
    mid_N7_j_diff_ibp hb hframe hs' i ((N:ℝ)⁻¹•U x) F hFm (fun x v w m=>rfl) p hpm hpd2 hDm2 hB hK (by positivity) hpb hDb2 hFb m
  have hWm (m : Phase) : Measurable (fun q : Phase×Phase=>W q m) := by
    have hmap : Measurable (fun q : Phase×Phase=>(i,q.2)) := measurable_const.prodMk measurable_snd
    have hmap' : Measurable (fun q : Phase×Phase=>((i.1,i.2+(N:ℝ)⁻¹•U q.1),q.2)) :=
      (measurable_const.prodMk (measurable_const.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul (hUm.comp measurable_fst)))).prodMk measurable_snd
    have hd' : Measurable (fun q : Phase×Phase=>p (i.1,i.2+(N:ℝ)⁻¹•U q.1) q.2-p i q.2) :=
      (hpm.comp hmap').sub (hpm.comp hmap)
    have hmapF : Measurable (fun q : Phase×Phase=>(q.2,m)) := measurable_snd.prodMk measurable_const
    have hFmm : Measurable (fun q : Phase×Phase=>F q.2 m) := by
      change Measurable (Function.uncurry F ∘ (fun q : Phase×Phase=>(q.2,m)))
      exact hFm.comp hmapF
    exact hd'.neg.mul ((hψm.comp measurable_snd).inner hFmm)
  have hWi (m : Phase) : Integrable (fun q : Phase×Phase=>W q m) (μ.prod μ) := by
    refine (integrable_const (2*B*(S*(2*Real.sqrt (e^(-(2*α))))))).mono' (hWm m).aestronglyMeasurable (ae_of_all _ fun q=>?_)
    unfold W
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith [hpb (i.1,i.2+(N:ℝ)⁻¹•U q.1) q.2,hpb i q.2]))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (HS s hs' q.2) (hFb q.2 m) (norm_nonneg _) hS)) (abs_nonneg _) (by positivity)
  simp_rw [hIBP,←integral_prod _ (hWi _)]
  have H' := mid_N7_triple_transferred (μ:=μ) hN i U p (velocityScore f s) F hUm hpm hψm hFm
    (hpd1 i.1) hm1 hm2 hB hK hH (by positivity : 0≤2*L*c^(-α)) hS (by positivity : 0≤2*Real.sqrt (e^(-(2*α)))) hR hD (by positivity : 0≤CE*e^(-(1:ℝ)/2+d))
    hpb (hDb1 i) (fun v j=>hD2b (i.1,v) j) (fun v=>hDr (i.1,v)) hUb hUc hUr (HS s hs') hFb hFr
  refine H'.trans_eq ?_
  unfold R
  have hbpow : (b^d)^2=b^(2*d) := by rw [←Real.rpow_natCast,←Real.rpow_mul (hc.trans_le hcB).le]; congr 1; ring
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL.le,hbpow]
  ring
end RieszChaos.ProofsB
