module
public import RieszChaos.ProofsB.Mid.MidN7DoubleJTransferred
public import RieszChaos.ProofsB.Mid.MidN7JDiffIBP
public import RieszChaos.ProofsB.Mid.MidImpulseFirstRow
public import RieszChaos.ProofsB.Mid.MidImpulseUniform
public import RieszChaos.ProofsB.Cut.MixComplementIBP
public import RieszChaos.ProofsB.Cut.MixComplementOuterForce
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Mid.MidScalarChordFirstRow
public import RieszChaos.ProofsB.Mid.MidOuterForceUniform
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs RieszChaos.N2 MeasureTheory Set
open scoped InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 755000 in
theorem cut_mix_complement_N7_doublej (V : CutTrial)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F)
    (hα2 : V.α ≤ 2) {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-V.α) :
    ∃ L₀ C : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℝ}, s ∈ Icc 0 V.T →
    ∀ {S : ℝ}, cut_nine_slice (V.F N) s S →
    ∀ L : ℝ,0<L→L≤L₀→
    ∀ c B ν e : ℝ,0<c→c≤B→4*B≤1→0<ν→0<e→e≤1→∀ isI : Bool,∀ mark : Phase,
    let A := n2A V.α (V.F N) V.χ B c ν L s V.flow.Φ
    let I (x : Phase) := if isI then x else mark
    let U (x : Phase) := if isI then A x mark else A mark x
    let μ := vlasovMeasure (V.F N) s
    let F := midOuterForce V.α e μ
    ∀ p : Phase→Phase→ℝ,Measurable (Function.uncurry p)→
    (∀ x : Pos,∀ j,ContDiff ℝ 1 (fun v : Pos=>p (x,v) j))→
    (∀ x : Pos,∀ i,Differentiable ℝ (fun v : Pos=>p i (x,v)))→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2)→
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2)→
    ∀ P₀ K D : ℝ,0≤P₀→0≤K→0≤D→(∀ i j,|p i j|≤P₀)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤K)→
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2‖≤K)→
    (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖ ∂μ≤ENNReal.ofReal D)→
    let V (x j m : Phase) := (fderiv ℝ (fun v : Pos=>p ((I x).1,(I x).2+(N:ℝ)⁻¹•U x) (j.1,v)) j.2-
        fderiv ℝ (fun v : Pos=>p (I x) (j.1,v)) j.2) (F j m)
    (∫ m,(∫ x,∫ j,V x j m ∂μ ∂μ)^2 ∂μ)≤(C*S*e^(-(1:ℝ)/2+d)*L*(shellJ B c:ℝ)*B^(1+d)*D/(N:ℝ))^2 := by
  obtain ⟨CE,hCE,HE⟩ := cut_mix_complement_outer_force V hm hd hdhalf hdα
  obtain ⟨CR,hCR,L₁,hL₁,hL₁1,HR⟩ := cut_mix_impulse_norm_rows V hm hα2
  obtain ⟨_,_,L₂,hL₂,hL₂1,HA⟩ := cut_mix_complement_impulse_rows V hm hα2
  refine ⟨min L₁ L₂,CE*CR,lt_min hL₁ hL₂,(min_le_left _ _).trans hL₁1,by positivity,?_⟩
  intro N hN₁ s hs S W L hL hLL c b ν e hc hcB hB4 hν he he1 isI mark A I U μ F p hpm hpd1 hpd2 hDm1 hDm2 B K D hB hK hD hpb hDb1 hDb2 hDr V'
  let f := V.F N
  let α := V.α
  have hα := V.hα
  have hN : 0 < N := by omega
  let _ : IsProbabilityMeasure μ := W.prob
  have hS := W.nonneg
  have hL1 := hLL.trans ((min_le_left _ _).trans hL₁1)
  have htri := cut_mix_complement_tri_weight hL
  have hmtri : Measurable (fun u : ℝ => 1-u/L) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,hAb,_,_⟩ := HA N hN₁ s hs L hL (hLL.trans (min_le_right _ _)) c b ν d hc hcB hB4 hν hd hdhalf hdα
  have hIm : Measurable I := by cases isI; exact measurable_const; exact measurable_id
  have hUm : Measurable U := by
    cases isI
    · have hm : Measurable (fun x : Phase=>(mark,x)) := measurable_const.prodMk measurable_id
      change Measurable (Function.uncurry A ∘ (fun x : Phase=>(mark,x)))
      exact hAm.comp hm
    · have hm : Measurable (fun x : Phase=>(x,mark)) := measurable_id.prodMk measurable_const
      change Measurable (Function.uncurry A ∘ (fun x : Phase=>(x,mark)))
      exact hAm.comp hm
  have hUb (x : Phase) : ‖U x‖≤2*L*c^(-α) := by
    cases isI
    · exact hAb mark x
    · exact hAb x mark
  let R := CR*L*(shellJ b c:ℝ)*b^(1+d)
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hUr : ∫ x,‖U x‖ ∂μ≤R := by
    have H := (HR N hN₁ s hs L hL (hLL.trans (min_le_left _ _)) c b ν d hc hcB hB4 hν hd hdhalf hdα (fun u=>1-u/L) hmtri htri).1
    cases isI
    · exact H.2.2.1 mark
    · exact H.2.2.2 mark
  have hFm : Measurable (Function.uncurry F) := (mid_force_split_measurable α e μ).2
  have hψm : Measurable (velocityScore f s) := W.meas
  have hFb (j m : Phase) : ‖F j m‖≤2*Real.sqrt (e^(-(2*α))) := mid_outer_force_uniform (by linarith [hα.1]) he _ _
  have hFr (j : Phase) : ∫ m,‖F j m‖^2 ∂μ≤(CE*e^(-(1:ℝ)/2+d))^2 := (HE N hN₁ s hs e he he1).2 j
  have hprow (i : Phase) (t : Pos) : ∫ j,|p (i.1,i.2+t) j-p i j| ∂μ≤‖t‖*D := by
    have hm : Measurable (fun q : ℝ×Phase=>‖fderiv ℝ (fun v : Pos=>p (i.1,v) q.2) (i.2+q.1•t)‖) := by
      have hmap : Measurable (fun q : ℝ×Phase=>((i.1,i.2+q.1•t),q.2)) :=
        (measurable_const.prodMk (measurable_const.add (measurable_fst.smul measurable_const))).prodMk measurable_snd
      exact (hDm1.comp hmap).norm
    exact mid_scalar_chord_first_row p i.1 i.2 t hpm (hpd1 i.1) hm hB hK hD hpb (fun v j=>hDb1 (i.1,v) j) (fun v=>hDr (i.1,v))
  let W' (q : Phase×Phase) (m : Phase) := -(p ((I q.1).1,(I q.1).2+(N:ℝ)⁻¹•U q.1) q.2-p (I q.1) q.2)*⟪velocityScore f s q.2,F q.2 m⟫_ℝ
  have hIBP (x m : Phase) : (∫ j,V' x j m ∂μ)=∫ j,W' (x,j) m ∂μ :=
    cut_mix_complement_N7_j_diff_ibp W (I x) ((N:ℝ)⁻¹•U x) F hFm (fun x v w m=>rfl) p hpm hpd2 hDm2 hB hK (by positivity) hpb hDb2 hFb m
  have hWm (m : Phase) : Measurable (fun q : Phase×Phase=>W' q m) := by
    have hmap : Measurable (fun q : Phase×Phase=>(I q.1,q.2)) := (hIm.comp measurable_fst).prodMk measurable_snd
    have hmap' : Measurable (fun q : Phase×Phase=>(((I q.1).1,(I q.1).2+(N:ℝ)⁻¹•U q.1),q.2)) :=
      ((hIm.comp measurable_fst).fst.prodMk ((hIm.comp measurable_fst).snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul (hUm.comp measurable_fst)))).prodMk measurable_snd
    have hd' : Measurable (fun q : Phase×Phase=>p ((I q.1).1,(I q.1).2+(N:ℝ)⁻¹•U q.1) q.2-p (I q.1) q.2) :=
      (hpm.comp hmap').sub (hpm.comp hmap)
    have hmapF : Measurable (fun q : Phase×Phase=>(q.2,m)) := measurable_snd.prodMk measurable_const
    have hFmm : Measurable (fun q : Phase×Phase=>F q.2 m) := by
      change Measurable (Function.uncurry F ∘ (fun q : Phase×Phase=>(q.2,m)))
      exact hFm.comp hmapF
    exact hd'.neg.mul ((hψm.comp measurable_snd).inner hFmm)
  have hWi (m : Phase) : Integrable (fun q : Phase×Phase=>W' q m) (μ.prod μ) := by
    refine (integrable_const (2*B*(S*(2*Real.sqrt (e^(-(2*α))))))).mono' (hWm m).aestronglyMeasurable (ae_of_all _ fun q=>?_)
    unfold W'
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith [hpb ((I q.1).1,(I q.1).2+(N:ℝ)⁻¹•U q.1) q.2,hpb (I q.1) q.2]))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (W.bound q.2) (hFb q.2 m) (norm_nonneg _) hS)) (abs_nonneg _) (by positivity)
  simp_rw [hIBP,←integral_prod _ (hWi _)]
  have H := mid_N7_double_j_transferred (μ:=μ) hN I U p (velocityScore f s) F hIm hUm hpm hψm hFm hB
    (by positivity : 0≤2*L*c^(-α)) hS (by positivity : 0≤2*Real.sqrt (e^(-(2*α)))) hR hD (by positivity : 0≤CE*e^(-(1:ℝ)/2+d))
    hpb hUb W.bound hFb hUr hprow hFr
  exact H.trans_eq (by unfold R; ring)
end RieszChaos.ProofsB
