module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.FutureDwellRectangle

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter ChaosF.S3
open scoped ENNReal

/-- The clamped joint occupation indicator. At the future visit its
position centre is the mark i and its velocity centre is still k. -/
noncomputable def futureJointIndicator (E : Env) (t₀ H T y r u : ℝ)
    (k i : Phase) (p : Phase×(ℝ×ℝ)) : ℝ :=
  let t := RepulsiveChaos.tpClamp H p.2.1
  let s := RepulsiveChaos.tpClamp T p.2.2
  if ‖(ref E.φ t₀ (-t) p.1).1-(ref E.φ t₀ (-t) k).1‖≤2*y ∧
      ‖(ref E.φ t₀ (-t) p.1).2-(ref E.φ t₀ (-t) k).2‖≤2*u ∧
      ‖(ref E.φ t₀ s p.1).1-(ref E.φ t₀ s i).1‖≤2*r ∧
      ‖(ref E.φ t₀ s p.1).2-(ref E.φ t₀ s k).2‖≤2*u then 1 else 0

theorem future_joint_indicator_meas {E : Env} {pad Cf cf t₀ H T : ℝ} (hE : E.Good pad Cf cf)
    (ht₀ : t₀∈paddedWindow E.T pad) (hH : 0≤H) (hT : 0≤T)
    (hW : ∀ w∈Icc (-H) T,t₀+w∈paddedWindow E.T pad)
    (y r u : ℝ) (k i : Phase) : Measurable (futureJointIndicator E t₀ H T y r u k i) := by
  let P := Phase×(ℝ×ℝ)
  let t : P→ℝ := fun p=> -RepulsiveChaos.tpClamp H p.2.1
  let s : P→ℝ := fun p=> RepulsiveChaos.tpClamp T p.2.2
  have ht : Continuous t := ((RepulsiveChaos.tpClamp_continuous H).comp (continuous_snd.fst)).neg
  have hs : Continuous s := (RepulsiveChaos.tpClamp_continuous T).comp (continuous_snd.snd)
  have htW (p : P) : t₀+t p∈paddedWindow E.T pad := by
    apply hW
    have hh := RepulsiveChaos.tpClamp_mem hH p.2.1
    exact ⟨by dsimp [t]; linarith [hh.2],by dsimp [t]; linarith [hh.1]⟩
  have hsW (p : P) : t₀+s p∈paddedWindow E.T pad := by
    apply hW
    have hh := RepulsiveChaos.tpClamp_mem hT p.2.2
    exact ⟨by dsimp [s]; linarith [hh.1],hh.2⟩
  have hj (w : P→ℝ) (hw : Continuous w) (hwin : ∀ p,t₀+w p∈paddedWindow E.T pad)
      (z : P→Phase) (hz : Continuous z) : Continuous (fun p=>ref E.φ t₀ (w p) (z p)) :=
    hE.flow.joint_continuous.comp_continuous ((continuous_const.add hw).prodMk (continuous_const.prodMk hz))
      (fun p=>⟨hwin p,ht₀,mem_univ _⟩)
  have h₁ := (hj t ht htW (fun p=>p.1) continuous_fst).measurable
  have h₂ := (hj t ht htW (fun _=>k) continuous_const).measurable
  have h₃ := (hj s hs hsW (fun p=>p.1) continuous_fst).measurable
  have h₄ := (hj s hs hsW (fun _=>i) continuous_const).measurable
  have h₅ := (hj s hs hsW (fun _=>k) continuous_const).measurable
  have hset : MeasurableSet {p : P | ‖(ref E.φ t₀ (t p) p.1).1-(ref E.φ t₀ (t p) k).1‖≤2*y ∧
      ‖(ref E.φ t₀ (t p) p.1).2-(ref E.φ t₀ (t p) k).2‖≤2*u ∧
      ‖(ref E.φ t₀ (s p) p.1).1-(ref E.φ t₀ (s p) i).1‖≤2*r ∧
      ‖(ref E.φ t₀ (s p) p.1).2-(ref E.φ t₀ (s p) k).2‖≤2*u} :=
    (measurableSet_le (h₁.fst.sub h₂.fst).norm measurable_const).inter
      ((measurableSet_le (h₁.snd.sub h₂.snd).norm measurable_const).inter
        ((measurableSet_le (h₃.fst.sub h₄.fst).norm measurable_const).inter
          (measurableSet_le (h₃.snd.sub h₅.snd).norm measurable_const)))
  exact Measurable.ite hset measurable_const measurable_const

theorem future_joint_indicator_bounds (E : Env) (t₀ H T y r u : ℝ) (k i : Phase)
    (p : Phase×(ℝ×ℝ)) : 0≤futureJointIndicator E t₀ H T y r u k i p ∧
        futureJointIndicator E t₀ H T y r u k i p≤1 := by
  dsimp only [futureJointIndicator]
  split <;> norm_num

/-- Measurable set of marks passing the joint occupation threshold;
its mass has exactly the scaling needed for (w:joint). -/
theorem future_joint_test (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) :
    ∃ C d₀ : ℝ,0<C ∧ 0<d₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
    ∀ t₀∈Icc 0 T,∀ H U : ℝ,0≤H → 0≤U → H+U≤d₀ →
    (∀ w∈Icc (-H) U,t₀+w∈paddedWindow T (pad/2)) →
    ∀ (k i : Phase) (y r u V : ℝ),0<y → 0<r → 0<u → 0<V →
      let A := futureJointIndicator E t₀ H U y r u k i
      let l₀ := y/(4*u)*(r/(4*V))
      let J := {x : Phase | l₀≤∫ t in Ioc 0 H,∫ s in Ioc 0 U,A (x,t,s)}
      MeasurableSet J ∧ (markLaw E.f t₀ J).toReal≤C*(min y r)^2*max y r*u^2*V := by
  obtain ⟨C,d₀,hC,hd₀,hmass⟩ := future_joint_mass T pad Cf cf hp hT
  refine ⟨4096*C,d₀,by positivity,hd₀,?_⟩
  intro E hE hET t₀ ht₀ H U hH hU hHU hW k i y r u V hy hr hu hV
  let A := futureJointIndicator E t₀ H U y r u k i
  let l₀ := y/(4*u)*(r/(4*V))
  let J := {x : Phase | l₀≤∫ t in Ioc 0 H,∫ s in Ioc 0 U,A (x,t,s)}
  change MeasurableSet J ∧ _
  have ht₀W : t₀∈paddedWindow E.T pad := by rw [hET]; exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  have hW' (w : ℝ) (hw : w∈Icc (-H) U) : t₀+w∈paddedWindow E.T pad := by
    rw [hET]; exact ⟨by linarith [(hW w hw).1],by linarith [(hW w hw).2]⟩
  have hAm := future_joint_indicator_meas hE ht₀W hH hU hW' y r u k i
  have hAb := future_joint_indicator_bounds E t₀ H U y r u k i
  let ν := volume.restrict (Ioc (0:ℝ) H)
  let σ := volume.restrict (Ioc (0:ℝ) U)
  have hJ : MeasurableSet J := by
    have hA' : Measurable (fun p : (Phase×ℝ)×ℝ=>A (p.1.1,p.1.2,p.2)) := hAm.comp (by fun_prop)
    have hI : Measurable (fun p : Phase×ℝ=>∫ s,A (p.1,p.2,s) ∂σ) :=
      hA'.stronglyMeasurable.integral_prod_right'.measurable
    exact measurableSet_le measurable_const hI.stronglyMeasurable.integral_prod_right'.measurable
  let μ := markLaw E.f t₀
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData t₀ ht₀W).1
  have hl₀ : 0<l₀ := by unfold l₀; positivity
  have hUpper (t : ℝ) (ht : t∈Ioc 0 H) (s : ℝ) (hs : s∈Ioc 0 U) :
      (∫ x,A (x,t,s) ∂μ)≤C*(min (2*y) (2*r))^3*min ((2*u)^3) ((max (2*y) (2*r))^3/(t+s)^3) := by
    have htp : t₀-t∈paddedWindow T (pad/2) := by
      rw [sub_eq_add_neg]; apply hW; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hsp : t₀+s∈paddedWindow T (pad/2) := hW s ⟨by linarith [hs.1],hs.2⟩
    let p := ref E.φ t₀ (-t) k
    let p' : Phase := ((ref E.φ t₀ s i).1,(ref E.φ t₀ s k).2)
    let W := {x : Phase | ‖(ref E.φ t₀ (-t) x).1-p.1‖≤2*y ∧
      ‖(ref E.φ t₀ (-t) x).2-p.2‖≤2*u ∧
      ‖(ref E.φ t₀ s x).1-p'.1‖≤2*r ∧ ‖(ref E.φ t₀ s x).2-p'.2‖≤2*u}
    have hEq : (fun x=>A (x,t,s))=W.indicator (fun _=> (1:ℝ)) := by
      funext x
      simp only [A,futureJointIndicator,RepulsiveChaos.tpClamp_of_mem (Ioc_subset_Icc_self ht),
        RepulsiveChaos.tpClamp_of_mem (Ioc_subset_Icc_self hs),W,p,p',Set.indicator,Set.mem_setOf_eq]
    have hWm : MeasurableSet W := by
      have hm := hAm.comp (show Measurable (fun x : Phase=>(x,t,s)) by fun_prop)
      have hh : W={x | A (x,t,s)=1} := by
        ext x
        change x∈W ↔ (fun x=>A (x,t,s)) x=1
        rw [hEq]
        by_cases hx : x∈W <;> simp [hx]
      rw [hh]
      exact measurableSet_eq_fun hm measurable_const
    rw [hEq,integral_indicator hWm,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def]
    exact hmass E hE hET t₀ ht₀ t s ht.1.le hs.1.le (by linarith [ht.1,hs.1])
      (by linarith [ht.2,hs.2]) htp hsp p p' (2*y) (2*r) (2*u) (by positivity) (by positivity) (by positivity)
  have hh := future_joint_dwell μ H U (max (2*y) (2*r)) (2*u) C (min (2*y) (2*r)) l₀
    hH hU (by positivity) (by positivity) hC.le (by positivity) hl₀ J hJ A hAm hAb (fun x hx=>hx) hUpper
  refine ⟨hJ,hh.trans_eq ?_⟩
  have hm : min (2*y) (2*r)=2*min y r := by rw [mul_min_of_nonneg _ _ (by norm_num)]
  have hM : max (2*y) (2*r)=2*max y r := by rw [mul_max_of_nonneg _ _ (by norm_num)]
  rw [hm,hM]
  unfold l₀
  have hprod : min y r*max y r=y*r := by
    by_cases hyr : y≤r
    · rw [min_eq_left hyr,max_eq_right hyr]
    · rw [min_eq_right (le_of_not_ge hyr),max_eq_left (le_of_not_ge hyr),mul_comm]
  field_simp
  rw [← hprod]
  ring

end ChaosF.Proofs
