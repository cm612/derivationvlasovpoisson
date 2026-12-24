module
public import ChaosF.Section5.Proofs.FutureStepScales

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3

/-- The three-mark joint occupation threshold, retaining both prescribed
centres as genuine parameters of the product kernel. -/
noncomputable def futureJointKernel (E : Env) (t₀ H U y r u V : ℝ) (k i x : Phase) : ℝ :=
  if y/(4*u)*(r/(4*V))≤∫ t in Ioc 0 H,∫ s in Ioc 0 U,
      futureJointIndicator E t₀ H U y r u k i (x,t,s) then 1 else 0

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem future_joint_kernel_meas {E : Env} {pad Cf cf t₀ H U : ℝ} (hE : E.Good pad Cf cf)
    (ht₀ : t₀∈paddedWindow E.T pad) (hH : 0≤H) (hU : 0≤U)
    (hW : ∀ t∈Icc (-H) U,t₀+t∈paddedWindow E.T pad)
    (y r u V : ℝ) :
    Measurable (fun p : Phase×Phase×Phase=>futureJointKernel E t₀ H U y r u V p.1 p.2.1 p.2.2) := by
  let P := (Phase×Phase×Phase)×(ℝ×ℝ)
  let t : P→ℝ := fun p=> -RepulsiveChaos.tpClamp H p.2.1
  let s : P→ℝ := fun p=>RepulsiveChaos.tpClamp U p.2.2
  have ht : Continuous t := ((RepulsiveChaos.tpClamp_continuous H).comp continuous_snd.fst).neg
  have hs : Continuous s := (RepulsiveChaos.tpClamp_continuous U).comp continuous_snd.snd
  have htW (p : P) : t₀+t p∈paddedWindow E.T pad := by
    apply hW; have hh := RepulsiveChaos.tpClamp_mem hH p.2.1
    exact ⟨by dsimp [t]; linarith [hh.2],by dsimp [t]; linarith [hh.1]⟩
  have hsW (p : P) : t₀+s p∈paddedWindow E.T pad := by
    apply hW; have hh := RepulsiveChaos.tpClamp_mem hU p.2.2
    exact ⟨by dsimp [s]; linarith [hh.1],hh.2⟩
  have hj (w : P→ℝ) (hw : Continuous w) (hwin : ∀ p,t₀+w p∈paddedWindow E.T pad)
      (z : P→Phase) (hz : Continuous z) : Continuous (fun p=>ref E.φ t₀ (w p) (z p)) :=
    hE.flow.joint_continuous.comp_continuous ((continuous_const.add hw).prodMk (continuous_const.prodMk hz))
      (fun p=>⟨hwin p,ht₀,mem_univ _⟩)
  have h₁ := (hj t ht htW (fun p=>p.1.2.2) continuous_fst.snd.snd).measurable
  have h₂ := (hj t ht htW (fun p=>p.1.1) continuous_fst.fst).measurable
  have h₃ := (hj s hs hsW (fun p=>p.1.2.2) continuous_fst.snd.snd).measurable
  have h₄ := (hj s hs hsW (fun p=>p.1.2.1) continuous_fst.snd.fst).measurable
  have h₅ := (hj s hs hsW (fun p=>p.1.1) continuous_fst.fst).measurable
  have hSet : MeasurableSet {p : P | ‖(ref E.φ t₀ (t p) p.1.2.2).1-(ref E.φ t₀ (t p) p.1.1).1‖≤2*y ∧
      ‖(ref E.φ t₀ (t p) p.1.2.2).2-(ref E.φ t₀ (t p) p.1.1).2‖≤2*u ∧
      ‖(ref E.φ t₀ (s p) p.1.2.2).1-(ref E.φ t₀ (s p) p.1.2.1).1‖≤2*r ∧
      ‖(ref E.φ t₀ (s p) p.1.2.2).2-(ref E.φ t₀ (s p) p.1.1).2‖≤2*u} :=
    (measurableSet_le (h₁.fst.sub h₂.fst).norm measurable_const).inter
      ((measurableSet_le (h₁.snd.sub h₂.snd).norm measurable_const).inter
        ((measurableSet_le (h₃.fst.sub h₄.fst).norm measurable_const).inter
          (measurableSet_le (h₃.snd.sub h₅.snd).norm measurable_const)))
  have hA : Measurable (fun p : P=>futureJointIndicator E t₀ H U y r u p.1.1 p.1.2.1 (p.1.2.2,p.2)) :=
    Measurable.ite hSet measurable_const measurable_const
  let Q := Phase×Phase×Phase
  have hA' : Measurable (fun p : (Q×ℝ)×ℝ=>futureJointIndicator E t₀ H U y r u p.1.1.1 p.1.1.2.1 (p.1.1.2.2,p.1.2,p.2)) := by
    change Measurable ((fun p : P=>futureJointIndicator E t₀ H U y r u p.1.1 p.1.2.1 (p.1.2.2,p.2)) ∘ (fun p : (Q×ℝ)×ℝ=>(p.1.1,p.1.2,p.2)))
    exact hA.comp ((measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hI : Measurable (fun p : Q×ℝ=>∫ s in Ioc 0 U,
      futureJointIndicator E t₀ H U y r u p.1.1 p.1.2.1 (p.1.2.2,p.2,s)) :=
    hA'.stronglyMeasurable.integral_prod_right'.measurable
  have hI' : Measurable (fun p : Q=>∫ t in Ioc 0 H,∫ s in Ioc 0 U,
      futureJointIndicator E t₀ H U y r u p.1 p.2.1 (p.2.2,t,s)) :=
    hI.stronglyMeasurable.integral_prod_right'.measurable
  exact Measurable.ite (measurableSet_le measurable_const hI') measurable_const measurable_const

theorem future_joint_kernel_bounds (E : Env) (t₀ H U y r u V : ℝ) (k i x : Phase) :
    0≤futureJointKernel E t₀ H U y r u V k i x ∧ futureJointKernel E t₀ H U y r u V k i x≤1 := by
  unfold futureJointKernel; split <;> norm_num

/-- The uniform conditional row estimate of the three-mark joint
kernel is exactly (w:joint). -/
theorem future_joint_kernel_mean (T pad Cf cf : ℝ) (hp : 0<pad) (hT : 0<T) :
    ∃ C d₀ : ℝ,0<C ∧ 0<d₀ ∧ ∀ E : Env,E.Good pad Cf cf → E.T=T →
      ∀ t₀∈Icc 0 T,∀ H U : ℝ,0≤H → 0≤U → H+U≤d₀ →
      (∀ w∈Icc (-H) U,t₀+w∈paddedWindow T (pad/2)) →
      ∀ (k i : Phase) (y r u V : ℝ),0<y → 0<r → 0<u → 0<V →
      (∫ x,futureJointKernel E t₀ H U y r u V k i x ∂markLaw E.f t₀)≤C*(min y r)^2*max y r*u^2*V := by
  obtain ⟨C,d₀,hC,hd₀,h⟩ := future_joint_test T pad Cf cf hp hT
  refine ⟨C,d₀,hC,hd₀,?_⟩
  intro E hE hET t₀ ht₀ H U hH hU hHU hW k i y r u V hy hr hu hV
  obtain ⟨hm,hp⟩ := h E hE hET t₀ ht₀ H U hH hU hHU hW k i y r u V hy hr hu hV
  let J := {x : Phase | y/(4*u)*(r/(4*V))≤∫ t in Ioc 0 H,∫ s in Ioc 0 U,
      futureJointIndicator E t₀ H U y r u k i (x,t,s)}
  have hEq : futureJointKernel E t₀ H U y r u V k i=J.indicator (fun _=>(1:ℝ)) := by
    funext x; unfold futureJointKernel J
    by_cases hx : y/(4*u)*(r/(4*V))≤∫ t in Ioc 0 H,∫ s in Ioc 0 U,futureJointIndicator E t₀ H U y r u k i (x,t,s) <;> simp [hx]
  rw [hEq,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,Measure.real_def]
  exact hp

end ChaosF.Proofs
