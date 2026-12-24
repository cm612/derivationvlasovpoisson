module
public import ChaosF.Section5.Proofs.FutureJointHit

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal

/-- The single-encounter occupation weight for either time orientation.
The velocity test can be omitted for the velocity-free future visit. -/
noncomputable def futureOneIndicator (E : Env) (t₀ H r v : ℝ) (back vel : Bool)
    (p : (Phase×Phase)×ℝ) : ℝ :=
  let t := (if back then -1 else 1)*RepulsiveChaos.tpClamp H p.2
  if ‖(ref E.φ t₀ t p.1.1).1-(ref E.φ t₀ t p.1.2).1‖≤2*r ∧
      (vel=true → ‖(ref E.φ t₀ t p.1.1).2-(ref E.φ t₀ t p.1.2).2‖≤2*v) then 1 else 0

noncomputable def futureOneOccupation (E : Env) (t₀ H r v : ℝ) (back vel : Bool)
    (x y : Phase) : ℝ := ∫ t in Ioc 0 H,futureOneIndicator E t₀ H r v back vel ((x,y),t)

noncomputable def futureOneKernel (E : Env) (t₀ H r v : ℝ) (back vel : Bool)
    (x y : Phase) : ℝ := if r/(4*v)≤futureOneOccupation E t₀ H r v back vel x y then 1 else 0

theorem future_one_indicator_meas {E : Env} {pad Cf cf t₀ H : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hH : 0≤H)
    (hW : ∀ w∈Icc (-H) H,t₀+w∈paddedWindow E.T pad)
    (r v : ℝ) (back vel : Bool) :
    Measurable (futureOneIndicator E t₀ H r v back vel) := by
  classical
  let P := (Phase×Phase)×ℝ
  let t : P→ℝ := fun p=>(if back then -1 else 1)*RepulsiveChaos.tpClamp H p.2
  have ht : Continuous t := continuous_const.mul ((RepulsiveChaos.tpClamp_continuous H).comp continuous_snd)
  have hw (p : P) : t₀+t p∈paddedWindow E.T pad := by
    apply hW
    have hp := RepulsiveChaos.tpClamp_mem hH p.2
    cases back <;> dsimp [t] <;> norm_num <;> exact ⟨by linarith [hp.1,hp.2],by linarith [hp.1,hp.2]⟩
  have hj (z : P→Phase) (hz : Continuous z) : Continuous (fun p=>ref E.φ t₀ (t p) (z p)) :=
    hE.flow.joint_continuous.comp_continuous ((continuous_const.add ht).prodMk (continuous_const.prodMk hz))
      (fun p=>⟨hw p,ht₀,mem_univ _⟩)
  have hx := (hj (fun p=>p.1.1) continuous_fst.fst).measurable
  have hy := (hj (fun p=>p.1.2) continuous_fst.snd).measurable
  have h₁ : MeasurableSet {p : P | ‖(ref E.φ t₀ (t p) p.1.1).1-(ref E.φ t₀ (t p) p.1.2).1‖≤2*r} :=
    measurableSet_le (hx.fst.sub hy.fst).norm measurable_const
  have h₂ : MeasurableSet {p : P | ‖(ref E.φ t₀ (t p) p.1.1).2-(ref E.φ t₀ (t p) p.1.2).2‖≤2*v} :=
    measurableSet_le (hx.snd.sub hy.snd).norm measurable_const
  have hset : MeasurableSet {p : P | ‖(ref E.φ t₀ (t p) p.1.1).1-(ref E.φ t₀ (t p) p.1.2).1‖≤2*r ∧
      (vel=true → ‖(ref E.φ t₀ (t p) p.1.1).2-(ref E.φ t₀ (t p) p.1.2).2‖≤2*v)} := by
    cases vel
    · simpa using h₁
    · convert h₁.inter h₂ using 1
      ext p; simp
  exact Measurable.ite hset measurable_const measurable_const

theorem future_one_kernel_facts {E : Env} {pad Cf cf t₀ H : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hH : 0≤H)
    (hW : ∀ w∈Icc (-H) H,t₀+w∈paddedWindow E.T pad)
    (r v : ℝ) (back vel : Bool) :
    Measurable (Function.uncurry (futureOneKernel E t₀ H r v back vel)) ∧
      (∀ x y,futureOneKernel E t₀ H r v back vel x y=futureOneKernel E t₀ H r v back vel y x) ∧
      ∀ x y,0≤futureOneKernel E t₀ H r v back vel x y ∧ futureOneKernel E t₀ H r v back vel x y≤1 := by
  have hm := (future_one_indicator_meas hE ht₀ hH hW r v back vel).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Ioc (0:ℝ) H))
  refine ⟨Measurable.ite (measurableSet_le measurable_const hm.measurable) measurable_const measurable_const,?_,?_⟩
  · intro x y
    unfold futureOneKernel futureOneOccupation
    congr 2
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp only [futureOneIndicator]
    rw [norm_sub_rev ((ref E.φ t₀ _ x).1),norm_sub_rev ((ref E.φ t₀ _ x).2)]
  · intro x y
    unfold futureOneKernel
    split <;> norm_num

end ChaosF.Proofs
