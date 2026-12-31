module

public import RieszChaos.ProofsB.Cut.OuterMixScoreKernel
public import RieszChaos.ProofsB.Cut.SubMixtureHintCenter

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- Exact separate centring of the softened annulus source. -/
def cut_outer_soft_center_at (D : CutTrial) : Prop :=
  ∀ N ≥ 1, ∀ a r : ℝ, 0 < a → a ≤ r → ∀ t ∈ profileTimeInterval D.T,
    IsSeparatelyCentred (vlasovMeasure (D.F N) t) (bKernel (cut_outer_soft_pair D N a r) t)

noncomputable def cut_outer_soft_advected (D : CutTrial) (N : ℕ) (a r s u : ℝ)
    (z w : Phase) : ℝ :=
  let t := micClamp D.T (s+u)
  bKernel (cut_outer_soft_pair D N a r) t (D.flow.Φ t s z) (D.flow.Φ t s w)

set_option maxHeartbeats 600000 in
theorem cut_outer_soft_advected_cont (D : CutTrial) {N : ℕ} {a r s : ℝ}
    (hQ : CutParam (fun t (w : Phase × Phase) => bKernel (cut_outer_soft_pair D N a r)
      (micClamp D.T t) w.1 w.2)) :
    Continuous (fun p : (Phase × Phase) × ℝ => cut_outer_soft_advected D N a r s p.2 p.1.1 p.1.2) := by
  let τ (p : (Phase × Phase) × ℝ) := micClamp D.T (s+p.2)
  let x (p : (Phase × Phase) × ℝ) := D.flow.Φ (τ p) s p.1.1
  let y (p : (Phase × Phase) × ℝ) := D.flow.Φ (τ p) s p.1.2
  have hτ : Continuous τ := (micClamp_continuous D.T).comp (continuous_const.add continuous_snd)
  have hΦ := (cut_path_flow_all D).continuous
  have hx : Continuous x := hΦ.comp (hτ.prodMk (continuous_const.prodMk continuous_fst.fst))
  have hy : Continuous y := hΦ.comp (hτ.prodMk (continuous_const.prodMk continuous_fst.snd))
  let Q (v : ℝ × Phase × Phase) :=
    bKernel (cut_outer_soft_pair D N a r) (micClamp D.T v.1) v.2.1 v.2.2
  have hQc : Continuous Q := hQ.cont
  change Continuous (Q ∘ fun p : (Phase × Phase) × ℝ => (s+p.2,x p,y p))
  exact hQc.comp ((continuous_const.add continuous_snd).prodMk (hx.prodMk hy))

set_option maxHeartbeats 720000 in
theorem cut_outer_soft_time_center (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (hc : cut_outer_soft_center_at D)
    {N : ℕ} (hN : 1 ≤ N) {a r h s B : ℝ} (hA : 0 < a) (hAR : a ≤ r) (hh : 0 < h)
    (hs : s ∈ profileTimeInterval D.T) (hB : 0 ≤ B)
    (hcap : ∀ t ∈ profileTimeInterval D.T, ∀ z w, ‖bKernel (cut_outer_soft_pair D N a r) t z w‖ ≤ B) :
    let J (z w : Phase) := ∫ u in (0:ℝ)..h, cut_outer_soft_advected D N a r s u z w
    let P := micTriKernel D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s
    IsSeparatelyCentred (vlasovMeasure (D.F N) s) J ∧
      IsSeparatelyCentred (vlasovMeasure (D.F N) s) P ∧
      Continuous (Function.uncurry J) ∧ Continuous (Function.uncurry P) := by
  intro J P
  let q := bKernel (cut_outer_soft_pair D N a r)
  let F := cut_outer_soft_advected D N a r s
  let μ := vlasovMeasure (D.F N) s
  let ν := (volume : Measure ℝ).restrict (Ioc 0 h)
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs
  let _ : IsFiniteMeasure ν := ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hβ := cut_outer_mix_soft_kernel_param D hm ha hN hA hAR
  have hF : Continuous (fun p : (Phase × Phase) × ℝ => F p.2 p.1.1 p.1.2) :=
    cut_outer_soft_advected_cont D hβ
  have hfub (W : ℝ → ℝ) (hW : Continuous W) (hWb : ∀ u ∈ Ioc (0:ℝ) h, |W u| ≤ 1)
      (z : Phase) : Integrable (fun p : Phase × ℝ => W p.2*F p.2 z p.1) (μ.prod ν) := by
    have hc := hF.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd :
      Continuous (fun p : Phase × ℝ => ((z,p.1),p.2)))
    have hmeas : Measurable (fun p : Phase × ℝ => W p.2*F p.2 z p.1) :=
      ((hW.comp continuous_snd).mul hc).measurable
    have hu : ∀ᵐ p : Phase × ℝ ∂(μ.prod ν), p.2 ∈ Ioc 0 h :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    refine (integrable_const B).mono' hmeas.aestronglyMeasurable (hu.mono fun p hp => ?_)
    rw [norm_mul,Real.norm_eq_abs (W p.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hWb p.2 hp)).trans
      (hcap _ (micClamp_mem D.hT _) _ _)
  have hmQ (t : ℝ) (ht : t ∈ profileTimeInterval D.T) : Measurable (Function.uncurry (q t)) := by
    have hc := hβ.cont.comp (continuous_const.prodMk continuous_id :
      Continuous (fun p : Phase × Phase => (t,p)))
    change Measurable (fun p : Phase × Phase => q t p.1 p.2)
    simpa only [Function.comp_def,Function.uncurry,q,micClamp_of_mem ht] using hc.measurable
  have hsym (t : ℝ) (_ : t ∈ profileTimeInterval D.T) (z w : Phase) : q t z w = q t w z :=
    add_comm (cut_outer_soft_pair D N a r t z w) (cut_outer_soft_pair D N a r t w z)
  have Hpush (t : ℝ) (ht : t ∈ profileTimeInterval D.T) :=
    cut_sub_mix_law_transport D hm hN hs ht
  have hW : Continuous (fun u : ℝ => 1-u/h) := continuous_const.sub (continuous_id.div_const h)
  have hWb (u : ℝ) (hu : u ∈ Ioc (0:ℝ) h) : |1-u/h| ≤ 1 := by
    have h₀ := div_nonneg hu.1.le hh.le
    have h₁ := (div_le_one hh).2 hu.2
    rw [abs_le]
    constructor <;> linarith
  have hJ := cut_sub_hint_center_generic D.hT hh Hpush (hc N hN a r hA hAR) hmQ hsym
    (fun z => by
      change Integrable (fun p : Phase × ℝ => F p.2 z p.1) (μ.prod ν)
      simpa only [one_mul] using hfub (fun _ => 1) continuous_const (by simp) z)
  have hp := cut_mark_primitive_center D.hT hh hs Hpush (hc N hN a r hA hAR) hmQ hsym (hfub _ hW hWb)
  have hjc : Continuous (Function.uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : Phase × Phase) u => F u p.1 p.2) hF 0 h
  have hpc : Continuous (Function.uncurry P) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : Phase × Phase) u => (1-u/h)*F u p.1 p.2) ((hW.comp continuous_snd).mul hF) 0 h
  exact ⟨hJ,hp,hjc,hpc⟩

end RieszChaos.ProofsB
