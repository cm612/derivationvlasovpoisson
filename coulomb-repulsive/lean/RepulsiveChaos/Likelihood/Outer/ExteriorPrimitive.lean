module
public import RepulsiveChaos.Likelihood.Outer.ExteriorScore
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

set_option maxHeartbeats 1000000 in
/-- A jointly continuous primitive family on the physical window, extended by
clamping time. This gives joint, not merely fixed-time, measurability. -/
theorem outer_weighted_prim_joint {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M)
    {τ : ℝ} (hτ : 0 < τ) (hcov : ∀ t ∈ Icc 0 T, Icc t (t+τ) ⊆ paddedWindow T pad)
    (w : ℝ → ℝ) (hw : Continuous w) {W : ℝ} (hW : 0 ≤ W)
    (hWb : ∀ u ∈ Icc 0 τ, ‖w u‖ ≤ W) :
    Continuous (fun q : ℝ × Phase × Phase => ∫ u in Icc 0 τ, w u *
      centredScore f K (tpClamp T q.1+u) (φ (tpClamp T q.1+u) (tpClamp T q.1) q.2.1)
        (φ (tpClamp T q.1+u) (tpClamp T q.1) q.2.2)) := by
  let k := tpClamp T
  let l := tpClamp τ
  have hk := tpClamp_continuous T
  have hl := tpClamp_continuous τ
  have hkw (t : ℝ) : k t ∈ paddedWindow T pad := stop_padded hf (tpClamp_mem hf.T_pos.le t)
  have hsw (t u : ℝ) : k t+l u ∈ paddedWindow T pad := by
    apply hcov (k t) (tpClamp_mem hf.T_pos.le t)
    have hu := tpClamp_mem hτ.le u
    constructor <;> linarith [hu.1,hu.2]
  let X := ℝ × Phase × Phase
  let s : X × ℝ → ℝ := fun q => k q.1.1+l q.2
  have hs : Continuous s := (hk.comp (continuous_fst.comp continuous_fst)).add (hl.comp continuous_snd)
  let a : X × ℝ → Phase := fun q => φ (s q) (k q.1.1) q.1.2.1
  let b : X × ℝ → Phase := fun q => φ (s q) (k q.1.1) q.1.2.2
  have ha : Continuous a := hφ.1.joint_continuous.comp_continuous
    (hs.prodMk ((hk.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_fst))))
    (fun q => ⟨hsw _ _,hkw _,mem_univ _⟩)
  have hb : Continuous b := hφ.1.joint_continuous.comp_continuous
    (hs.prodMk ((hk.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst))))
    (fun q => ⟨hsw _ _,hkw _,mem_univ _⟩)
  let F : X → ℝ → ℝ := fun q u => w (l u) * centredScore f K (s (q,u)) (a (q,u)) (b (q,u))
  have hF : Continuous (Function.uncurry F) := by
    have hcc := (tp_centredScore_jointCont hf hKc hKodd hKb hM).comp_continuous
      (hs.prodMk (ha.prodMk hb)) (fun q => ⟨hsw _ _,mem_univ _,mem_univ _⟩)
    exact (hw.comp (hl.comp continuous_snd)).mul hcc
  let ν := volume.restrict (Icc (0:ℝ) τ)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Icc]⟩
  have hIt : Continuous (fun q : X => ∫ u, F q u ∂ν) := by
    apply continuous_of_dominated (bound:=fun _ => W*(8*C*M))
    · intro q
      exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro q
      apply ae_of_all
      intro u
      unfold F
      rw [norm_mul]
      exact mul_le_mul (hWb _ (tpClamp_mem hτ.le u))
        (outer_score_cap hf hKc hKodd hM hKb (hsw _ _) _ _) (norm_nonneg _) hW
    · exact integrable_const _
    · exact ae_of_all _ fun u => hF.comp (continuous_id.prodMk continuous_const)
  convert hIt using 1
  funext q
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  simp [F,s,a,b,k,l,tpClamp_of_mem hu]

/-- Both transported primitives, with clamped time, are jointly continuous. -/
theorem outer_primitive_joint {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) {K : Pos → Pos}
    (hKc : Continuous K) (hKodd : ∀ x, K (-x) = -K x)
    {M : ℝ} (hM : 0 ≤ M) (hKb : ∀ x, ‖K x‖ ≤ M)
    {τ : ℝ} (hτ : 0 < τ) (hcov : ∀ t ∈ Icc 0 T, Icc t (t+τ) ⊆ paddedWindow T pad)
    (N : ℕ) :
    Continuous (fun q : ℝ × Phase × Phase => primitiveP f φ K N τ (tpClamp T q.1) q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × Phase × Phase => primitiveB f φ K N τ (tpClamp T q.1) q.2.1 q.2.2) := by
  have h1 := outer_weighted_prim_joint hf hφ hKc hKodd hM hKb hτ hcov
    (fun u => 1-u/τ) (continuous_const.sub (continuous_id.div_const _))
    (show 0 ≤ (1:ℝ) by norm_num) (fun u hu => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hτ).mpr (by simpa using hu.2)))]
      linarith [div_nonneg hu.1 hτ.le])
  have h2 := outer_weighted_prim_joint hf hφ hKc hKodd hM hKb hτ hcov
    (fun _ => τ⁻¹) continuous_const (inv_nonneg.mpr hτ.le) (fun u hu => by
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hτ.le)])
  exact ⟨continuous_const.mul h1,continuous_const.mul h2⟩

/-- Parameter-dependent partial velocity gradients of a continuous two-mark
kernel are Borel, including at nondifferentiability points. -/
theorem outer_partial_gradient_meas (U : ℝ → Phase → Phase → ℝ)
    (hU : Continuous (fun q : ℝ × Phase × Phase => U q.1 q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × Phase × Phase =>
      gradient (fun v : Pos => U q.1 (q.2.1.1,v) q.2.2) q.2.1.2) := by
  let F : (ℝ × Pos × Phase) → Pos → ℝ := fun q v => U q.1 (q.2.1,v) q.2.2
  let g : (ℝ × Pos × Phase) × Pos → ℝ × Phase × Phase :=
    fun q => (q.1.1,(q.1.2.1,q.2),q.1.2.2)
  have hg : Continuous g := by fun_prop
  have hF : Continuous (Function.uncurry F) := hU.comp hg
  have hm := measurable_fderiv_with_param ℝ hF
  let r : ℝ × Phase × Phase → (ℝ × Pos × Phase) × Pos :=
    fun q => ((q.1,q.2.1.1,q.2.2),q.2.1.2)
  have hr : Measurable r := by fun_prop
  have hm' := hm.comp hr
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp hm'

theorem outer_middleGrad_joint {T δ σ : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {N : ℕ}
    (hP : Continuous (fun q : ℝ × Phase × Phase => primitiveP f φ
      (middleForce χ δ σ N) N (avgTau δ N) (tpClamp T q.1) q.2.1 q.2.2)) :
    Measurable (fun q : ℝ × Phase × Phase => middleGrad χ δ σ N f φ (tpClamp T q.1) q.2.1 q.2.2) := by
  exact outer_partial_gradient_meas (fun t => primitiveP f φ
    (middleForce χ δ σ N) N (avgTau δ N) (tpClamp T t)) hP

/-- A jointly continuous two-mark kernel induces a jointly continuous sum. -/
theorem outer_pairSum_joint {N : ℕ} (U : ℝ → Phase → Phase → ℝ)
    (hU : Continuous (fun q : ℝ × Phase × Phase => U q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × Config N => pairSum Finset.univ (U q.1) q.2) := by
  unfold pairSum
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    hU.comp (show Continuous (fun q : ℝ × Config N => (q.1,q.2 i,q.2 j)) by fun_prop)

end RepulsiveChaos
