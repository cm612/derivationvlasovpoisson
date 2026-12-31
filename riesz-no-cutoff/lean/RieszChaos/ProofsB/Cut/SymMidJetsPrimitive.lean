module

public import RieszChaos.ProofsB.Cut.SymMidJetsFlow
public import RieszChaos.ProofsB.Cut.SymRegCenter
public import RieszChaos.ProofsB.Cut.MixJetVelocityIntegral
public import RieszChaos.ProofsB.M3.MarkHyp

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory
open scoped Topology ContDiff

private theorem cut_sym_triangle_meas {G : ℝ × Phase × Phase → ℝ}
    (hG : Measurable G) {h : ℝ} (hh : 0 ≤ h) :
    Measurable (fun q : Phase × Phase =>
      ∫ u in (0:ℝ)..h, (1-u/h)*G (u,q)) := by
  have hm : Measurable (fun q : (Phase × Phase) × ℝ => (1-q.2/h)*G (q.2,q.1)) :=
    (measurable_const.sub (measurable_snd.div_const h)).mul
      (hG.comp (measurable_snd.prodMk measurable_fst))
  simp_rw [intervalIntegral.integral_of_le hh]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 410000 in
theorem cut_sym_advected_meas (D : CutTrial) (R : ℕ→ℝ) (h : cut_sym_data D R)
    (N : ℕ) {r : ℝ} (hr : 0<r) (s : ℝ) :
    Measurable (fun q : ℝ×Phase×Phase => cut_sym_Q D R N r (micClamp D.T (s+q.1))
      (D.flow.Φ (micClamp D.T (s+q.1)) s q.2.1) (D.flow.Φ (micClamp D.T (s+q.1)) s q.2.2)) := by
  let t (u : ℝ) := micClamp D.T (s+u)
  have ht : Measurable t := (micClamp_continuous D.T).measurable.comp (measurable_const.add measurable_id)
  have hm (v : (ℝ×Phase×Phase)→Phase) (hv : Measurable v) :
      Measurable (fun q : ℝ×Phase×Phase=>D.flow.Φ (t q.1) s (v q)) :=
    D.flow.measurable.comp (((ht.comp measurable_fst).prodMk measurable_const).prodMk hv)
  have hQ := (cut_sym_Q_param D R h N hr).cont.measurable
  have hmap : Measurable (fun q : ℝ×Phase×Phase=>(t q.1,
      D.flow.Φ (t q.1) s q.2.1,D.flow.Φ (t q.1) s q.2.2)) :=
    (ht.comp measurable_fst).prodMk ((hm _ measurable_snd.fst).prodMk (hm _ measurable_snd.snd))
  have HH := hQ.comp hmap
  change Measurable (fun q : ℝ×Phase×Phase=>cut_sym_Q D R N r (micClamp D.T (t q.1))
    (D.flow.Φ (t q.1) s q.2.1) (D.flow.Φ (t q.1) s q.2.2)) at HH
  have he (u : ℝ) : micClamp D.T (t u)=t u := micClamp_of_mem (micClamp_mem D.hT _)
  simpa only [he,t] using HH

theorem cut_sym_major_integrable (D : CutTrial) {C r h : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 ≤ h) (s : ℝ)
    (x y : Phase) (k : ℕ) :
    IntervalIntegrable (mthree_major 2 C r D.flow.Φ s x y k) volume 0 h := by
  classical
  let X := fun u => (D.flow.Φ (s+u) s x).1
  let Y := fun u => (D.flow.Φ (s+u) s y).1
  have hX : Measurable X := (D.flow.measurable.comp
    (((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const)).fst
  have hY : Measurable Y := (D.flow.measurable.comp
    (((measurable_const.add measurable_id).prodMk measurable_const).prodMk measurable_const)).fst
  have hI : Measurable (fun u => if ‖X u-Y u‖ ≤ 2*r then (1:ℝ) else 0) :=
    Measurable.piecewise (measurableSet_le (hX.sub hY).norm measurable_const)
      measurable_const measurable_const
  have hM : Measurable (mthree_major 2 C r D.flow.Φ s x y k) := by
    unfold mthree_major
    exact (measurable_const.mul (((measurable_const.add measurable_id).div_const r).pow_const k)).mul
      ((measurable_const.mul hI).add measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh]
  have hA : IntegrableOn (fun _ : ℝ => mthree_cap 2 C r h k) (Ioc 0 h) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hA.mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [Real.norm_of_nonneg (mthree_major_nonneg hC hr hu.1.le _ _ _ _ _ _)]
  exact mthree_major_le hC hr (Ioc_subset_Icc_self hu) _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 740000 in
/-- Conditional on the transported shell jet estimate, take all three derivatives
of the triangular primitive and of the drift average in the pair of velocities. -/
theorem cut_sym_velocity_integrals_of_meas (D : CutTrial) (Q : ℝ→Phase→Phase→ℝ)
    {C r h s : ℝ} (hC : 0 ≤ C)
    (hm0 : Measurable (fun q : ℝ×Phase×Phase=>Q (micClamp D.T (s+q.1))
      (D.flow.Φ (micClamp D.T (s+q.1)) s q.2.1) (D.flow.Φ (micClamp D.T (s+q.1)) s q.2.2)))
    (hvel : ∀ (u : ℝ),u∈Icc (0:ℝ) 1→∀ x y : Pos,
      let F (v : Pos×Pos) := Q (s+u)
        (D.flow.Φ (s+u) s (x,v.1)) (D.flow.Φ (s+u) s (y,v.2))
      ContDiff ℝ 3 F ∧ ∀ k ≤ 3,∀ v,‖iteratedFDeriv ℝ k F v‖≤
        mthree_major 2 C r D.flow.Φ s (x,v.1) (y,v.2) k u)
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1) (hs : s ∈ Icc 0 D.T) (x y : Pos) :
    let p := fun q : Pos × Pos => micTriKernel D.T h Q D.flow.Φ s (x,q.1) (y,q.2)
    let d := fun q : Pos × Pos =>
      micTriDrift D.T h (Q) D.flow.Φ s (x,q.1) (y,q.2)
    let B := fun k u (q : Pos × Pos) => mthree_major 2 C r D.flow.Φ s (x,q.1) (y,q.2) k u
    (ContDiff ℝ 3 p ∧ ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k p q‖ ≤ ∫ u in 0..h, B k u q) ∧
    (ContDiff ℝ 3 d ∧ ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k d q‖ ≤
      h⁻¹ * (∫ u in 0..h, B k u q) + B k 0 q) := by
  intro p d B
  let F (u : ℝ) (q : Pos×Pos) := Q (micClamp D.T (s+u))
    (D.flow.Φ (micClamp D.T (s+u)) s (x,q.1)) (D.flow.Φ (micClamp D.T (s+u)) s (y,q.2))
  have hh := hr.trans_le hrh
  have hs' : s∈profileTimeInterval D.T := profileTimeInterval_subset hs
  have hMap : Measurable (fun q : ℝ×Pos×Pos=>(q.1,(x,q.2.1),(y,q.2.2))) :=
    measurable_fst.prodMk ((measurable_const.prodMk measurable_snd.fst).prodMk (measurable_const.prodMk measurable_snd.snd))
  have hm := hm0.comp hMap
  change Measurable (Function.uncurry F) at hm
  have hF : ∀ u ∈ Icc 0 h, ContDiff ℝ (3 : ℕ) (F u) := fun u hu =>
    by
      have ht : s+u∈profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,by linarith [hs.2,hu.2]⟩
      simpa only [F,micClamp_of_mem ht] using ((hvel u ⟨hu.1,hu.2.trans hh1⟩ x y).1.of_le (by norm_num : ((3:ℕ):ℕ∞ω) ≤ 3))
  have hFm := mthree_interval_integral_measurable_jets (F := F) (n := 3) hh.le hm hF
  have hB : ∀ u ∈ Icc 0 h, ∀ q, ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (F u) q‖ ≤ B k u q :=
    fun u hu q k hk => by
      have ht : s+u∈profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,by linarith [hs.2,hu.2]⟩
      simpa only [F,micClamp_of_mem ht] using (hvel u ⟨hu.1,hu.2.trans hh1⟩ x y).2 k hk q
  have hBA : ∀ u ∈ Icc 0 h, ∀ q, ∀ k ≤ 3, B k u q ≤ mthree_cap 2 C r h k :=
    fun u hu q k _ => mthree_major_le hC hr hu 2 D.flow.Φ s (x,q.1) (y,q.2) k
  have hBi : ∀ q, ∀ k ≤ 3, IntervalIntegrable (fun u => B k u q) volume 0 h :=
    fun q k _ => cut_sym_major_integrable D hC hr hh.le s (x,q.1) (y,q.2) k
  have hzero (q : Pos × Pos) :
      F 0 q = Q s (x,q.1) (y,q.2) := by
    unfold F
    simp only [add_zero,micClamp_of_mem hs',D.flow.characteristic.identity s hs']
  have hp := mthree_triangular_integral_jets (n := 3) (F := F) (B := B)
    (A := mthree_cap 2 C r h) hF hFm hB hBA hBi hh
  have hd := mthree_drift_integral_jets (n := 3) (F := F) (B := B)
    (A := mthree_cap 2 C r h) hF hFm hB hBA hBi hh.le
  have heqp : p = fun q => ∫ u in (0:ℝ)..h, (1 - u / h) • F u q := by
    funext q
    simp only [p,micTriKernel,F,smul_eq_mul]
  have heqd : d = fun q => h⁻¹ • (∫ u in (0:ℝ)..h, F u q) - F 0 q := by
    funext q
    rw [hzero]
    rfl
  rw [heqp, heqd]
  exact ⟨hp,hd⟩


set_option maxHeartbeats 690000 in
theorem cut_sym_primitive_jets (D : CutTrial) (R : ℕ→ℝ) (H : cut_sym_data D R)
    {η : ℝ} (hη : 0<η) :
    ∃ C ≥ 0,∀ᶠ N : ℕ in atTop,∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ 1 → s ∈ Icc 0 D.T →
      mthree_primitive_jets (cut_sym_p D R N r h s)
        (mthree_moment_envelope 2 (C*(N:ℝ)^η) r h D.flow.Φ s) (2*(h/r)) := by
  obtain ⟨C,hC,HC⟩ := cut_sym_shell_flow_jets D R H hη
  refine ⟨C,hC,HC.mono ?_⟩
  intro N hN r h s hr hrh hh1 hs
  let B := C*(N:ℝ)^η
  have hB : 0≤B := by unfold B; positivity
  have hh := hr.trans_le hrh
  have hvel (u : ℝ) (hu : u∈Icc (0:ℝ) 1) (x y : Pos) :=
    hN r hr s hs u hu x y
  have hj (x y : Pos) := cut_sym_velocity_integrals_of_meas D (cut_sym_Q D R N r) hB
    (cut_sym_advected_meas D R H N hr s) (fun u hu x y=>hvel u hu x y) hr hrh hh1 hs x y
  have hcap (i j : Phase) (k : ℕ) :
      (∫ u in (0:ℝ)..h,mthree_major 2 B r D.flow.Φ s i j k u)≤h*mthree_cap 2 B r h k := by
    have hi := cut_sym_major_integrable D hB hr hh.le s i j k
    have hm := intervalIntegral.integral_mono_on hh.le hi intervalIntegrable_const
      (fun u hu=>mthree_major_le hB hr hu 2 D.flow.Φ s i j k)
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hm
  refine ⟨?_,?_,?_⟩
  · have hm := cut_sym_triangle_meas (cut_sym_advected_meas D R H N hr s) hh.le
    simpa only [Function.uncurry_def,cut_sym_p,micTriKernel] using hm
  · let L := fun k=>h*mthree_cap 2 B r h k
    refine ⟨max 0 (max (L 0) (L 1)),le_max_left _ _,fun i j=>⟨?_,?_⟩⟩
    · have h0 := (hj i.1 j.1).1.2 (i.2,j.2) 0 (by decide)
      rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
      exact h0.trans ((hcap i j 0).trans (le_max_of_le_right (le_max_left _ _)))
    · have h1 := hcap i j 1
      rw [mthree_major_one hr i j] at h1
      exact h1.trans (le_max_of_le_right (le_max_right _ _))
  · intro x y
    refine ⟨(hj x y).1.1,?_⟩
    intro v w k hk
    refine ((hj x y).1.2 (v,w) (k+1) (by omega)).trans ?_
    let i : Phase := (x,v)
    let j : Phase := (y,w)
    have hi (k : ℕ) := cut_sym_major_integrable D hB hr hh.le s i j k
    have h1 := hi 1
    rw [mthree_major_one hr i j] at h1
    unfold mthree_moment_envelope
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hh.le (hi _) (h1.const_mul _)
    intro u hu
    rw [mthree_major_succ hr]
    apply mul_le_mul_of_nonneg_right _ (varSup_grad_nonneg hB hr D.flow.Φ s i j hu.1)
    apply pow_le_pow_left₀ (div_nonneg (add_nonneg hr.le hu.1) hr.le)
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hu.2]) hr.le

end RieszChaos.ProofsB
