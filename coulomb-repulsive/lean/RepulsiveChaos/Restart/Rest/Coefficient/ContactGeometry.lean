module
public import RepulsiveChaos.Restart.Rest.Coefficient.ExteriorCap
public import RepulsiveChaos.Step.Rest.ReferenceContactCover
public import RepulsiveChaos.Step.Rest.PricePairProbability

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

def contactPair (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (z z' : Phase) : Prop :=
  ∃ u∈Icc a b, ‖(φ u b z).1-(φ u b z').1‖<d

theorem contactPair_symm (φ : ℝ → ℝ → Phase → Phase) (a b d : ℝ) (z z' : Phase) :
    contactPair φ a b d z z' ↔ contactPair φ a b d z' z := by
  unfold contactPair
  simp_rw [norm_sub_rev ((φ _ b z').1) ((φ _ b z).1)]

theorem contactPair_open {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b d : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) :
    IsOpen {p : Phase × Phase | contactPair φ a b d p.1 p.2} := by
  have he : {p : Phase × Phase | contactPair φ a b d p.1 p.2} =
      ⋃ u∈Icc a b,{p : Phase × Phase | ‖(φ u b p.1).1-(φ u b p.2).1‖<d} := by
    ext p; simp [contactPair]
  rw [he]
  apply isOpen_iUnion
  intro u
  apply isOpen_iUnion
  intro hu
  have hc : Continuous (φ u b) := continuousOn_univ.mp (hφ.1.joint_continuous.comp
    ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
    (fun z _ => ⟨stop_padded hf ⟨ha.1.trans hu.1,hu.2.trans hb.2⟩,
      stop_padded hf ⟨ha.1.trans hb.1,hb.2⟩,mem_univ z⟩))
  exact isOpen_lt ((continuous_fst.comp (hc.comp continuous_fst)).sub
    (continuous_fst.comp (hc.comp continuous_snd))).norm continuous_const

/-- Uniform ballistic approximation at a right-endpoint mark. Absolute
velocities are not bounded: the discrepancy is controlled by acceleration alone. -/
theorem reference_ballistic_error {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b D : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hD : b-a≤D)
    (z : Phase) (u : ℝ) (hu : u∈Icc a b) :
    ‖(φ u b z).1-(z.1+(u-b) • z.2)‖≤Cd*D^2 := by
  have hD0 : 0≤D := (sub_nonneg.mpr hb.1).trans hD
  have hb' : b∈Icc a b := ⟨hb.1,le_rfl⟩
  have hw (v : ℝ) (hv : v∈Icc a b) : v∈paddedWindow T pad :=
    stop_padded hf ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩
  have hVder (v : ℝ) (hv : v∈Icc a b) : HasDerivAt (fun s => (φ s b z).2) (E f v (φ v b z).1) v :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hφ.1.deriv b (hw b hb') v (hw v hv) z)
  have hV (v : ℝ) (hv : v∈Icc a b) : ‖(φ v b z).2-z.2‖≤Cd*D := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f:=fun s => (φ s b z).2) (C:=Cd)
      (fun s hs => (hVder s hs).differentiableAt)
      (fun s hs => by rw [(hVder s hs).deriv];exact E_norm_le hf (hw s hs) _)
      (convex_Icc a b) hb' hv
    rw [hφ.1.self b (hw b hb') z,Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left ((abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2,hb.1]⟩).trans hD) hf.C_pos.le)
  let X := fun s : ℝ => (φ s b z).1-(z.1+(s-b) • z.2)
  have hXder (s : ℝ) (hs : s∈Icc a b) :
      HasDerivAt X ((φ s b z).2-z.2) s := by
    unfold X
    have hlin : HasDerivAt (fun v : ℝ => z.1+(v-b) • z.2) z.2 s := by
      simpa using (((hasDerivAt_id s).sub_const b).smul_const z.2).const_add z.1
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt s
      (hφ.1.deriv b (hw b hb') s (hw s hs) z)).sub hlin
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f:=X) (C:=Cd*D)
    (fun s hs => (hXder s hs).differentiableAt)
    (fun s hs => by rw [(hXder s hs).deriv];exact hV s hs) (convex_Icc a b) hb' hu
  have hX0 : X b=0 := by unfold X;rw [hφ.1.self b (hw b hb') z];simp
  rw [hX0,sub_zero,Real.norm_eq_abs] at h
  exact h.trans ((mul_le_mul_of_nonneg_left ((abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2,hb.1]⟩).trans hD)
    (mul_nonneg hf.C_pos.le hD0)).trans_eq (by ring))

/-- Conditional spatial fibre of a reference encounter at fixed source
velocity. A tube of length D times relative speed is covered by balls of
radius proportional to D. Its volume grows only linearly with the speeds. -/
theorem contact_spatial_fibre {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase} (hφ : TransportsReference T pad f φ)
    (a b D c₀ : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hD : b-a≤D)
    (hD0 : 0<D) (hD1 : D≤1) (hc₀ : 0<c₀)
    (z : Phase) (v : Pos) :
    volume {x : Pos | contactPair φ a b (c₀*D) z (x,v)} ≤
      ENNReal.ofReal (((c₀+2*Cd+1)*D)^3*ballVol*((1+‖z.2‖)*(1+‖v‖))) := by
  let X := fun u : ℝ => z.1+(u-b) • (z.2-v)
  let L := (b-a)*‖z.2-v‖
  let r := (c₀+2*Cd+1)*D
  have hr : 0<r := by unfold r;have := hf.C_pos;positivity
  have hL : 0≤L := mul_nonneg (sub_nonneg.mpr hb.1) (norm_nonneg _)
  obtain ⟨centers,hcover,hcount⟩ := StepRest.curve_ball_cover a b D L hD0 hL X
    (fun u => (u-a)*‖z.2-v‖)
    (fun u hu => ⟨mul_nonneg (sub_nonneg.mpr hu.1) (norm_nonneg _), mul_le_mul_of_nonneg_right (by linarith [hu.2]) (norm_nonneg _)⟩)
    (by
      intro u hu t ht
      have he : X u-X t=(u-t) • (z.2-v) := by
        unfold X
        rw [show z.1+(u-b) • (z.2-v)-(z.1+(t-b) • (z.2-v)) = (u-b) • (z.2-v)-(t-b) • (z.2-v) by abel,← sub_smul]
        congr 1;ring
      rw [he,norm_smul,Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
      rw [show u-a-(t-a)=u-t by ring])
  let A := {x : Pos | contactPair φ a b (c₀*D) z (x,v)}
  have hsub : A⊆⋃ c∈centers,Metric.ball c r := by
    intro x hx
    obtain ⟨u,hu,hcontact⟩ := hx
    obtain ⟨c,hc,huc⟩ := hcover u hu
    have h1 := reference_ballistic_error hf hφ a b D ha hb hD z u hu
    have h2 := reference_ballistic_error hf hφ a b D ha hb hD (x,v) u hu
    have hxX : x-X u =
      -((φ u b z).1-(φ u b (x,v)).1) +
        ((φ u b z).1-(z.1+(u-b) • z.2)) -
        ((φ u b (x,v)).1-(x+(u-b) • v)) := by unfold X;rw [smul_sub];abel
    have hdist : ‖x-X u‖<c₀*D+2*Cd*D^2 := by
      rw [hxX]
      have h : ‖-((φ u b z).1-(φ u b (x,v)).1)+
          ((φ u b z).1-(z.1+(u-b) • z.2))-((φ u b (x,v)).1-(x+(u-b) • v))‖ ≤
          ‖-((φ u b z).1-(φ u b (x,v)).1)‖+‖(φ u b z).1-(z.1+(u-b) • z.2)‖+
          ‖(φ u b (x,v)).1-(x+(u-b) • v)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      rw [norm_neg] at h
      linarith
    have hD2 : D^2≤D := by nlinarith [mul_le_of_le_one_right hD0.le hD1]
    refine Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨hc,?_⟩⟩
    rw [Metric.mem_ball,dist_eq_norm,show x-c=(x-X u)+(X u-c) by abel]
    refine (norm_add_le _ _).trans_lt ?_
    unfold r
    nlinarith [hdist,huc,mul_le_mul_of_nonneg_left hD2 (show 0≤2*Cd by linarith [hf.C_pos])]
  have hvol (c : Pos) : volume (Metric.ball c r)=ENNReal.ofReal (r^3*ballVol) := by
    rw [← ball_real_volume c hr.le,measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hcard : (centers.card:ℝ)≤(1+‖z.2‖)*(1+‖v‖) := by
    have h1 : L/D≤‖z.2-v‖ := (div_le_iff₀ hD0).2 (by unfold L; nlinarith [mul_le_mul_of_nonneg_right hD (norm_nonneg (z.2-v))])
    have h2 := norm_sub_le z.2 v
    nlinarith only [hcount,h1,h2,mul_nonneg (norm_nonneg z.2) (norm_nonneg v)]
  calc
    volume A ≤ volume (⋃ c∈centers,Metric.ball c r) := measure_mono hsub
    _ ≤ ∑ c∈centers,volume (Metric.ball c r) := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((centers.card:ℝ)*(r^3*ballVol)) := by
      simp only [hvol,Finset.sum_const,nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity : 0≤r^3)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hcard (mul_nonneg (pow_nonneg hr.le _) ballVol_nonneg)).trans_eq (by unfold r;ring))

end RepulsiveChaos.RestartRest
