module

public import RieszChaos.ProofsB.Mid.MidShiftProduct
public import RieszChaos.Proofs.RegKernelFlow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Uniform phase Lipschitz bound of the independent characteristics
from every launch time, not only time zero. -/
theorem mid_flow_lip {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ,0≤M ∧ ∀ s∈profileTimeInterval T,∀ t∈Icc s (T+1),∀ z z' : Phase,
      ‖Φ t s z-Φ t s z'‖≤M*‖z-z'‖ := by
  obtain ⟨L,hL0,hL⟩ := hbase.field_boundedLipschitz.lipschitz
  have hC0 : 0≤max 1 (2*L) := le_max_of_le_left zero_le_one
  have hCo : ∀ t∈profileTimeInterval T,∀ z z' : Phase,
      ‖vlasovField α f t z-vlasovField α f t z'‖≤max 1 (2*L)*‖z-z'‖ :=
    fun t ht z z'=>rk_vlasovField_lipschitz hL0 (fun a b=>hL t ht a b) z z'
  have hK : ((max 1 (2*L)).toNNReal:ℝ)=max 1 (2*L) := Real.coe_toNNReal _ hC0
  have hvLip : ∀ t∈profileTimeInterval T,LipschitzOnWith (max 1 (2*L)).toNNReal (vlasovField α f t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y=>?_)).lipschitzOnWith
    rw [hK,dist_eq_norm,dist_eq_norm]; exact hCo t ht x y
  refine ⟨Real.exp (max 1 (2*L)*(T+1)),Real.exp_nonneg _,?_⟩
  intro s hs t ht z z'
  have hsub : Icc s (T+1)⊆profileTimeInterval T := fun v hv=>⟨hs.1.trans hv.1,hv.2⟩
  have hcont (w : Phase) : ContinuousOn (fun r=>Φ r s w) (Icc s (T+1)) :=
    fun r hr=>(hframe.characteristics.deriv r (hsub hr) s hs w).continuousWithinAt.mono hsub
  have hder : ∀ w : Phase,∀ r∈Ico s (T+1),HasDerivWithinAt (fun r=>Φ r s w) (vlasovField α f r (Φ r s w)) (Ici r) r := by
    intro w r hr
    have hr' : r∈profileTimeInterval T := ⟨hs.1.trans hr.1,hr.2.le⟩
    have hd := hframe.characteristics.deriv r hr' s hs w
    have hnhds : profileTimeInterval T∈𝓝[Ici r] r := by
      apply mem_of_superset (Icc_mem_nhdsGE hr.2)
      exact Icc_subset_Icc_left hr'.1
    exact hd.mono_of_mem_nhdsWithin hnhds
  have ha : dist (Φ s s z) (Φ s s z')≤dist z z' := by
    rw [hframe.characteristics.identity s hs z,hframe.characteristics.identity s hs z']
  have hg := dist_le_of_trajectories_ODE_of_mem (s:=fun _=>univ)
    (v:=fun r=>vlasovField α f r) (K:=(max 1 (2*L)).toNNReal) (a:=s) (b:=T+1)
    (f:=fun r=>Φ r s z) (g:=fun r=>Φ r s z') (δ:=dist z z')
    (fun r hr=>hvLip r ⟨hs.1.trans hr.1,hr.2.le⟩) (hcont z) (hder z) (fun _ _=>mem_univ _)
    (hcont z') (hder z') (fun _ _=>mem_univ _) ha
  have hgt := hg t ht
  have hexp : Real.exp ((max 1 (2*L)).toNNReal*(t-s))≤Real.exp (max 1 (2*L)*(T+1)) := by
    apply Real.exp_le_exp.mpr
    rw [hK]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2,hs.1]) hC0
  rw [←dist_eq_norm,←dist_eq_norm]
  exact hgt.trans ((mul_le_mul_of_nonneg_left hexp dist_nonneg).trans_eq (mul_comm _ _))

/-- Velocity variations have O(u²) error in velocity and O(u³)
error in position relative to free transport. Constants depend on the
reference profile only; absolute velocities are unbounded. -/
theorem mid_single_velocity_variation {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ t∈Icc s (T+1),∀ x v w : Pos,
      ‖(Φ t s (x,v+w)).1-(Φ t s (x,v)).1-(t-s)•w‖≤C*(t-s)^3*‖w‖ ∧
      ‖(Φ t s (x,v+w)).2-(Φ t s (x,v)).2-w‖≤C*(t-s)^2*‖w‖ := by
  obtain ⟨M,hM,hLip⟩ := mid_flow_lip hbase hframe
  obtain ⟨K,hK,hfield⟩ := hbase.field_boundedLipschitz.lipschitz
  let C := K*M
  have hC : 0≤C := mul_nonneg hK hM
  refine ⟨C,hC,?_⟩
  intro s hs t ht x v w
  let X (u : ℝ) := (Φ u s (x,v+w)).1-(Φ u s (x,v)).1
  let V (u : ℝ) := (Φ u s (x,v+w)).2-(Φ u s (x,v)).2
  have hsub : Icc s t⊆profileTimeInterval T := Icc_subset_Icc hs.1 ht.2
  have hz : ‖((x,v+w):Phase)-(x,v)‖=‖w‖ := by
    simp [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_eq_right (norm_nonneg _)]
  have hXder (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt X (V u) (Icc s t) u := by
    have hd (q : Phase) := (hframe.characteristics.deriv u (hsub hu) s hs q).mono hsub
    have hp (q : Phase) := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (hd q)
    exact (hp (x,v+w)).sub (hp (x,v))
  have hVbound (u : ℝ) (hu : u∈Icc s t) : ‖V u‖≤M*‖w‖ :=
    (norm_snd_le _).trans ((hLip s hs u ⟨hu.1,hu.2.trans ht.2⟩ (x,v+w) (x,v)).trans_eq (by rw [hz]))
  have hXs : X s=0 := by simp [X,hframe.characteristics.identity s hs]
  have hVs : V s=w := by simp [V,hframe.characteristics.identity s hs]
  have hXbound (u : ℝ) (hu : u∈Icc s t) : ‖X u‖≤M*‖w‖*(u-s) := by
    have H := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hXder hVbound (left_mem_Icc.mpr ht.1) hu
    rw [hXs,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)] at H
    exact H
  let E (u : ℝ) := rieszField α f u (Φ u s (x,v+w)).1-rieszField α f u (Φ u s (x,v)).1
  have hVder (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt V (E u) (Icc s t) u := by
    have hd (q : Phase) := (hframe.characteristics.deriv u (hsub hu) s hs q).mono hsub
    have hp (q : Phase) := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt u (hd q)
    exact (hp (x,v+w)).sub (hp (x,v))
  have hE (u : ℝ) (hu : u∈Icc s t) : ‖E u‖≤K*‖X u‖ := by
    have H := hfield u (hsub hu) ((Φ u s (x,v+w)).1,0) ((Φ u s (x,v)).1,0)
    simpa [E,X,position,phaseDist,phaseNorm,phaseNormSq,Prod.fst_sub,Prod.snd_sub,Real.sqrt_sq_eq_abs,abs_norm] using H
  have hVerr (u : ℝ) (hu : u∈Icc s t) : ‖V u-w‖≤C*(u-s)^2*‖w‖ := by
    have hsub' : Icc s u⊆Icc s t := Icc_subset_Icc_right hu.2
    have hder (r : ℝ) (hr : r∈Icc s u) := (hVder r (hsub' hr)).mono hsub'
    have hbound (r : ℝ) (hr : r∈Icc s u) : ‖E r‖≤C*(u-s)*‖w‖ := by
      refine (hE r (hsub' hr)).trans ((mul_le_mul_of_nonneg_left (hXbound r (hsub' hr)) hK).trans ?_)
      unfold C
      nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 s) (show 0≤K*M*‖w‖ by positivity)]
    have H := (convex_Icc s u).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    rw [hVs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu.1)] at H
    exact H.trans_eq (by ring)
  let R (u : ℝ) := X u-(u-s)•w
  have hRder (u : ℝ) (hu : u∈Icc s t) : HasDerivWithinAt R (V u-w) (Icc s t) u :=
    (hXder u hu).sub (by simpa only [one_smul,id_eq] using (((hasDerivAt_id u).sub_const s).smul_const w).hasDerivWithinAt)
  have hRbound (u : ℝ) (hu : u∈Icc s t) : ‖V u-w‖≤C*(t-s)^2*‖w‖ :=
    (hVerr u hu).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hu.1) (sub_le_sub_right hu.2 s) 2) hC) (norm_nonneg _))
  have hRs : R s=0 := by simp [R,hXs]
  have H := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hRder hRbound (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [hRs,sub_zero,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at H
  exact ⟨H.trans_eq (by ring),hVerr t (right_mem_Icc.mpr ht.1)⟩

/-- Common translations cancel the free part of the relative path.
These are precisely the u³ and u² estimates needed in N3. -/
theorem mid_common_velocity_variation {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ t∈Icc s (T+1),∀ x y v w a : Pos,
      ‖((Φ t s (x,v+a)).1-(Φ t s (y,w+a)).1)-((Φ t s (x,v)).1-(Φ t s (y,w)).1)‖≤C*(t-s)^3*‖a‖ ∧
      ‖((Φ t s (x,v+a)).2-(Φ t s (y,w+a)).2)-((Φ t s (x,v)).2-(Φ t s (y,w)).2)‖≤C*(t-s)^2*‖a‖ := by
  obtain ⟨C,hC,H⟩ := mid_single_velocity_variation hbase hframe
  refine ⟨2*C,by positivity,?_⟩
  intro s hs t ht x y v w a
  obtain ⟨H₁,H₂⟩ := H s hs t ht x v a
  obtain ⟨H₃,H₄⟩ := H s hs t ht y w a
  constructor
  · rw [show ((Φ t s (x,v+a)).1-(Φ t s (y,w+a)).1)-((Φ t s (x,v)).1-(Φ t s (y,w)).1)=
      ((Φ t s (x,v+a)).1-(Φ t s (x,v)).1-(t-s)•a)-((Φ t s (y,w+a)).1-(Φ t s (y,w)).1-(t-s)•a) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add H₁ H₃).trans_eq (by ring))
  · rw [show ((Φ t s (x,v+a)).2-(Φ t s (y,w+a)).2)-((Φ t s (x,v)).2-(Φ t s (y,w)).2)=
      ((Φ t s (x,v+a)).2-(Φ t s (x,v)).2-a)-((Φ t s (y,w+a)).2-(Φ t s (y,w)).2-a) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add H₂ H₄).trans_eq (by ring))

end RieszChaos.ProofsB
