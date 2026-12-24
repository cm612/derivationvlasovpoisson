module
public import ChaosF.Section6.Proofs.CoarseOccupation
public import ChaosF.Section6.Proofs.CoarseJcap

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def coarseJ (F : Pred) (N : ℕ) (s A : ℝ) (z z' : Phase) : ℝ :=
  charge N*scRho N/scRf N^3 *
    ∫ t in F.hor N, if ‖(F.E.φ t s z).1-(F.E.φ t s z').1‖ ≤ A*scRf N then
      min 1 ‖(F.E.φ F.α s z).2-(F.E.φ F.α s z').2‖ else 0

noncomputable def coarseB (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  charge N*scTau N * ∫ t in Icc F.α F.θ, ((scRf N+‖(F.E.φ t s z).1-(F.E.φ t s z').1‖)^3)⁻¹

noncomputable def coarseC (F : Pred) (N : ℕ) (s : ℝ) (z z' : Phase) : ℝ :=
  charge N*scTau N * ∫ t in Icc F.α F.θ,
    Pred.Xi N ((F.E.φ t s z).1-(F.E.φ t s z').1) ((F.E.φ F.α s z).2-(F.E.φ F.α s z').2) /
      (scRf N+‖(F.E.φ t s z).1-(F.E.φ t s z').1‖)^2

theorem coarseJ_eq {F : Pred} {N : ℕ} (s A : ℝ) (Z : Config N) (i j : Fin N) :
    F.Jw s Z A (F.hor N) i j = coarseJ F N s A (Z i) (Z j) := rfl

theorem coarseB_eq {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.Bw s Z (Icc F.α F.θ) i j = coarseB F N s (Z i) (Z j) := rfl

theorem coarseC_eq {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) :
    F.Cw s Z (Icc F.α F.θ) i j = coarseC F N s (Z i) (Z j) := rfl

/-- To integrate the kernels on the full horizon, clamp the observation time
to that interval before using joint continuity. Values on the interval are
unchanged, even when the horizon extends beyond T. -/
theorem coarse_kernel_path_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) :
    ∃ k : ℝ → ℝ, Continuous k ∧ (∀ t, k t ∈ F.hor N) ∧ (∀ t ∈ F.hor N, k t = t) ∧
      Continuous (fun p : Phase × ℝ => F.E.φ (k p.2) s p.1) := by
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
  have hτ : 0 ≤ scTau N := (Real.rpow_pos_of_pos hn _).le
  let k := fun t : ℝ => max F.α (min (F.α+scTau N) t)
  have hk : Continuous k := by unfold k; fun_prop
  have hki (t : ℝ) : k t ∈ F.hor N := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hke (t : ℝ) (ht : t ∈ F.hor N) : k t = t := by unfold k; rw [min_eq_right ht.2,max_eq_right ht.1]
  have hs : s ∈ paddedWindow F.E.T pad := ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hwin (u : ℝ) (hu : u ∈ F.hor N) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,hu.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.ok.order,hu.2]⟩
  refine ⟨k,hk,hki,hke,?_⟩
  apply continuousOn_univ.mp
  refine h.env.flow.joint_continuous.comp ((hk.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst)).continuousOn ?_
  exact fun p _ => ⟨hwin _ (hki p.2),hs,mem_univ _⟩

theorem coarseJ_meas {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) :
    Measurable (Function.uncurry (coarseJ F N s A)) := by
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
    have hh : 0 < scTau N := Real.rpow_pos_of_pos hn _
    linarith⟩
  let a := fun p : Phase × Phase => min 1 ‖(F.E.φ F.α s p.1).2-(F.E.φ F.α s p.2).2‖
  have ha : Measurable a := by
    have hv : Continuous (fun z : Phase => F.E.φ F.α s z) := by
      have h' := hc.comp (continuous_id.prodMk (continuous_const (y := F.α)))
      simpa only [Function.comp_def,id_eq,hke F.α hα] using h'
    exact measurable_const.min (((hv.measurable.comp measurable_fst).snd.sub (hv.measurable.comp measurable_snd).snd).norm)
  let g := fun p : (Phase × Phase) × ℝ =>
    if ‖(F.E.φ (k p.2) s p.1.1).1-(F.E.φ (k p.2) s p.1.2).1‖ ≤ A*scRf N then a p.1 else 0
  have hg : Measurable g := by
    apply Measurable.ite _ (ha.comp measurable_fst) measurable_const
    exact measurableSet_le ((hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).fst.sub
      (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).fst).norm measurable_const
  have hi : Measurable (fun p : Phase × Phase => ∫ t in F.hor N, g (p,t)) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (F.hor N))).measurable
  have he : Function.uncurry (coarseJ F N s A) = fun p => charge N*scRho N/scRf N^3 * ∫ t in F.hor N, g (p,t) := by
    funext p
    unfold Function.uncurry coarseJ
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only [g,a]
    rw [hke t ht]
  rw [he]
  exact measurable_const.mul hi

theorem coarseBC_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) :
    Measurable (Function.uncurry (coarseB F N s)) ∧ Measurable (Function.uncurry (coarseC F N s)) := by
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  have hα : F.α ∈ F.hor N := ⟨le_rfl,by
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) h.two)
    have hh : 0 < scTau N := Real.rpow_pos_of_pos hn _
    linarith⟩
  let x := fun p : (Phase × Phase) × ℝ => (F.E.φ (k p.2) s p.1.1).1-(F.E.φ (k p.2) s p.1.2).1
  let v := fun p : (Phase × Phase) × ℝ => (F.E.φ F.α s p.1.1).2-(F.E.φ F.α s p.1.2).2
  have hx : Measurable x := (hc.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).fst.sub
      (hc.measurable.comp (measurable_fst.snd.prodMk measurable_snd)).fst
  have hv : Measurable v := by
    have h1 : Continuous (fun z : Phase => F.E.φ F.α s z) := by
      have h' := hc.comp (continuous_id.prodMk (continuous_const (y := F.α)))
      simpa only [Function.comp_def,id_eq,hke F.α hα] using h'
    exact (h1.measurable.comp measurable_fst.fst).snd.sub (h1.measurable.comp measurable_fst.snd).snd
  let b := fun p : (Phase × Phase) × ℝ => ((scRf N+‖x p‖)^3)⁻¹
  let c := fun p : (Phase × Phase) × ℝ => Pred.Xi N (x p) (v p)/(scRf N+‖x p‖)^2
  have hb : Measurable b := ((measurable_const.add hx.norm).pow_const _).inv
  have hXi : Measurable (fun p => Pred.Xi N (x p) (v p)) := by
    unfold Pred.Xi
    exact (Measurable.ite (measurableSet_le hx.norm measurable_const) measurable_const measurable_const).add
      (Measurable.ite ((measurableSet_le hx.norm measurable_const).inter (measurableSet_le hv.norm measurable_const)) measurable_const measurable_const)
  have hc' : Measurable c := hXi.div ((measurable_const.add hx.norm).pow_const _)
  have hiB : Measurable (fun p : Phase × Phase => ∫ t in Icc F.α F.θ, b (p,t)) :=
    (hb.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc F.α F.θ))).measurable
  have hiC : Measurable (fun p : Phase × Phase => ∫ t in Icc F.α F.θ, c (p,t)) :=
    (hc'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc F.α F.θ))).measurable
  have hsub : Icc F.α F.θ ⊆ F.hor N := Icc_subset_Icc le_rfl (by linarith [h.ok.length])
  constructor
  · have he : Function.uncurry (coarseB F N s) = fun p => charge N*scTau N * ∫ t in Icc F.α F.θ, b (p,t) := by
      funext p
      unfold Function.uncurry coarseB
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only [b,x]
      rw [hke t (hsub ht)]
    rw [he]
    exact measurable_const.mul hiB
  · have he : Function.uncurry (coarseC F N s) = fun p => charge N*scTau N * ∫ t in Icc F.α F.θ, c (p,t) := by
      funext p
      unfold Function.uncurry coarseC
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only [c,x,v]
      rw [hke t (hsub ht)]
    rw [he]
    exact measurable_const.mul hiC
end ChaosF.Proofs
