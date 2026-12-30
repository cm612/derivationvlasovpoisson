module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.PairCapGeometry
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

/-- Measurability of a variable upper-limit integral with parameter. -/
theorem xv_integral_meas {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (g : α × ℝ → V) (hg : Measurable g) (s : ℝ) (r : α → ℝ) (hr : Measurable r) (hle : ∀ a, s  ≤  r a) :
    Measurable (fun a => ∫ u in s..r a, g (a,u)) := by
  classical
  let f : α × ℝ → V := fun p => if s < p.2 ∧ p.2  ≤  r p.1 then g p else 0
  have hf : Measurable f := Measurable.ite
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (hr.comp measurable_fst)))
    hg measurable_const
  have hm : Measurable (fun a => ∫ u, f (a,u)) := hf.stronglyMeasurable.integral_prod_right' (ν := volume) |>.measurable
  have heq : (fun a => ∫ u, f (a,u)) = (fun a => ∫ u in s..r a, g (a,u)) := by
    funext a
    rw [intervalIntegral.integral_of_le (hle a),← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by simp [f,Set.indicator_apply,Set.mem_Ioc]
  rwa [← heq]

/-- The supremum of a continuous time function with measurable parameters on a
nonempty compact interval is measurable. -/
theorem xv_sup_meas {α : Type*} [MeasurableSpace α] {s t : ℝ} (hst : s ≤ t)
    (f : α → ℝ → ℝ) (hm : ∀ u  ∈  Icc s t, Measurable (fun a => f a u))
    (hc : ∀ a, ContinuousOn (f a) (Icc s t)) :
    Measurable (fun a => sSup ((f a) '' Icc s t)) := by
  letI : Nonempty (Icc s t) := ⟨⟨s,le_rfl,hst⟩⟩
  let d := TopologicalSpace.denseSeq (Icc s t)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hcont : ∀ a, Continuous (fun u : Icc s t => f a u) := fun a =>
    continuousOn_iff_continuous_restrict.mp (hc a)
  have hs (a : α) : sSup ((f a) '' Icc s t) = ⨆ n : ℕ, f a (d n) := by
    have hb := (isCompact_Icc.image_of_continuousOn (hc a)).bddAbove
    have hb' : BddAbove (range fun n : ℕ => f a (d n)) := hb.mono (by rintro _ ⟨n,rfl⟩; exact ⟨d n,(d n).2,rfl⟩)
    refine le_antisymm (csSup_le (Set.image_nonempty.mpr ⟨s,le_rfl,hst⟩) ?_) (ciSup_le ?_)
    · rintro _ ⟨u,hu,rfl⟩
      let A := {u : Icc s t | f a u  ≤  ⨆ n : ℕ, f a (d n)}
      have hA : IsClosed A := isClosed_le (hcont a) continuous_const
      have hsub : range d ⊆ A := by rintro _ ⟨n,rfl⟩; exact le_ciSup hb' n
      have hr := closure_minimal hsub hA
      rw [hd.closure_range] at hr
      exact hr (show (⟨u,hu⟩ : Icc s t)  ∈  univ from mem_univ _)
    · intro n
      exact le_csSup hb ⟨d n,(d n).2,rfl⟩
  rw [show (fun a => sSup (f a '' Icc s t)) = fun a => ⨆ n : ℕ, f a (d n) from funext hs]
  exact Measurable.iSup fun n => hm (d n) (d n).2

noncomputable def xvPath {F : Pred} {N : ℕ} (s : ℝ) (i : Fin N) (p : Config N × ℝ) : Phase :=
  F.path s p.1 i (RepulsiveChaos.tpClamp F.E.T p.2)

theorem xv_path_eq {F : Pred} {N : ℕ} (s : ℝ) (i : Fin N) (p : Config N × ℝ) (ht : p.2  ∈  Icc 0 F.E.T) :
    xvPath (F := F) s i p = F.path s p.1 i p.2 := by
  unfold xvPath
  rw [RepulsiveChaos.tpClamp_of_mem ht]

theorem xv_path_meas {F : Pred} {N : ℕ} (s : ℝ) (i : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) :
    Measurable (xvPath (F := F) s i) := by
  have hp := h.env.data.pad_pos
  have ht := h.env.data.T_pos
  have hwin (u : ℝ) (hu : u  ∈  Icc 0 F.E.T) : u ∈ paddedWindow F.E.T pad := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hs : s ∈ paddedWindow F.E.T pad := hwin s ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hmap : Continuous (fun p : Config N × ℝ => (RepulsiveChaos.tpClamp F.E.T p.2,s,p.1 i)) :=
    ((RepulsiveChaos.tpClamp_continuous _).comp continuous_snd).prodMk (continuous_const.prodMk ((continuous_apply i).comp continuous_fst))
  exact (h.env.flow.joint_continuous.comp_continuous hmap (fun p => ⟨hwin _ (RepulsiveChaos.tpClamp_mem ht.le _),hs,mem_univ _⟩)).measurable

noncomputable def xvAcc {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ) : Pos :=
  charge N • ∑ k  ∈  (Finset.univ.erase i).erase j, F.KR ((xvPath (F := F) s i p).1 - (xvPath (F := F) s k p).1)
    - E F.E.f (RepulsiveChaos.tpClamp F.E.T p.2) (xvPath (F := F) s i p).1

theorem xv_acc_eq {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ)
    (ht : p.2  ∈  Icc 0 F.E.T) : xvAcc (F := F) s i j p = F.acc s p.1 i j p.2 := by
  unfold xvAcc Pred.acc Pred.rel
  simp_rw [xv_path_eq s _ p ht,RepulsiveChaos.tpClamp_of_mem ht]
  rfl

theorem xv_acc_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) : Measurable (xvAcc (F := F) s i j) := by
  have hp := h.env.data.pad_pos
  have ht := h.env.data.T_pos
  have hwin (u : ℝ) (hu : u  ∈  Icc 0 F.E.T) : u ∈ paddedWindow F.E.T pad := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hEc := dns_reference_clamped_field h.env.data (RepulsiveChaos.tpClamp F.E.T)
    (RepulsiveChaos.tpClamp_continuous _) (fun u => hwin _ (RepulsiveChaos.tpClamp_mem ht.le u))
  have hpath (k : Fin N) := xv_path_meas s k P Bs T pad Cf cf h
  unfold xvAcc
  exact ((show Measurable (fun _ : Config N × ℝ => charge N) from measurable_const).smul (Finset.measurable_sum _ fun k _ =>
    h.ok.trunc.smooth.continuous.measurable.comp ((hpath i).fst.sub (hpath k).fst))).sub
      (hEc.measurable.comp (measurable_snd.prodMk (hpath i).fst))

noncomputable def xvT (s t : ℝ) (u : ℝ) : ℝ := max s (min t u)

theorem xvT_mem {s t : ℝ} (hst : s ≤ t) (u : ℝ) : xvT s t u ∈ Icc s t :=
  ⟨le_max_left _ _,max_le hst (min_le_left _ _)⟩

theorem xvT_eq {s t u : ℝ} (hu : u ∈ Icc s t) : xvT s t u=u := by
  unfold xvT; rw [min_eq_right hu.2,max_eq_right hu.1]

noncomputable def xvCorr {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ) : Phase :=
  let t := xvT s F.θ p.2
  (∫ u in s..t, (t-u) • xvAcc (F := F) s i j (p.1,u),
   ∫ u in s..t, xvAcc (F := F) s i j (p.1,u))

theorem xv_corr_meas {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) : Measurable (xvCorr (F := F) s i j) := by
  have hT : Measurable (fun p : Config N × ℝ => xvT s F.θ p.2) :=
    measurable_const.max (measurable_const.min measurable_snd)
  have hacc := xv_acc_meas s i j P Bs T pad Cf cf h
  have hmap : Measurable (fun p : (Config N × ℝ) × ℝ => (p.1.1,p.2)) := measurable_fst.fst.prodMk measurable_snd
  have hA := hacc.comp hmap
  have hB : Measurable (fun p : (Config N × ℝ) × ℝ => (xvT s F.θ p.1.2-p.2) • xvAcc (F := F) s i j (p.1.1,p.2)) :=
    ((hT.comp measurable_fst).sub measurable_snd).smul hA
  exact (xv_integral_meas _ hB s _ hT (fun p => (xvT_mem h.mem.2 p.2).1)).prodMk
    (xv_integral_meas _ hA s _ hT (fun p => (xvT_mem h.mem.2 p.2).1))

theorem xv_corr_eq {F : Pred} {N : ℕ} (s : ℝ) (i j : Fin N) (p : Config N × ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (ht : p.2  ∈  Icc s F.θ) :
    xvCorr (F := F) s i j p = F.corr s p.1 i j p.2 := by
  unfold xvCorr Pred.corr
  rw [xvT_eq ht]
  have hA : ∀ u ∈ uIcc s p.2, xvAcc (F := F) s i j (p.1,u)=F.acc s p.1 i j u := by
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    exact xv_acc_eq s i j (p.1,u) ⟨h.ok.start.trans (h.mem.1.trans hu.1),hu.2.trans (ht.2.trans h.ok.stop)⟩
  dsimp only
  congr 1
  · apply intervalIntegral.integral_congr
    intro u hu
    change (p.2-u) • xvAcc (F := F) s i j (p.1,u) = (p.2-u) • F.acc s p.1 i j u
    rw [hA u hu]
  · exact intervalIntegral.integral_congr hA

end ChaosF.Proofs
