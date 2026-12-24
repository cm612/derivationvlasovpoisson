module

public import ChaosF.Section7.Proofs.PredRegular
public import ChaosF.Section6.Proofs.ProjectionVisit
public import ChaosF.Section6.Proofs.FrozenSpeed

@[expose] public section

namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace ENNReal

noncomputable def frozenVisit {N : ℕ} (F : Pred) (s a b z : ℝ) (i j : Fin N) (Z : Config N) : Set ℝ :=
  {t ∈ Icc a b | ‖(F.dz s Z i j t).1‖ ≤ z}

set_option maxHeartbeats 600000 in
theorem frozen_visit_joint {N : ℕ} (F : Pred) (s a b z : ℝ) (i j : Fin N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (ha : s ≤ a) (hb : b ≤ F.θ) :
    MeasurableSet {p : Config N × ℝ | p.2 ∈ frozenVisit F s a b z i j p.1} := by
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) h.two
  have hs : s ∈ Icc 0 F.E.T := ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  let f (p : Config N × ℝ) : Pos :=
    (S7.predPredExt F s p.1 i j p.2-S7.predPredExt F s p.1 j i p.2).1
  have hf : Measurable f :=
    ((S7.predPredExt_measurable F h.env h.ok h.mem hn i j).sub
      (S7.predPredExt_measurable F h.env h.ok h.mem hn j i)).fst
  let A : Set (Config N × ℝ) := {p | p.2 ∈ Icc a b}
  let B : Set (Config N × ℝ) := {p | ‖f p‖ ≤ z}
  have he : {p : Config N × ℝ | p.2 ∈ frozenVisit F s a b z i j p.1} = A ∩ B := by
    ext p
    by_cases hp : p.2 ∈ Icc a b
    · have ht : p.2 ∈ Icc 0 F.E.T := ⟨hs.1.trans (ha.trans hp.1),hp.2.trans (hb.trans h.ok.stop)⟩
      simp only [frozenVisit,A,B,mem_setOf_eq,mem_inter_iff,hp,true_and,f,
        S7.predPredExt_eq F hs ht,Pred.dz]
    · simp only [frozenVisit,A,B,mem_setOf_eq,mem_inter_iff,hp,false_and]
  rw [he]
  exact (measurable_snd measurableSet_Icc).inter (measurableSet_le hf.norm measurable_const)

theorem frozen_visit_measure_measurable {N : ℕ} (F : Pred) (s a b z : ℝ) (i j : Fin N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (ha : s ≤ a) (hb : b ≤ F.θ) :
    Measurable (fun Z => volume (frozenVisit F s a b z i j Z)) :=
  measurable_measure_prodMk_left (frozen_visit_joint F s a b z i j P Bs T pad Cf cf h ha hb)

theorem frozen_visit_finite {N : ℕ} (F : Pred) (s a b z : ℝ) (i j : Fin N) (Z : Config N) :
    volume (frozenVisit F s a b z i j Z) ≠ ⊤ := by
  have hsub : frozenVisit F s a b z i j Z ⊆ Icc a b := fun _ ht => ht.1
  exact ((measure_mono hsub).trans_lt measure_Icc_lt_top).ne

theorem frozen_visit_cap {N : ℕ} (F : Pred) (s a b z : ℝ) (i j : Fin N)
    (Z : Config N) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2)
    (hspace : 3*scRf N ≤ scBf N) (hrho : scRho N ≤ scRf N)
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ F.θ) (hz : 0 < z)
    (hw : scBf N < ‖(F.rel s Z i j F.α).2‖) :
    volume.real (frozenVisit F s a b z i j Z) ≤ 16*z/‖(F.rel s Z i j F.α).2‖ := by
  let w := ‖(F.rel s Z i j F.α).2‖
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hw₀ : 0 < w := (Real.rpow_pos_of_pos hn _).trans hw
  obtain ⟨u,hu,hd,hc,_⟩ := cap_fast_projection s Z P Bs T pad Cf cf h hP i j hs hspace hrho hw
  let g (t : ℝ) := inner ℝ u (F.dz s Z i j t).1
  let g' (t : ℝ) := inner ℝ u (F.dz s Z i j t).2
  have hsub : Icc a b ⊆ Icc s F.θ := Icc_subset_Icc ha hb
  have h := projection_visit_measure z (w/2) a b hz (half_pos hw₀) hab g g'
    (fun t ht => (hd t (hsub ht)).1) (hc.mono hsub) (fun t ht => (hd t (hsub ht)).2)
  have hv : frozenVisit F s a b z i j Z ⊆ {t ∈ Icc a b | |g t| ≤ z} := by
    intro t ht
    refine ⟨ht.1,(abs_real_inner_le_norm u _).trans ?_⟩
    simpa [hu] using ht.2
  have hsubV : {t ∈ Icc a b | |g t| ≤ z} ⊆ Icc a b := fun _ ht => ht.1
  have hV : volume {t ∈ Icc a b | |g t| ≤ z} ≠ ⊤ :=
    ((measure_mono hsubV).trans_lt measure_Icc_lt_top).ne
  exact ((ENNReal.toReal_mono hV (measure_mono hv)).trans h).trans_eq (by
    change 8*z/(w/2) = 16*z/w
    field_simp [hw₀.ne'] <;> ring)

end ChaosF.S6
