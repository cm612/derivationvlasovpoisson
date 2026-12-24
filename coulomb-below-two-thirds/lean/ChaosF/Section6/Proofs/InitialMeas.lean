module
public import ChaosF.Section6.Proofs.CoarseKernels
public import ChaosF.Section6.Proofs.XvalMeas
public import ChaosF.Section6.Proofs.PiAdd

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset ChaosF.S6 Classical
set_option backward.isDefEq.respectTransparency false

/-- The true existential encounter event is closed in the sampled
configuration because the time interval is compact. -/
theorem initial_visit_meas {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (i j : Fin N) :
    MeasurableSet {Z : Config N | ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ A*scRf N} := by
  obtain ⟨k,hkc,hki,hke,hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  let I := Icc F.α F.θ
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let d := fun p : (Config N) × I => ‖(F.E.φ (k p.2.val) s (p.1 i)).1-(F.E.φ (k p.2.val) s (p.1 j)).1‖
  have hi : Continuous (fun p : Config N × I => (p.1 i,p.2.val)) :=
    ((continuous_apply i).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hj : Continuous (fun p : Config N × I => (p.1 j,p.2.val)) :=
    ((continuous_apply j).comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hd : Continuous d := ((hc.comp hi).fst.sub (hc.comp hj).fst).norm
  let C := {p : Config N × I | d p ≤ A*scRf N}
  have hC : IsClosed C := isClosed_le hd continuous_const
  have he : {Z : Config N | ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ A*scRf N} = Prod.fst '' C := by
    ext Z
    constructor
    · rintro ⟨t,ht,hx⟩
      refine ⟨(Z,⟨t,ht⟩),?_,rfl⟩
      have ht' : t ∈ F.hor N := ⟨ht.1,by linarith [ht.2,h.ok.length]⟩
      change d (Z,⟨t,ht⟩) ≤ A*scRf N
      change ‖(F.E.φ t s (Z i)).1-(F.E.φ t s (Z j)).1‖ ≤ A*scRf N at hx
      simpa only [d,hke t ht'] using hx
    · rintro ⟨⟨Z',t⟩,hpt,rfl⟩
      refine ⟨t.val,t.property,?_⟩
      have ht' : t.val ∈ F.hor N := ⟨t.property.1,by linarith [t.property.2,h.ok.length]⟩
      change d (Z',t) ≤ A*scRf N at hpt
      change ‖(F.E.φ t.val s (Z' i)).1-(F.E.φ t.val s (Z' j)).1‖ ≤ A*scRf N
      simpa only [d,hke t.val ht'] using hpt
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hC).measurableSet

theorem initial_graph_adj_meas {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (i j : Fin N) :
    MeasurableSet {Z : Config N | (F.cgraph s Z A).Adj i j} := by
  by_cases hij : i=j
  · subst j
    have he : {Z : Config N | (F.cgraph s Z A).Adj i i} = ∅ := by ext Z; simp
    rw [he]; exact MeasurableSet.empty
  · have he : {Z : Config N | (F.cgraph s Z A).Adj i j} =
        {Z : Config N | ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ A*scRf N} ∪
        {Z : Config N | ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Z j i t).1‖ ≤ A*scRf N} := by
      ext Z
      simp [Pred.cgraph,SimpleGraph.fromRel_adj,hij]
    rw [he]
    exact (initial_visit_meas s A P Bs T pad Cf cf h hpad i j).union (initial_visit_meas s A P Bs T pad Cf cf h hpad j i)

theorem initial_graph_fiber_meas {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (G : SimpleGraph (Fin N)) :
    MeasurableSet {Z : Config N | F.cgraph s Z A=G} := by
  classical
  let B := fun (i j : Fin N) => if G.Adj i j then {Z : Config N | (F.cgraph s Z A).Adj i j}
    else {Z : Config N | (F.cgraph s Z A).Adj i j}ᶜ
  have hB (i j : Fin N) : MeasurableSet (B i j) := by
    unfold B
    split_ifs
    · exact initial_graph_adj_meas s A P Bs T pad Cf cf h hpad i j
    · exact (initial_graph_adj_meas s A P Bs T pad Cf cf h hpad i j).compl
  have he : {Z : Config N | F.cgraph s Z A=G} = ⋂ i, ⋂ j, B i j := by
    ext Z
    simp only [mem_setOf_eq,mem_iInter]
    constructor
    · intro hh i j
      unfold B
      split_ifs with hb
      · change (F.cgraph s Z A).Adj i j
        rwa [hh]
      · change ¬ (F.cgraph s Z A).Adj i j
        rwa [hh]
    · intro hh
      ext i j
      have h' := hh i j
      unfold B at h'
      by_cases hb : G.Adj i j
      · simp [hb] at h' ⊢; exact h'
      · simp [hb] at h' ⊢; exact h'
  rw [he]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter (hB i)

theorem initial_canon_meas {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2) (m : ℕ) (i : Fin N) :
    MeasurableSet {Z : Config N | i∈F.canon s Z A m} := by
  classical
  let C := fun G : SimpleGraph (Fin N) => univ.filter fun j => G.Reachable i j
  let V := fun G => if (C G).card ≤ m then ⋂ j ∈ C G, {Z : Config N | ‖(Z j).2‖ ≤ logScale N^2} else ∅
  have hV (G : SimpleGraph (Fin N)) : MeasurableSet (V G) := by
    unfold V
    split_ifs
    · exact (C G).measurableSet_biInter fun j _ => measurableSet_le (measurable_pi_apply j).snd.norm measurable_const
    · exact MeasurableSet.empty
  have he : {Z : Config N | i∈F.canon s Z A m} = ⋃ G : SimpleGraph (Fin N), {Z | F.cgraph s Z A=G} ∩ V G := by
    ext Z
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
    constructor
    · intro hi
      refine ⟨F.cgraph s Z A,rfl,?_⟩
      obtain ⟨_,hc,hv⟩ := mem_filter.mp hi
      have hc' : (C (F.cgraph s Z A)).card ≤ m := hc
      unfold V
      rw [if_pos hc']
      exact mem_iInter.mpr fun j => mem_iInter.mpr fun hj => hv j hj
    · rintro ⟨G,hG,hV⟩
      unfold V at hV
      by_cases hc : (C G).card ≤ m
      · rw [if_pos hc] at hV
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_,?_⟩
        · change (C (F.cgraph s Z A)).card ≤ m
          rwa [hG]
        · intro j hj
          change j∈C (F.cgraph s Z A) at hj
          rw [hG] at hj
          exact mem_iInter.mp (mem_iInter.mp hV j) hj
      · simp [hc] at hV
  rw [he]
  exact MeasurableSet.iUnion fun G => (initial_graph_fiber_meas s A P Bs T pad Cf cf h hpad G).inter (hV G)

theorem initial_Pi_meas {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) (hpad : scTau N ≤ pad/2)
    (m : ℕ) (t₁ t₂ : ℝ) (h₁ : s ≤ t₁) (h₂ : t₂ ≤ F.θ) :
    Measurable (fun Z : Config N => F.Pi s Z (fun _ => 0) (Icc t₁ t₂) (F.canon s Z A m)) := by
  classical
  have hmask (i j : Fin N) : MeasurableSet {Z : Config N | i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j} := by
    by_cases hh : i<j
    · have he : {Z : Config N | i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j} =
          {Z | i∈F.canon s Z A m} ∩ {Z | j∈F.canon s Z A m} := by ext Z; simp [hh]
      rw [he]
      exact (initial_canon_meas s A P Bs T pad Cf cf h hpad m i).inter (initial_canon_meas s A P Bs T pad Cf cf h hpad m j)
    · have he : {Z : Config N | i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j} = ∅ := by ext Z; simp [hh]
      rw [he]; exact MeasurableSet.empty
  have he (Z : Config N) : F.Pi s Z (fun _ => 0) (Icc t₁ t₂) (F.canon s Z A m) =
      ∑ i : Fin N, ∑ j : Fin N, if i∈F.canon s Z A m ∧ j∈F.canon s Z A m ∧ i<j then F.mult s Z i j*F.work s Z (Icc t₁ t₂) i j else 0 := by
    unfold Pred.Pi
    simp_rw [pi_mark_zero,mul_one]
    rw [show F.canon s Z A m = univ.filter (fun i => i∈F.canon s Z A m) by ext i; simp]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : i∈F.canon s Z A m
    · simp only [mem_filter,mem_univ,true_and,hi,if_true,true_and]
      rw [filter_filter,sum_filter]
      simp
    · simp [hi]
  simp_rw [he]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Measurable.ite (hmask i j) ((xv_mult_meas s i j P Bs T pad Cf cf h hP).mul (xv_work_meas s i j P Bs T pad Cf cf h hP t₁ t₂ h₁ h₂)) measurable_const
end ChaosF.Proofs
